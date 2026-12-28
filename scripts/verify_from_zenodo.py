#!/usr/bin/env python3
"""Download and cryptographically verify all CNF+LRAT proof archives from a
GitHub Release base URL, a Zenodo record ID, or a local directory; check 8-cube
Boolean splitting completeness; and run lrat-check, strict_rup_check, and
HOL4/CakeML formally verified cake_lpr.

Examples:
  # Verify directly from GitHub Release v1.0.0 (~2.95 GiB across 5 .tar.xz assets):
  python3 scripts/verify_from_zenodo.py \
    --base-url https://github.com/xccElephant/conway-thrackle-5-4/releases/download/v1.0.0 \
    --cake-lpr /path/to/cake_lpr

  # Verify directly from Zenodo Record 24792751 (doi:10.5281/zenodo.24792751):
  python3 scripts/verify_from_zenodo.py --zenodo-record 24792751 --cake-lpr /path/to/cake_lpr

  # Verify from a local directory containing the .tar.xz archives:
  python3 scripts/verify_from_zenodo.py --local-dir /tmp/zenodo_thrackle_upload --cake-lpr /path/to/cake_lpr

  # Verify only the 4 v2 archives (66 proof units):
  python3 scripts/verify_from_zenodo.py --local-dir /tmp/zenodo_thrackle_upload --v2-only
"""
import argparse
import concurrent.futures
import hashlib
import itertools
import json
import shutil
import subprocess
import tarfile
import time
import urllib.request
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
MANIFEST_V1 = REPO_ROOT / "manifests" / "proof_manifest_v1.json"
MANIFEST_V2 = REPO_ROOT / "manifests" / "proof_manifest_v2.json"
CHECKERS_DIR = REPO_ROOT / "checkers"

V1_ARCHIVE_NAME = "proofs_44.tar.xz"
V1_ARCHIVE_SHA256 = "f4e82702c87134016cb094c9017d53248cd8f5017044c998a67bf52a06189202"
V1_ARCHIVE_BYTES = 341548732

EXPECTED_CUBE_VARS = (1509, 368, 1103)
EXPECTED_CUBE_BASE_CLAUSES = 31571
EXPECTED_CUBE_HDR_VARS = 3038


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def download_from_base_url(base_url: str, dest_dir: Path, filenames: list[str]) -> None:
    dest_dir.mkdir(parents=True, exist_ok=True)
    prefix = base_url.rstrip("/")
    for name in filenames:
        target = dest_dir / name
        if target.is_file():
            print(f"[HTTP] Already present locally: {target.name}", flush=True)
            continue
        url = f"{prefix}/{name}"
        print(f"[HTTP] Downloading {url} ...", flush=True)
        req = urllib.request.Request(url, headers={"User-Agent": "conway-thrackle-5-4-verifier/1.1"})
        tmp = dest_dir / (name + ".tmp")
        with urllib.request.urlopen(req, timeout=600) as r, tmp.open("wb") as out:
            shutil.copyfileobj(r, out, length=1 << 20)
        tmp.rename(target)


def download_from_zenodo(record_id: str, dest_dir: Path, filenames: list[str]) -> None:
    dest_dir.mkdir(parents=True, exist_ok=True)
    api_url = f"https://zenodo.org/api/records/{record_id}"
    print(f"[ZENODO] Fetching record metadata: {api_url}", flush=True)
    req = urllib.request.Request(api_url, headers={"User-Agent": "conway-thrackle-5-4-verifier/1.1"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        record = json.loads(resp.read().decode("utf-8"))
    files_by_name = {f["key"]: f["links"]["self"] for f in record.get("files", [])}
    for name in filenames:
        target = dest_dir / name
        if target.is_file():
            print(f"[ZENODO] Already present locally: {target.name}", flush=True)
            continue
        if name not in files_by_name:
            raise FileNotFoundError(f"File '{name}' not found in Zenodo record {record_id}. Available: {sorted(files_by_name)}")
        url = files_by_name[name]
        print(f"[ZENODO] Downloading {name} ...", flush=True)
        dl_req = urllib.request.Request(url, headers={"User-Agent": "conway-thrackle-5-4-verifier/1.1"})
        tmp = dest_dir / (name + ".tmp")
        with urllib.request.urlopen(dl_req, timeout=600) as r, tmp.open("wb") as out:
            shutil.copyfileobj(r, out, length=1 << 20)
        tmp.rename(target)


def compile_checker(name: str, work_dir: Path) -> Path:
    work_dir.mkdir(parents=True, exist_ok=True)
    if name == "lrat-check":
        bin_path = work_dir / "lrat-check"
        if not bin_path.is_file():
            subprocess.run(
                ["gcc", "-O3", "-DLONGTYPE", "-std=c99", str(CHECKERS_DIR / "lrat-check.c"), "-o", str(bin_path)],
                check=True,
            )
        return bin_path
    if name == "strict_rup_check":
        bin_path = work_dir / "strict_rup_check"
        if not bin_path.is_file():
            subprocess.run(
                ["g++", "-O3", "-std=c++17", str(CHECKERS_DIR / "strict_rup_check.cpp"), "-o", str(bin_path)],
                check=True,
            )
        return bin_path
    raise ValueError(f"Unknown checker: {name}")


def verify_8cube_completeness(proofs_dir: Path, group: str) -> None:
    base_hashes = set()
    sign_tuples = set()
    var_tuples = set()
    for cid in range(8):
        cnf = proofs_dir / group / f"cube_{cid:02d}" / "formula.cnf"
        require(cnf.is_file(), f"Missing cube CNF: {cnf}")
        hdr_vars = hdr_clauses = None
        clause_lines = []
        with cnf.open() as f:
            for raw in f:
                s = raw.strip()
                if not s or s.startswith("c"):
                    continue
                if s.startswith("p cnf"):
                    parts = s.split()
                    hdr_vars, hdr_clauses = int(parts[2]), int(parts[3])
                    continue
                clause_lines.append(s)
        require(hdr_vars == EXPECTED_CUBE_HDR_VARS, f"{group}/cube_{cid:02d}: expected {EXPECTED_CUBE_HDR_VARS} vars, got {hdr_vars}")
        require(len(clause_lines) == hdr_clauses, f"{group}/cube_{cid:02d}: clause count {len(clause_lines)} != header {hdr_clauses}")
        base_block = "\n".join(clause_lines[:EXPECTED_CUBE_BASE_CLAUSES]).encode("utf-8")
        base_hashes.add(hashlib.sha256(base_block).hexdigest())
        unit_lits = []
        for idx in range(EXPECTED_CUBE_BASE_CLAUSES, EXPECTED_CUBE_BASE_CLAUSES + 3):
            toks = [int(x) for x in clause_lines[idx].split()]
            require(len(toks) == 2 and toks[1] == 0, f"{group}/cube_{cid:02d}: expected unit clause at index {idx}")
            unit_lits.append(toks[0])
        var_tuples.add(tuple(abs(x) for x in unit_lits))
        sign_tuples.add(tuple(1 if x > 0 else -1 for x in unit_lits))

    require(len(base_hashes) == 1, f"{group}: base CNFs are not byte-identical across 8 cubes!")
    require(var_tuples == {EXPECTED_CUBE_VARS}, f"{group}: unexpected split variables {var_tuples}")
    require(sign_tuples == set(itertools.product((-1, 1), repeat=3)), f"{group}: incomplete 8-cube Boolean partition!")
    print(f"  [PASS] 8-cube completeness for {group}: byte-identical {EXPECTED_CUBE_BASE_CLAUSES}-clause base CNF (sha256={next(iter(base_hashes))[:16]}...) + full {{-1,+1}}^3 over {list(EXPECTED_CUBE_VARS)}", flush=True)


def verify_single_unit(task: dict) -> dict:
    cnf_path = Path(task["cnf"])
    lrat_path = Path(task["lrat"])
    require(cnf_path.is_file(), f"Missing CNF: {cnf_path}")
    require(lrat_path.is_file(), f"Missing LRAT: {lrat_path}")
    require(sha256_file(cnf_path) == task["cnf_sha256"], f"CNF SHA-256 mismatch: {task['label']}")
    require(sha256_file(lrat_path) == task["lrat_sha256"], f"LRAT SHA-256 mismatch: {task['label']}")

    timings = {}
    if task["lrat_bin"]:
        t0 = time.time()
        p = subprocess.run([task["lrat_bin"], str(cnf_path), str(lrat_path)], capture_output=True, text=True)
        require(p.returncode == 0 and "c VERIFIED" in p.stdout, f"lrat-check FAILED on {task['label']}: {p.stdout} {p.stderr}")
        timings["lrat_s"] = round(time.time() - t0, 2)

    if task["strict_rup_bin"]:
        t0 = time.time()
        p = subprocess.run([task["strict_rup_bin"], str(cnf_path), str(lrat_path)], capture_output=True, text=True)
        require(p.returncode == 0 and "VERIFIED STRICT RUP" in p.stdout, f"strict_rup_check FAILED on {task['label']}")
        timings["rup_s"] = round(time.time() - t0, 2)

    if task["cake_lpr_bin"]:
        t0 = time.time()
        p = subprocess.run([task["cake_lpr_bin"], str(cnf_path), str(lrat_path)], capture_output=True, text=True)
        require(p.returncode == 0 and "s VERIFIED UNSAT" in p.stdout, f"cake_lpr FAILED on {task['label']}: {p.stdout} {p.stderr}")
        timings["cake_s"] = round(time.time() - t0, 2)

    return {"label": task["label"], **timings}


def main():
    ap = argparse.ArgumentParser(description="Verify Conway Thrackle 5/4 proof archives from a GitHub Release URL, Zenodo record, or local directory.")
    src = ap.add_mutually_exclusive_group(required=True)
    src.add_argument("--base-url", type=str, help="Base HTTP/HTTPS URL serving the .tar.xz archives (e.g., https://github.com/xccElephant/conway-thrackle-5-4/releases/download/v1.0.0).")
    src.add_argument("--zenodo-record", type=str, help="Zenodo record ID to download proof archives from (e.g., 24792751 for doi:10.5281/zenodo.24792751).")
    src.add_argument("--local-dir", type=Path, help="Local directory containing the .tar.xz proof archives.")
    ap.add_argument("--work-dir", type=Path, default=Path("/tmp/conway_thrackle_verify"), help="Working directory for downloads, unpacking, and compiled checkers.")
    ap.add_argument("--v2-only", action="store_true", help="Verify only the 4 v2 archives (66 units); default verifies all 5 v1+v2 archives (110 archived / 107 distinct units).")
    ap.add_argument("--lrat-check", type=str, default=None, help="Path to lrat-check binary (auto-compiled from checkers/lrat-check.c if omitted).")
    ap.add_argument("--strict-rup", action="store_true", help="Also compile and run strict_rup_check on every unit.")
    ap.add_argument("--cake-lpr", type=str, default=None, help="Path to HOL4/CakeML formally verified cake_lpr binary (or auto-detected on PATH).")
    ap.add_argument("--hash-only", action="store_true", help="Verify archive/CNF/LRAT SHA-256 hashes and 8-cube completeness without invoking LRAT checkers.")
    ap.add_argument("--workers", type=int, default=4, help="Parallel verification workers.")
    args = ap.parse_args()

    t_start = time.time()
    m2 = json.loads(MANIFEST_V2.read_text())
    m1 = json.loads(MANIFEST_V1.read_text())

    archives = []
    if not args.v2_only:
        archives.append({
            "archive": V1_ARCHIVE_NAME,
            "sha256": V1_ARCHIVE_SHA256,
            "bytes": V1_ARCHIVE_BYTES,
            "subdir": "v1",
        })
    for a in m2["archives"]:
        archives.append({
            "archive": a["archive"],
            "sha256": a["archive_sha256"],
            "bytes": a["compressed_bytes"],
            "subdir": "v2",
        })

    if args.base_url:
        archives_dir = args.work_dir / "archives"
        download_from_base_url(args.base_url, archives_dir, [a["archive"] for a in archives])
    elif args.zenodo_record:
        archives_dir = args.work_dir / "archives"
        download_from_zenodo(args.zenodo_record, archives_dir, [a["archive"] for a in archives])
    else:
        archives_dir = args.local_dir

    print("=== Step 1: Verifying archive SHA-256 checksums & unpacking ===", flush=True)
    unpack_v1 = args.work_dir / "unpacked_v1"
    unpack_v2 = args.work_dir / "unpacked_v2"
    for a in archives:
        ap_path = archives_dir / a["archive"]
        require(ap_path.is_file(), f"Archive not found: {ap_path}")
        require(ap_path.stat().st_size == a["bytes"], f"Size mismatch for {ap_path.name}")
        got = sha256_file(ap_path)
        require(got == a["sha256"], f"SHA-256 mismatch for {ap_path.name}: expected {a['sha256']}, got {got}")
        dest = unpack_v1 if a["subdir"] == "v1" else unpack_v2
        dest.mkdir(parents=True, exist_ok=True)
        print(f"  [PASS] {ap_path.name} SHA-256 verified ({a['bytes'] / (1024*1024):.2f} MiB); extracting...", flush=True)
        with tarfile.open(ap_path, "r:xz") as tf:
            tf.extractall(dest)

    print("\n=== Step 2: Verifying 8-cube Boolean splitting completeness ===", flush=True)
    verify_8cube_completeness(unpack_v2, "db_8_8_1")
    verify_8cube_completeness(unpack_v2, "db_8_10_-1")

    lrat_bin = None
    strict_bin = None
    cake_bin = args.cake_lpr or shutil.which("cake_lpr")
    if not args.hash_only:
        lrat_bin = args.lrat_check or str(compile_checker("lrat-check", args.work_dir / "bin"))
        if args.strict_rup:
            strict_bin = str(compile_checker("strict_rup_check", args.work_dir / "bin"))
        if cake_bin:
            print(f"[CHECKERS] Using lrat-check={lrat_bin}, cake_lpr={cake_bin}", flush=True)
        else:
            print(f"[CHECKERS] Using lrat-check={lrat_bin} (pass --cake-lpr /path/to/cake_lpr to also run HOL4/CakeML verification)", flush=True)

    tasks = []
    if not args.v2_only:
        for e in m1["entries"]:
            cnf = unpack_v1 / e["group"] / e["name"] / "formula.cnf"
            lrat = unpack_v1 / e["group"] / e["name"] / "proof.lrat"
            tasks.append({
                "label": f"v1/{e['group']}/{e['name']}",
                "cnf": str(cnf),
                "lrat": str(lrat),
                "cnf_sha256": e["cnf_sha256"],
                "lrat_sha256": e["lrat_sha256"],
                "lrat_bin": lrat_bin,
                "strict_rup_bin": strict_bin,
                "cake_lpr_bin": cake_bin,
            })
    for e in m2["entries"]:
        cnf = unpack_v2 / e["group"] / e["name"] / "formula.cnf"
        lrat = unpack_v2 / e["group"] / e["name"] / "proof.lrat"
        tasks.append({
            "label": f"v2/{e['group']}/{e['name']}",
            "cnf": str(cnf),
            "lrat": str(lrat),
            "cnf_sha256": e["cnf_sha256"],
            "lrat_sha256": e["lrat_sha256"],
            "lrat_bin": lrat_bin,
            "strict_rup_bin": strict_bin,
            "cake_lpr_bin": cake_bin,
        })

    print(f"\n=== Step 3: Verifying {len(tasks)} proof units (SHA-256 + checkers) ===", flush=True)
    done = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(verify_single_unit, t) for t in tasks]
        for fut in concurrent.futures.as_completed(futs):
            res = fut.result()
            done += 1
            extra = " ".join(f"{k}={v:.2f}s" for k, v in res.items() if k != "label")
            print(f"  [{done:3d}/{len(tasks)}] PASS {res['label']:34s} {extra}", flush=True)

    print(f"\nALL {done}/{len(tasks)} PROOF UNITS VERIFIED SUCCESSFULLY in {time.time() - t_start:.1f}s!")


if __name__ == "__main__":
    main()
