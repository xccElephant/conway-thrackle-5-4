#!/usr/bin/env python3
"""Zero-Trust First-Principles Audit of all 66 Conway Thrackle v2 Proof Units
(9,482,551 CNF clauses + Boolean cube completeness + lrat-check + HOL4/CakeML cake_lpr).

Usage:
  python3 independent_audit/audit_v2_proofs.py --archives-dir /path/to/zenodo_archives --cake-lpr /path/to/cake_lpr
  python3 independent_audit/audit_v2_proofs.py --proofs-dir /path/to/unpacked_proofs --cake-lpr /path/to/cake_lpr
"""
import argparse
import collections
import concurrent.futures
import hashlib
import itertools
import json
import subprocess
import sys
import tarfile
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
DEFAULT_MANIFEST = REPO_ROOT / "manifests" / "proof_manifest_v2.json"
CHECKERS_DIR = REPO_ROOT / "checkers"
WORK_DIR = Path("/tmp/thrackle_v2_independent_audit")

sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(SCRIPT_DIR))
import thrackle_sat_v2 as ts2
import thrackle_audit_helpers as ah


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def ensure_lrat_check(custom_path: str | None) -> str:
    if custom_path:
        return custom_path
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    bin_path = WORK_DIR / "lrat-check"
    if not bin_path.exists():
        subprocess.run(
            ["gcc", "-O3", "-DLONGTYPE", "-std=c99", str(CHECKERS_DIR / "lrat-check.c"), "-o", str(bin_path)],
            check=True,
        )
    return str(bin_path)


def ensure_proofs_unpacked(proofs_dir: Path, archives_dir: Path | None, manifest: dict) -> Path:
    needed = ("n14_all", "headline_15v", "db_8_8_1", "db_8_10_-1")
    if all((proofs_dir / d).is_dir() for d in needed):
        return proofs_dir
    if archives_dir is None:
        raise FileNotFoundError(
            f"Proof directories {needed} not found in {proofs_dir}. "
            "Pass --archives-dir pointing to the downloaded Zenodo .tar.xz archives (or split .part* files)."
        )
    proofs_dir.mkdir(parents=True, exist_ok=True)
    for arch in manifest["archives"]:
        full_tar = archives_dir / arch["archive"]
        if full_tar.is_file():
            print(f"  Verifying archive SHA-256: {full_tar.name}", flush=True)
            assert sha256_file(full_tar) == arch["archive_sha256"], f"SHA-256 mismatch for {full_tar}"
            with tarfile.open(full_tar, "r:xz") as tf:
                tf.extractall(proofs_dir)
        else:
            parts = [archives_dir / p["name"] for p in arch["parts"]]
            for p_info, pp in zip(arch["parts"], parts):
                assert pp.is_file(), f"Missing archive or chunk: {pp}"
                assert pp.stat().st_size == p_info["bytes"]
                assert sha256_file(pp) == p_info["sha256"]
            cmd = f"cat {' '.join(str(p) for p in parts)} | tar -xJ -C {proofs_dir}"
            subprocess.run(cmd, shell=True, check=True)
    return proofs_dir


def build_independent_catalogues_from_c():
    enum_bin = ah.ensure_c_enumerator(WORK_DIR)

    def load_c(tag, n, edges):
        m = len(edges)
        partners = [[f for f in range(m) if set(edges[e]).isdisjoint(edges[f])] for e in range(m)]
        pairs = [(e, f) for e in range(m) for f in partners[e] if e < f]
        out_file = WORK_DIR / f"enum_{tag}.txt"
        if not out_file.exists():
            cmd = [str(enum_bin), str(out_file), str(n), str(m)]
            for u, v in edges:
                cmd.extend([str(u), str(v)])
            subprocess.run(cmd, check=True, capture_output=True)
        out = []
        with out_file.open() as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                rows_s, sig_s = line.split("|")
                rows = [[int(x) for x in r.split(",")] if r else [] for r in rows_s.split(";")]
                signs = {f"{e},{f}": int(sig_s[i]) for i, (e, f) in enumerate(pairs)}
                out.append({"rows": rows, "signs": signs})
        return out

    p4 = load_c("P4", 5, [[0, 1], [1, 2], [2, 3], [3, 4]])
    p5 = load_c("P5", 6, [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5]])
    c6 = load_c("C6", 6, [[i, (i + 1) % 6] for i in range(6)])

    forest_specs = [
        ("4K2", 8, [[0, 1], [2, 3], [4, 5], [6, 7]]),
        ("P2_2K2", 7, [[0, 1], [1, 2], [3, 4], [5, 6]]),
        ("P3_K2", 6, [[0, 1], [1, 2], [2, 3], [4, 5]]),
        ("2P2", 6, [[0, 1], [1, 2], [3, 4], [4, 5]]),
        ("P4_forest", 5, [[0, 1], [1, 2], [2, 3], [3, 4]]),
    ]
    forests = []
    for tag, fn, fedges in forest_specs:
        maps = load_c(tag, fn, fedges)
        partners = [[f for f in range(4) if set(fedges[e]).isdisjoint(fedges[f])] for e in range(4)]
        comp_keys = [[e, f, g] for e in range(4) for f, g in itertools.combinations(partners[e], 2)]
        sign_pairs = [[e, f] for e in range(4) for f in partners[e] if e < f]
        codes = []
        for mp in maps:
            code = b = 0
            for e, f, g in comp_keys:
                if mp["rows"][e].index(f) < mp["rows"][e].index(g):
                    code |= (1 << b)
                b += 1
            for e, f in sign_pairs:
                if mp["signs"][f"{e},{f}"]:
                    code |= (1 << b)
                b += 1
            codes.append(code)
        full = (1 << len(codes)) - 1
        compat = []
        for i in range(len(comp_keys) + len(sign_pairs)):
            one = 0
            for j, c in enumerate(codes):
                if (c >> i) & 1:
                    one |= (1 << j)
            compat.append((full ^ one, one))
        forests.append({
            "name": tag,
            "n": fn,
            "edges": fedges,
            "comp_keys": comp_keys,
            "sign_pairs": sign_pairs,
            "full": full,
            "compat": compat,
            "n_codes": len(codes),
        })
    return {"p4": p4, "p5": p5, "c6": c6, "forests": forests}


def target_name_to_spec(group, name):
    if group in ("db_8_8_1", "db_8_10_-1"):
        parts = group.split("_")
        return f"{parts[0]}:{','.join(parts[1:])}"
    parts = name.split("_")
    return f"{parts[0]}:{','.join(parts[1:])}"


def audit_unit(entry, indep_cats, proofs_dir: Path, lrat_bin: str):
    group = entry["group"]
    name = entry["name"]
    is_cube = group in ("db_8_8_1", "db_8_10_-1")
    cnf_path = proofs_dir / group / name / "formula.cnf"
    lrat_path = proofs_dir / group / name / "proof.lrat"
    assert cnf_path.exists() and lrat_path.exists(), f"Missing {cnf_path} or {lrat_path}"

    assert sha256_file(cnf_path) == entry["cnf_sha256"], f"CNF SHA mismatch for {group}/{name}"
    assert sha256_file(lrat_path) == entry["lrat_sha256"], f"LRAT SHA mismatch for {group}/{name}"

    raw_lines = cnf_path.read_text().splitlines()
    hdr_vars = hdr_clauses = None
    cnf_clauses, clause_lines = [], []
    for line in raw_lines:
        s = line.strip()
        if not s or s.startswith("c"):
            continue
        if s.startswith("p cnf"):
            parts = s.split()
            hdr_vars, hdr_clauses = int(parts[2]), int(parts[3])
            continue
        lits = [int(x) for x in s.split()]
        assert lits[-1] == 0
        for x in lits[:-1]:
            assert 1 <= abs(x) <= hdr_vars
        cnf_clauses.append(lits[:-1])
        clause_lines.append(s)

    assert len(cnf_clauses) == hdr_clauses == entry["final_clauses"]

    spec = target_name_to_spec(group, name)
    n, edges = ts2.make_graph_from_spec(spec)
    assert n == entry["n"] and len(edges) == entry["m"]
    m = len(edges)
    partners = [[f for f in range(m) if set(edges[e]).isdisjoint(edges[f])] for e in range(m)]
    pairs = [(e, f) for e in range(m) for f in partners[e] if e < f]

    nv = 0

    def fresh():
        nonlocal nv
        nv += 1
        return nv

    core_clauses = []
    order_var, var_info = {}, {}
    for e in range(m):
        for f, g in itertools.combinations(partners[e], 2):
            v = fresh()
            order_var[(e, f, g)] = v
            var_info[v] = ("order", e, f, g)

    def before(e, f, g):
        return order_var[(e, f, g)] if f < g else -order_var[(e, g, f)]

    for e in range(m):
        for f, g, h in itertools.combinations(partners[e], 3):
            x, y, z = before(e, f, g), before(e, g, h), before(e, f, h)
            core_clauses.append([-x, -y, z])
            core_clauses.append([x, y, -z])

    sign_var = {}
    for p in pairs:
        v = fresh()
        sign_var[p] = v
        var_info[v] = ("sign", p[0], p[1])

    incident = [[e for e, uv in enumerate(edges) if v in uv] for v in range(n)]
    choices = [
        [[row[0]] + list(tail) for tail in itertools.permutations(row[1:])]
        if len(row) >= 3
        else [row]
        for row in incident
    ]
    rotations = [[list(r) for r in orders] for orders in itertools.product(*choices)]
    case_vars = []
    for k in range(len(rotations)):
        v = fresh()
        case_vars.append(v)
        var_info[v] = ("case", k)
    core_clauses.append(list(case_vars))
    for x, y in itertools.combinations(case_vars, 2):
        core_clauses.append([-x, -y])
    nv0 = nv

    assert cnf_clauses[:len(core_clauses)] == core_clauses

    adj = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        adj[u].append((v, e))
        adj[v].append((u, e))

    expected_disj_sets = []

    def collect_path_disj(length, templates):
        paths = []

        def dfs(vs, es):
            if len(es) == length:
                if tuple(es) < tuple(es[::-1]):
                    paths.append((vs, es))
                return
            for w, e in adj[vs[-1]]:
                if w not in vs:
                    dfs(vs + [w], es + [e])

        for v in range(n):
            dfs([v], [])
        for vs, es in paths:
            rev = [tuple(edges[e]) != (vs[i], vs[i + 1]) for i, e in enumerate(es)]
            s = set()
            for tmpl in templates:
                lset = set()
                for i, row in enumerate(tmpl["rows"]):
                    for j, k in itertools.combinations(row, 2):
                        lit = before(es[i], es[j], es[k])
                        lset.add(-lit if rev[i] else lit)
                for key, bit in tmpl["signs"].items():
                    i, j = map(int, key.split(","))
                    e, f = es[i], es[j]
                    actual = bit ^ rev[i] ^ rev[j] ^ (e > f)
                    lit = sign_var[(min(e, f), max(e, f))]
                    lset.add(lit if actual else -lit)
                s.add(frozenset(lset))
            expected_disj_sets.append(s)

    collect_path_disj(4, indep_cats["p4"])
    collect_path_disj(5, indep_cats["p5"])

    c6_seen, c6_list = set(), []

    def dfs_c6(vs, es):
        if len(es) == 5:
            for w, e in adj[vs[-1]]:
                if w == vs[0] and e not in es:
                    key = frozenset(es + [e])
                    if key not in c6_seen:
                        c6_seen.add(key)
                        c6_list.append((vs, es + [e]))
            return
        for w, e in adj[vs[-1]]:
            if w not in vs and w > vs[0]:
                dfs_c6(vs + [w], es + [e])

    for v in range(n):
        dfs_c6([v], [])
    for vs, es in c6_list:
        vs_cyc = vs + [vs[0]]
        rev = [tuple(edges[e]) != (vs_cyc[i], vs_cyc[i + 1]) for i, e in enumerate(es)]
        s = set()
        for tmpl in indep_cats["c6"]:
            lset = set()
            for i, row in enumerate(tmpl["rows"]):
                for j, k in itertools.combinations(row, 2):
                    lit = before(es[i], es[j], es[k])
                    lset.add(-lit if rev[i] else lit)
            for key, bit in tmpl["signs"].items():
                i, j = map(int, key.split(","))
                e, f = es[i], es[j]
                actual = bit ^ rev[i] ^ rev[j] ^ (e > f)
                lit = sign_var[(min(e, f), max(e, f))]
                lset.add(lit if actual else -lit)
            s.add(frozenset(lset))
        expected_disj_sets.append(s)

    idx = len(core_clauses)
    aux_implies = collections.defaultdict(set)
    disjunctions = []
    while len(disjunctions) < len(expected_disj_sets):
        cl = cnf_clauses[idx]
        idx += 1
        if len(cl) == 2 and cl[0] < 0 and -cl[0] > nv0 and abs(cl[1]) <= nv0:
            aux_implies[-cl[0]].add(cl[1])
        else:
            assert all(x > nv0 for x in cl)
            disjunctions.append(cl)

    base_end = idx
    for d_sels, exp_s in zip(disjunctions, expected_disj_sets):
        assert {frozenset(aux_implies[sel]) for sel in d_sels} == exp_s
    max_aux = max(aux_implies.keys()) if aux_implies else nv0
    assert max_aux == hdr_vars

    base_sha256 = hashlib.sha256("\n".join(clause_lines[:base_end]).encode()).hexdigest()

    cube_units = None
    cut_start = base_end
    if is_cube:
        cube_units = []
        for u_i in range(3):
            cl = cnf_clauses[base_end + u_i]
            assert len(cl) == 1 and abs(cl[0]) <= nv0
            cube_units.append(cl[0])
        cut_start = base_end + 3

    forest_map = {}
    for sel in itertools.combinations(range(m), 4):
        deg = collections.Counter(v for e in sel for v in edges[e])
        if max(deg.values()) <= 2:
            parent = {v: v for v in deg}

            def find(v):
                while parent[v] != v:
                    parent[v] = parent[parent[v]]
                    v = parent[v]
                return v

            cyc = False
            for e in sel:
                u, v = find(edges[e][0]), find(edges[e][1])
                if u == v:
                    cyc = True
                    break
                parent[u] = v
            if not cyc:
                nv_sub = len(deg)
                if nv_sub == 8:
                    fam_idx = 0
                elif nv_sub == 7:
                    fam_idx = 1
                elif nv_sub == 6:
                    ap = [(i, j) for i, j in itertools.combinations(sel, 2) if not set(edges[i]).isdisjoint(edges[j])]
                    fam_idx = 2 if set(ap[0]) & set(ap[1]) else 3
                else:
                    fam_idx = 4
                fam = indep_cats["forests"][fam_idx]
                ee, rev_mask = ts2.match_subgraph_to_template(edges, sel, fam["edges"])
                lit_to_bit = {}
                bidx = 0
                for i, j, k in fam["comp_keys"]:
                    lit = before(ee[i], ee[j], ee[k])
                    pos_lit = -lit if ((rev_mask >> i) & 1) else lit
                    lit_to_bit[pos_lit] = (bidx, 1)
                    lit_to_bit[-pos_lit] = (bidx, 0)
                    bidx += 1
                for i, j in fam["sign_pairs"]:
                    e, f = ee[i], ee[j]
                    lit = sign_var[(min(e, f), max(e, f))]
                    flip = ((rev_mask >> i) & 1) ^ ((rev_mask >> j) & 1) ^ (e > f)
                    pos_lit = -lit if flip else lit
                    lit_to_bit[pos_lit] = (bidx, 1)
                    lit_to_bit[-pos_lit] = (bidx, 0)
                    bidx += 1
                forest_map[frozenset(sel)] = (fam, lit_to_bit)

    sub_to_forests = collections.defaultdict(list)
    for fset in forest_map:
        for r in range(1, 5):
            for sub in itertools.combinations(fset, r):
                sub_to_forests[frozenset(sub)].append(fset)

    verified_prime4 = verified_full = 0
    for cl_idx in range(cut_start, len(cnf_clauses)):
        cl = cnf_clauses[cl_idx]
        assert len(cl) > 0
        es_set, cases_neg = set(), []
        for lit in cl:
            v = abs(lit)
            assert v <= nv0
            info = var_info[v]
            if info[0] == "order":
                es_set.update((info[1], info[2], info[3]))
            elif info[0] == "sign":
                es_set.update((info[1], info[2]))
            elif info[0] == "case":
                assert lit < 0
                cases_neg.append(info[1])

        verified = False
        if not cases_neg and len(es_set) <= 4:
            for fset in sub_to_forests.get(frozenset(es_set), ()):
                fam, lit_to_bit = forest_map[fset]
                matching = fam["full"]
                all_in = True
                for lit in cl:
                    if -lit not in lit_to_bit:
                        all_in = False
                        break
                    bidx, req_val = lit_to_bit[-lit]
                    matching &= fam["compat"][bidx][req_val]
                    if matching == 0:
                        break
                if all_in and matching == 0:
                    verified = True
                    verified_prime4 += 1
                    break

        if not verified:
            ord_assign, sgn_assign = {}, {}
            for lit in cl:
                v = abs(lit)
                info = var_info[v]
                val_true = (lit < 0)
                if info[0] == "order":
                    ord_assign[(info[1], info[2], info[3])] = val_true
                elif info[0] == "sign":
                    sgn_assign[(info[1], info[2])] = 1 if val_true else 0

            def try_subgraph(sel):
                for e in sel:
                    pp = [f for f in sel if f in partners[e]]
                    for f, g in itertools.combinations(pp, 2):
                        if (e, f, g) not in ord_assign:
                            return False
                for e, f in itertools.combinations(sel, 2):
                    if f in partners[e] and (e, f) not in sgn_assign:
                        return False
                sel_idx = {e: i for i, e in enumerate(sel)}
                verts = sorted({v for e in sel for v in edges[e]})
                v_idx = {v: i for i, v in enumerate(verts)}
                sub_edges = [[v_idx[edges[e][0]], v_idx[edges[e][1]]] for e in sel]
                deg = collections.Counter(v for e in sel for v in edges[e])
                has_branch = max(deg.values()) >= 3
                sub_rows = []
                for e in sel:
                    pp = [f for f in sel if f in partners[e]]
                    before_cnt = {f: 0 for f in pp}
                    for f, g in itertools.combinations(pp, 2):
                        if ord_assign[(e, f, g)]:
                            before_cnt[g] += 1
                        else:
                            before_cnt[f] += 1
                    if sorted(before_cnt.values()) != list(range(len(pp))):
                        return True
                    sub_rows.append([sel_idx[f] for f in sorted(pp, key=lambda x: before_cnt[x])])
                sub_signs = {
                    (sel_idx[e], sel_idx[f]): sgn_assign[(e, f)]
                    for e, f in itertools.combinations(sel, 2)
                    if f in partners[e]
                }
                if has_branch:
                    if len(cases_neg) != 1:
                        return False
                    v_orders = rotations[cases_neg[0]]
                    sub_vord = [[sel_idx[e] for e in v_orders[v] if e in sel_idx] for v in verts]
                else:
                    sub_vord = [[sel_idx[e] for e in sel if v in edges[e]] for v in verts]
                return ah.indep_map_genus(len(verts), sub_edges, sub_rows, sub_vord, sub_signs) > 0

            if try_subgraph(sorted(es_set)):
                verified = True
                verified_full += 1
            else:
                zero_cross_extra = [
                    e for e in range(m)
                    if e not in es_set and all(not set(edges[e]).isdisjoint(edges[f]) for f in es_set)
                ]
                for add_k in (1, 2):
                    for extra in itertools.combinations(zero_cross_extra, add_k):
                        if try_subgraph(sorted(es_set | set(extra))):
                            verified = True
                            verified_full += 1
                            break
                    if verified:
                        break

        assert verified, f"[{group}/{name}] UNSOUND CUT CLAUSE {cl_idx}: {cl}"

    t1 = time.time()
    p_lc = subprocess.run([lrat_bin, str(cnf_path), str(lrat_path)], capture_output=True, text=True)
    dt_lc = time.time() - t1
    assert p_lc.returncode == 0 and "c VERIFIED" in p_lc.stdout, f"[{group}/{name}] lrat-check FAILED"

    return {
        "group": group,
        "name": name,
        "clauses": len(cnf_clauses),
        "base_end": base_end,
        "base_sha256": base_sha256,
        "cube_units": cube_units,
        "prime4_ok": verified_prime4,
        "full_ok": verified_full,
        "dt_lc": round(dt_lc, 2),
    }


def run_cake_lpr(entry, proofs_dir: Path, cake_bin: str):
    group, name = entry["group"], entry["name"]
    cnf_path = proofs_dir / group / name / "formula.cnf"
    lrat_path = proofs_dir / group / name / "proof.lrat"
    t2 = time.time()
    p_ck = subprocess.run([cake_bin, str(cnf_path), str(lrat_path)], capture_output=True, text=True)
    dt_ck = time.time() - t2
    assert p_ck.returncode == 0 and "s VERIFIED UNSAT" in p_ck.stdout, f"[{group}/{name}] cake_lpr FAILED"
    return group, name, round(dt_ck, 2)


def main():
    ap = argparse.ArgumentParser(description="First-principles clause-by-clause and LRAT/CakeLPR audit of v2 proofs.")
    ap.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST, help="Path to proof_manifest_v2.json.")
    ap.add_argument("--archives-dir", type=Path, default=None, help="Directory holding the 4 v2 .tar.xz archives (or split parts).")
    ap.add_argument("--proofs-dir", type=Path, default=WORK_DIR / "proofs", help="Directory for unpacked CNF/LRAT files.")
    ap.add_argument("--lrat-check", type=str, default=None, help="Path to compiled lrat-check binary (auto-built from checkers/ if omitted).")
    ap.add_argument("--cake-lpr", type=str, default=None, help="Optional path to HOL4/CakeML cake_lpr binary.")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--cake-workers", type=int, default=2)
    args = ap.parse_args()

    t0 = time.time()
    manifest = json.loads(args.manifest.read_text())
    proofs_dir = ensure_proofs_unpacked(args.proofs_dir, args.archives_dir, manifest)
    lrat_bin = ensure_lrat_check(args.lrat_check)
    entries = manifest["entries"]
    assert len(entries) == 66
    indep_cats = build_independent_catalogues_from_c()

    print("\n=== Auditing ALL 66/66 CNFs (9,482,551 clauses) + lrat-check ===", flush=True)
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(audit_unit, e, indep_cats, proofs_dir, lrat_bin) for e in entries]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            results.append(r)
            cu = f" cube={r['cube_units']}" if r["cube_units"] else ""
            print(
                f"  [PASS] {r['group']:13s} {r['name']:13s} cl={r['clauses']:6d} "
                f"(base={r['base_end']:5d}, p4={r['prime4_ok']:6d}, fu={r['full_ok']:2d}){cu} lc={r['dt_lc']:.2f}s",
                flush=True,
            )

    if args.cake_lpr:
        print("\n=== Running HOL4/CakeML cake_lpr on ALL 66/66 units ===", flush=True)
        ck_done = 0
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.cake_workers) as ex:
            futs = [ex.submit(run_cake_lpr, e, proofs_dir, args.cake_lpr) for e in entries]
            for fut in concurrent.futures.as_completed(futs):
                grp, nm, dt_ck = fut.result()
                ck_done += 1
                print(f"  [CAKELPR {ck_done:02d}/66] {grp:13s} {nm:13s} s VERIFIED UNSAT ({dt_ck:.2f}s)", flush=True)
        assert ck_done == 66

    print("\n=== Exhaustive Boolean Cube-Splitting Verification ===")
    for gname in ("db_8_8_1", "db_8_10_-1"):
        g_res = sorted([r for r in results if r["group"] == gname], key=lambda x: x["name"])
        assert len(g_res) == 8
        assert len({r["base_sha256"] for r in g_res}) == 1
        assert len({r["base_end"] for r in g_res}) == 1
        var_tuples = {tuple(abs(x) for x in r["cube_units"]) for r in g_res}
        assert len(var_tuples) == 1
        sign_tuples = {tuple(1 if x > 0 else -1 for x in r["cube_units"]) for r in g_res}
        assert sign_tuples == set(itertools.product((-1, 1), repeat=3))
        print(f"  [PASS] {gname}: 8/8 byte-identical base CNF + complete {{+,-}}^3 over {list(next(iter(var_tuples)))}")

    tot_cl = sum(r["clauses"] for r in results)
    tot_p4 = sum(r["prime4_ok"] for r in results)
    tot_fu = sum(r["full_ok"] for r in results)
    assert tot_cl == manifest["total_final_clauses"]
    assert tot_p4 == manifest["total_prime_cuts"]
    assert tot_fu == manifest["total_full_cuts"]
    print(f"\nALL 66/66 V2 PROOF UNITS VERIFIED in {time.time()-t0:.1f}s ({tot_cl:,} clauses).")


if __name__ == "__main__":
    main()
