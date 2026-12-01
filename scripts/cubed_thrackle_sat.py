#!/usr/bin/env python3
"""Exhaustive 2^k Boolean cube-split CaDiCaL 1.9.5 CEGAR thrackle solver.

Mathematically 100% sound with ZERO symmetry breaking (break_reflection=False):
Given any graph G=(V,E), builds the exact base CNF F (transitivity, exact one-hot
original vertex rotations, P4/P5/C6 exhaustive plane-map templates). Picks k
Boolean variables (v_0, ..., v_{k-1}) from F and partitions ALL assignments into
the 2^k exhaustive unit-clause cubes (s_0*v_0) & ... & (s_{k-1}*v_{k-1}),
s_j in {+1, -1}. Each cube runs independent CEGAR refinement (adding only sound
necessary prime4 linear-forest / branch-guarded genus>0 blocking clauses) and
emits its own formula.cnf + proof.lrat verified by strict_rup_check, lrat-check,
and HOL4/CakeML formally verified cake_lpr.

Since the 2^k cubes exhaust all Boolean assignments to (v_0, ..., v_{k-1}),
UNSAT across all 2^k cubes proves F (and hence thrackleability of G) UNSAT.
"""
import argparse
import collections
import itertools
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from pysat.solvers import Cadical195

sys.path.insert(0, str(Path(__file__).resolve().parent))
from thrackle_sat_v2 import (
    build_local_catalogues,
    check_orientable_map,
    make_graph_from_spec,
    match_subgraph_to_template,
)


def build_base_model(spec: str, cats, use_c6: bool = True, n_split: int = 3):
    n, edges = make_graph_from_spec(spec)
    m = len(edges)
    partners = [[f for f in range(m) if set(edges[e]).isdisjoint(edges[f])] for e in range(m)]
    pairs = [(e, f) for e in range(m) for f in partners[e] if e < f]

    nv = 0
    base_clauses = []

    def fresh():
        nonlocal nv
        nv += 1
        return nv

    def add_base(cl):
        base_clauses.append(list(cl))

    order_var = {}
    for e in range(m):
        for f, g in itertools.combinations(partners[e], 2):
            order_var[(e, f, g)] = fresh()

    def before(e, f, g):
        return order_var[(e, f, g)] if f < g else -order_var[(e, g, f)]

    for e in range(m):
        for f, g, h in itertools.combinations(partners[e], 3):
            x, y, z = before(e, f, g), before(e, g, h), before(e, f, h)
            add_base([-x, -y, z])
            add_base([x, y, -z])

    sign_var = {p: fresh() for p in pairs}

    incident = [[e for e, uv in enumerate(edges) if v in uv] for v in range(n)]
    choices = [
        [[row[0]] + list(tail) for tail in itertools.permutations(row[1:])]
        if len(row) >= 3
        else [row]
        for row in incident
    ]
    rotations = [[list(r) for r in orders] for orders in itertools.product(*choices)]
    case_vars = [fresh() for _ in rotations]
    add_base(case_vars)
    for x, y in itertools.combinations(case_vars, 2):
        add_base([-x, -y])

    adj = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        adj[u].append((v, e))
        adj[v].append((u, e))

    def add_path_templates(length, templates):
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
            sels = []
            for tmpl in templates:
                sel = fresh()
                sels.append(sel)
                for i, row in enumerate(tmpl["rows"]):
                    for j, k in itertools.combinations(row, 2):
                        lit = before(es[i], es[j], es[k])
                        add_base([-sel, -lit if rev[i] else lit])
                for key, bit in tmpl["signs"].items():
                    i, j = map(int, key.split(","))
                    e, f = es[i], es[j]
                    actual = bit ^ rev[i] ^ rev[j] ^ (e > f)
                    lit = sign_var[(min(e, f), max(e, f))]
                    add_base([-sel, lit if actual else -lit])
            add_base(sels)

    add_path_templates(4, cats["p4"])
    add_path_templates(5, cats["p5"])

    if use_c6:
        c6_seen = set()
        c6_list = []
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
            sels = []
            for tmpl in cats["c6"]:
                sel = fresh()
                sels.append(sel)
                for i, row in enumerate(tmpl["rows"]):
                    for j, k in itertools.combinations(row, 2):
                        lit = before(es[i], es[j], es[k])
                        add_base([-sel, -lit if rev[i] else lit])
                for key, bit in tmpl["signs"].items():
                    i, j = map(int, key.split(","))
                    e, f = es[i], es[j]
                    actual = bit ^ rev[i] ^ rev[j] ^ (e > f)
                    lit = sign_var[(min(e, f), max(e, f))]
                    add_base([-sel, lit if actual else -lit])
            add_base(sels)

    ok_keys = list(order_var.keys())
    split_vars = [
        sign_var[pairs[len(pairs) // 3]],
        order_var[ok_keys[len(ok_keys) // 4]],
        order_var[ok_keys[3 * len(ok_keys) // 4]],
        sign_var[pairs[2 * len(pairs) // 3]],
    ][:n_split]

    forest_tables = {}
    for fam in cats["forests"]:
        codes = fam["allowed_codes"]
        width = len(fam["comp_keys"]) + len(fam["sign_pairs"])
        full = (1 << len(codes)) - 1
        compat = []
        for i in range(width):
            one = 0
            for j, c in enumerate(codes):
                if (c >> i) & 1:
                    one |= 1 << j
            compat.append((full ^ one, one))
        forest_tables[fam["name"]] = (full, compat, frozenset(codes))

    quartet_forest_layouts = []
    quartet_branch_layouts = []
    for sel in itertools.combinations(range(m), 4):
        deg = collections.Counter(v for e in sel for v in edges[e])
        has_branch = max(deg.values()) >= 3
        is_lf = False
        if not has_branch:
            parent = {v: v for v in deg}
            def find(v):
                while parent[v] != v:
                    parent[v] = parent[parent[v]]
                    v = parent[v]
                return v
            cyclic = False
            for e in sel:
                u, v = find(edges[e][0]), find(edges[e][1])
                if u == v:
                    cyclic = True
                    break
                parent[u] = v
            if not cyclic:
                nv_sub = len(deg)
                if nv_sub == 8:
                    fi = 0
                elif nv_sub == 7:
                    fi = 1
                elif nv_sub == 6:
                    ap = [(i, j) for i, j in itertools.combinations(sel, 2) if not set(edges[i]).isdisjoint(edges[j])]
                    fi = 2 if set(ap[0]) & set(ap[1]) else 3
                else:
                    fi = 4
                fam = cats["forests"][fi]
                ee, rm = match_subgraph_to_template(edges, sel, fam["edges"])
                lits = []
                for i, j, k in fam["comp_keys"]:
                    lit = before(ee[i], ee[j], ee[k])
                    lits.append(-lit if (rm >> i) & 1 else lit)
                for i, j in fam["sign_pairs"]:
                    e, f = ee[i], ee[j]
                    lit = sign_var[(min(e, f), max(e, f))]
                    flip = ((rm >> i) & 1) ^ ((rm >> j) & 1) ^ (e > f)
                    lits.append(-lit if flip else lit)
                quartet_forest_layouts.append((sel, lits, fam["name"]))
                is_lf = True
        if not is_lf:
            lits = []
            for e in sel:
                pp = [f for f in sel if f in partners[e]]
                for f, g in itertools.combinations(pp, 2):
                    lits.append(before(e, f, g))
            for e, f in itertools.combinations(sel, 2):
                if f in partners[e]:
                    lits.append(sign_var[(e, f)])
            quartet_branch_layouts.append((sel, lits, has_branch))

    return {
        "n": n, "m": m, "edges": edges, "partners": partners, "pairs": pairs,
        "nv": nv, "base_clauses": base_clauses, "order_var": order_var,
        "before": before, "sign_var": sign_var, "rotations": rotations,
        "case_vars": case_vars, "split_vars": split_vars,
        "forest_tables": forest_tables,
        "quartet_forest_layouts": quartet_forest_layouts,
        "quartet_branch_layouts": quartet_branch_layouts,
    }


def solve_cubed_target(
    name: str,
    spec: str,
    out_root: Path,
    n_split: int = 3,
    cube_ids=None,
    timeout_per_cube: float = 420.0,
    batch_size: int = 128,
    workers: int = 4,
):
    cats = build_local_catalogues(Path("/tmp/thrackle"))
    M = build_base_model(spec, cats, use_c6=True, n_split=n_split)
    n, m, edges, partners = M["n"], M["m"], M["edges"], M["partners"]
    nv, base_clauses, before, sign_var = M["nv"], M["base_clauses"], M["before"], M["sign_var"]
    rotations, case_vars, split_vars = M["rotations"], M["case_vars"], M["split_vars"]
    forest_tables = M["forest_tables"]
    quartet_forest_layouts = M["quartet_forest_layouts"]
    quartet_branch_layouts = M["quartet_branch_layouts"]

    out_dir = out_root / name
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "split_meta.json").write_text(json.dumps({
        "name": name, "spec": spec, "n": n, "m": m, "vars": nv,
        "base_clauses": len(base_clauses), "split_vars": split_vars,
        "num_cubes": 1 << n_split, "break_reflection": False,
    }, indent=2) + "\n")

    def solve_one_cube(cube_id: int):
        cdir = out_dir / f"cube_{cube_id:02d}"
        rfile = cdir / "result.json"
        if rfile.exists():
            old = json.loads(rfile.read_text())
            if old.get("status") == "unsat" and old.get("cake_lpr_ok") and old.get("lrat_check_ok"):
                return old, True
        cdir.mkdir(parents=True, exist_ok=True)
        cube_lits = [split_vars[b] if ((cube_id >> b) & 1) else -split_vars[b] for b in range(n_split)]
        clauses = [list(cl) for cl in base_clauses] + [[lit] for lit in cube_lits]
        solver = Cadical195(bootstrap_with=clauses)
        prime_cache = {}
        t0 = time.time()
        iters = 0
        pcuts = 0
        fcuts = 0
        status = "unknown"

        while time.time() - t0 < timeout_per_cube:
            if not solver.solve():
                status = "unsat"
                break
            iters += 1
            model = solver.get_model()
            val = [False] * (nv + 1)
            for lit in model:
                if lit > 0:
                    val[lit] = True
            def lit_true(lit):
                return val[lit] if lit > 0 else (not val[-lit])

            active_case = next(i for i, z in enumerate(case_vars) if val[z])
            v_orders = rotations[active_case]
            rows = [
                sorted(partners[e], key=lambda f: sum(lit_true(before(e, g, f)) for g in partners[e] if g != f))
                for e in range(m)
            ]
            c_signs = {p: int(val[v]) for p, v in sign_var.items()}
            full_res = check_orientable_map(n, edges, rows, v_orders, c_signs, require_connected=True)
            if full_res["is_plane"]:
                status = "sat"
                break

            added = 0
            for sel, lits, fname in quartet_forest_layouts:
                full_mask, compat, allowed = forest_tables[fname]
                code = 0
                for i, lit in enumerate(lits):
                    if lit_true(lit):
                        code |= 1 << i
                if code not in allowed:
                    pkey = (fname, code)
                    active = prime_cache.get(pkey)
                    if active is None:
                        act = list(range(len(lits)))
                        for i in list(act):
                            matching = full_mask
                            for j in act:
                                if j == i:
                                    continue
                                matching &= compat[j][(code >> j) & 1]
                                if matching == 0:
                                    break
                            if matching == 0:
                                act.remove(i)
                        active = tuple(act)
                        prime_cache[pkey] = active
                    cl = [-lits[i] if ((code >> i) & 1) else lits[i] for i in active]
                    clauses.append(cl)
                    solver.add_clause(cl)
                    added += 1
                    pcuts += 1
                    if added >= batch_size:
                        break
            if added == 0:
                for sel, lits, has_branch in quartet_branch_layouts:
                    sel_idx = {e: i for i, e in enumerate(sel)}
                    verts = sorted({v for e in sel for v in edges[e]})
                    v_idx = {v: i for i, v in enumerate(verts)}
                    se = [[v_idx[edges[e][0]], v_idx[edges[e][1]]] for e in sel]
                    sr = [[sel_idx[f] for f in rows[e] if f in sel_idx] for e in sel]
                    sv = [[sel_idx[e] for e in v_orders[v] if e in sel_idx] for v in verts]
                    ss = {(sel_idx[e], sel_idx[f]): c_signs[(e, f)] for e, f in itertools.combinations(sel, 2) if f in partners[e]}
                    if check_orientable_map(len(verts), se, sr, sv, ss, require_connected=False)["genus"] > 0:
                        cl = [-lit if lit_true(lit) else lit for lit in lits]
                        if has_branch:
                            cl.append(-case_vars[active_case])
                        clauses.append(cl)
                        solver.add_clause(cl)
                        added += 1
                        fcuts += 1
                        if added >= batch_size:
                            break
            if added == 0:
                raise RuntimeError("No <=4 edge obstruction found")

        dt = time.time() - t0
        solver.delete()
        res = {
            "cube": cube_id, "cube_lits": cube_lits, "status": status,
            "solve_s": round(dt, 2), "iters": iters,
            "prime_cuts": pcuts, "full_cuts": fcuts,
            "final_clauses": len(clauses), "break_reflection": False,
        }
        if status == "unsat":
            cnf_path = cdir / "formula.cnf"
            with cnf_path.open("w") as f:
                f.write(f"p cnf {nv} {len(clauses)}\n")
                for cl in clauses:
                    f.write(" ".join(map(str, cl)) + " 0\n")
            tp = time.time()
            ps = Cadical195(bootstrap_with=clauses, with_proof=True)
            assert ps.solve() is False
            plines = ps.get_proof()
            ps.delete()
            drat_path = cdir / "proof.drat"
            with drat_path.open("w") as f:
                for line in plines:
                    f.write(line + "\n")
            lrat_path = cdir / "proof.lrat"
            p1 = subprocess.run(["/tmp/thrackle/drat-trim", str(cnf_path), str(drat_path), "-L", str(lrat_path)], capture_output=True, text=True)
            assert p1.returncode == 0 and "VERIFIED" in p1.stdout, p1.stdout
            p2 = subprocess.run(["/tmp/thrackle/strict_rup_check", str(cnf_path), str(lrat_path)], capture_output=True, text=True)
            p3 = subprocess.run(["/tmp/thrackle/lrat-check", str(cnf_path), str(lrat_path)], capture_output=True, text=True)
            p4 = subprocess.run(["/tmp/thrackle/cake_lpr/cake_lpr", str(cnf_path), str(lrat_path)], capture_output=True, text=True)
            res["replay_s"] = round(time.time() - tp, 2)
            res["drat_lines"] = len(plines)
            res["strict_rup_ok"] = p2.returncode == 0 and "VERIFIED STRICT RUP" in p2.stdout
            res["lrat_check_ok"] = p3.returncode == 0 and "VERIFIED" in p3.stdout
            res["cake_lpr_ok"] = p4.returncode == 0 and "s VERIFIED UNSAT" in p4.stdout
            drat_path.unlink(missing_ok=True)
        rfile.write_text(json.dumps(res, indent=2) + "\n")
        return res, False

    all_ids = list(range(1 << n_split)) if cube_ids is None else list(cube_ids)
    t_all = time.time()
    for i in range(0, len(all_ids), workers):
        batch = all_ids[i : i + workers]
        pids = {}
        for cid in batch:
            pid = os.fork()
            if pid == 0:
                try:
                    r, reused = solve_one_cube(cid)
                    print(f"[{name}] CUBE {cid:02d}/{1<<n_split} {'[reused]' if reused else 'DONE'}: {json.dumps(r)}", flush=True)
                    os._exit(0)
                except Exception as ex:
                    print(f"[{name}] CUBE {cid:02d} ERROR: {ex}", flush=True)
                    os._exit(1)
            pids[pid] = cid
        for pid in list(pids):
            _, st = os.waitpid(pid, 0)
            assert st == 0, f"Cube {pids[pid]} exited with {st}"

    all_res = [json.loads((out_dir / f"cube_{cid:02d}" / "result.json").read_text()) for cid in range(1 << n_split) if (out_dir / f"cube_{cid:02d}" / "result.json").exists()]
    ok = sum(1 for r in all_res if r.get("status") == "unsat" and r.get("cake_lpr_ok") and r.get("lrat_check_ok"))
    print(f"[{name}] SUMMARY: {ok}/{1<<n_split} UNSAT+LRAT+CAKELPR in {time.time()-t_all:.1f}s!", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("name")
    ap.add_argument("spec")
    ap.add_argument("--out-root", type=Path, default=Path("/tmp/thrackle/v2_cubed"))
    ap.add_argument("--n-split", type=int, default=3)
    ap.add_argument("--timeout", type=float, default=420.0)
    ap.add_argument("--batch", type=int, default=128)
    ap.add_argument("--workers", type=int, default=4)
    args = ap.parse_args()
    solve_cubed_target(args.name, args.spec, args.out_root, n_split=args.n_split, timeout_per_cube=args.timeout, batch_size=args.batch, workers=args.workers)
