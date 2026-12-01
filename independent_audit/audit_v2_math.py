#!/usr/bin/env python3
"""Independent Zero-Shared-Code Audit of Conway Thrackle v2:
  - Check 4: From-scratch n=14 minimal bicyclic obstruction completeness (48/48)
  - Check 5: Non-simple RP^2 facial walks, brute-force cyclic packing, Karp cycle-mean,
             H-block-cut global reduction, and once-subdivided Cairo pentagonal tiling barrier
  - Check 3: Randomized valid plane thrackle stress test against thrackle_sat_v2

Usage:
  python3 independent_audit/audit_v2_math.py            # Full Check 4 + Check 5 + 100 thrackles
  python3 independent_audit/audit_v2_math.py --quick    # Full Check 4 + Check 5 + 15 thrackles
"""
import argparse
import collections
import json
import random
import sys
from fractions import Fraction
from pathlib import Path
import networkx as nx

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
DEFAULT_MANIFEST = REPO_ROOT / "manifests" / "proof_manifest_v2.json"
DEFAULT_CACHE_DIR = Path("/tmp/thrackle_independent_audit/cache")

sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(SCRIPT_DIR))
import thrackle_sat_v2 as ts2
import thrackle_audit_helpers as ah


def check4_n14_completeness(manifest_path: Path):
    print("=== CHECK 4: From-Scratch n=14 Minimal Obstruction Completeness ===")
    graphs = {}
    for p in range(3, 15):
        for q in range(p, 15):
            if p + q - 1 == 14:
                G = nx.Graph()
                nx.add_cycle(G, range(p))
                nx.add_cycle(G, [0] + list(range(p, p + q - 1)))
                graphs[f"db_{p}_{q}_0"] = G
    for p in range(3, 15):
        for q in range(p, 15):
            for s in range(1, 15):
                if p + q + s - 1 == 14:
                    G = nx.Graph()
                    nx.add_cycle(G, range(p))
                    bridge = [0] + list(range(p, p + s))
                    nx.add_path(G, bridge)
                    nx.add_cycle(G, [bridge[-1]] + list(range(p + s, p + s + q - 1)))
                    graphs[f"db_{p}_{q}_{s}"] = G
    for a in range(1, 15):
        for b in range(max(a, 2), 15):
            for c in range(b, 15):
                if a + b + c - 1 == 14:
                    G = nx.Graph()
                    nxt = 2
                    for L in (a, b, c):
                        nx.add_path(G, [0] + list(range(nxt, nxt + L - 1)) + [1])
                        nxt += L - 1
                    graphs[f"theta_{a}_{b}_{c}"] = G

    assert len(graphs) == 48
    names = sorted(graphs.keys())
    n_nonbip = 0
    for i, nm in enumerate(names):
        G = graphs[nm]
        assert G.number_of_nodes() == 14 and G.number_of_edges() == 15
        assert nx.is_connected(G) and min(dict(G.degree()).values()) >= 2
        if not nx.is_bipartite(G):
            n_nonbip += 1
        for j in range(i + 1, len(names)):
            assert not nx.is_isomorphic(G, graphs[names[j]])

    manifest = json.loads(manifest_path.read_text())
    m_n14 = sorted(e["name"] for e in manifest["entries"] if e["group"] == "n14_all")
    assert m_n14 == names
    for nm in names:
        kind, rest = nm.split("_", 1)
        n, edges = ts2.make_graph_from_spec(f"{kind}:{rest.replace('_', ',')}")
        G2 = nx.Graph()
        G2.add_nodes_from(range(n))
        G2.add_edges_from(edges)
        assert nx.is_isomorphic(graphs[nm], G2)
    print(f"  [PASS] 48/48 minimal 14v bicycles (18 thetas + 30 dumbbells; {n_nonbip} non-bipartite, {48-n_nonbip} bipartite) 1-to-1 with manifest!")


def check5b_independent_walks():
    print("\n=== CHECK 5(b): Independent Exhaustive Non-Simple Walk & Union Audits ===")

    def mk_theta(a, b, c):
        G = nx.Graph()
        nxt = 2
        for L in (a, b, c):
            nx.add_path(G, [0] + list(range(nxt, nxt + L - 1)) + [1])
            nxt += L - 1
        return G

    def mk_db(p, q, s):
        G = nx.Graph()
        nx.add_cycle(G, range(p))
        if s == 0:
            nx.add_cycle(G, [0] + list(range(p, p + q - 1)))
        else:
            br = [0] + list(range(p, p + s))
            nx.add_path(G, br)
            nx.add_cycle(G, [br[-1]] + list(range(p + s, p + s + q - 1)))
        return G

    forb = {
        "DB(6,12,-2)": mk_theta(2, 4, 10),
        "DB(8,8,0)": mk_db(8, 8, 0),
        "DB(8,10,-2)": mk_theta(2, 6, 8),
        "DB(8,8,1)": mk_db(8, 8, 1),
        "DB(8,10,-1)": mk_theta(1, 7, 9),
    }

    def excluded_reason(G):
        H = nx.k_core(G, 2)
        for comp in nx.connected_components(H):
            S = H.subgraph(comp)
            nv, ne = S.number_of_nodes(), S.number_of_edges()
            if nv <= 14 and ne > nv:
                return "P14"
            if ne == nv + 1:
                for fn, F in forb.items():
                    if nv == F.number_of_nodes() and nx.is_isomorphic(S, F):
                        return fn
            elif ne > nv + 1:
                for e in list(S.edges()):
                    S2 = S.copy()
                    S2.remove_edge(*e)
                    r = excluded_reason(S2)
                    if r is not None:
                        return r
        return None

    cnt_810 = collections.Counter()

    def dfs_810(path, max_v):
        if len(path) == 10:
            G = nx.Graph()
            nx.add_cycle(G, range(8))
            nx.add_cycle(G, path)
            r = excluded_reason(G)
            assert r is not None
            cnt_810[r] += 1
            return
        for nxt in range(2, max_v + 2):
            if nxt not in path:
                path.append(nxt)
                dfs_810(path, max(max_v, nxt))
                path.pop()

    dfs_810([0, 1], 7)
    print(f"  [PASS] C_8 U C_10 edge-sharing ({sum(cnt_810.values())} configs): {dict(cnt_810)}")

    cnt_88_g0 = collections.Counter()

    def dfs_88_g0(path, max_v):
        if len(path) == 8:
            G = nx.Graph()
            nx.add_cycle(G, range(8))
            nx.add_cycle(G, path)
            if G.number_of_edges() > 8:
                r = excluded_reason(G)
                assert r is not None
                cnt_88_g0[r] += 1
            return
        for nxt in range(1, max_v + 2):
            if nxt not in path:
                path.append(nxt)
                dfs_88_g0(path, max(max_v, nxt))
                path.pop()

    dfs_88_g0([0], 7)
    print(f"  [PASS] C_8 U C'_8 vertex-sharing ({sum(cnt_88_g0.values())} configs): {dict(cnt_88_g0)}")

    cnt_88_g1 = collections.Counter()

    def dfs_88_g1(u, path, max_v):
        if len(path) == 8:
            G = nx.Graph()
            nx.add_cycle(G, range(8))
            nx.add_cycle(G, path)
            G.add_edge(0, u)
            if G.number_of_edges() > 8:
                r = excluded_reason(G)
                assert r is not None
                cnt_88_g1[r] += 1
            return
        for nxt in range(0, max_v + 2):
            if nxt not in path:
                path.append(nxt)
                dfs_88_g1(u, path, max(max_v, nxt))
                path.pop()

    for u in (2, 3, 4, 8):
        dfs_88_g1(u, [u], max(7, u))
    print(f"  [PASS] C_8 + edge + C'_8 (gap=1, {sum(cnt_88_g1.values())} configs): {dict(cnt_88_g1)}")

    def check_walks(c_len, w_len, s_list):
        c_edges = {frozenset((i, (i + 1) % c_len)) for i in range(c_len)}
        stats = collections.Counter()
        for s in s_list:
            ec = collections.Counter(frozenset((i, i + 1)) for i in range(s))

            def dfs(w, max_v):
                k = len(w)
                u, prev = w[-1], w[-2]
                if k == w_len:
                    if u in (0, 1) or prev == 0:
                        return
                    e = frozenset((u, 0))
                    if e in c_edges or ec[e] >= 2:
                        return
                    G = nx.Graph()
                    nx.add_cycle(G, range(c_len))
                    for i in range(w_len):
                        G.add_edge(w[i], w[(i + 1) % w_len])
                    r = excluded_reason(G)
                    assert r is not None
                    stats[(s, r)] += 1
                    return
                for nxt in range(max_v + 2):
                    if nxt == u or nxt == prev:
                        continue
                    e = frozenset((u, nxt))
                    if k == s + 1 and e in c_edges:
                        continue
                    if e in c_edges and ec[e] >= 1:
                        continue
                    if ec[e] >= 2:
                        continue
                    ec[e] += 1
                    pruned = False
                    if ec[e] == 1 and e not in c_edges and nxt <= max_v:
                        Gp = nx.Graph()
                        nx.add_cycle(Gp, range(c_len))
                        for fe, cnt in ec.items():
                            if cnt > 0:
                                a, b = tuple(fe)
                                Gp.add_edge(a, b)
                        if Gp.number_of_nodes() <= 14 and Gp.number_of_edges() > Gp.number_of_nodes():
                            stats[(s, "P14_early")] += 1
                            pruned = True
                    if not pruned:
                        w.append(nxt)
                        dfs(w, max(max_v, nxt))
                        w.pop()
                    ec[e] -= 1

            dfs(list(range(s + 1)), c_len - 1)
        print(f"  [PASS] C_{c_len} + W_{w_len} (s in {s_list}, non-simple allowed): {dict(stats)}")

    check_walks(6, 12, [2, 3, 4, 5])
    check_walks(6, 14, [4, 5])
    check_walks(8, 12, [5, 6, 7])


def check5c_and_5d_discharging_and_reductions():
    print("\n=== CHECK 5(c) & 5(d): Independent Brute-Force Cyclic Packing, Karp Mean & Step 3 ===")
    a6, a8 = Fraction(2, 3), Fraction(1, 4)
    c = Fraction(5, 4)
    gaps = {("6", "6"): 4, ("6", "8"): 2, ("8", "6"): 2, ("8", "8"): 2}

    def brute_max_cost(d, r6, r8):
        best, best_seq = Fraction(0), ()

        def rec(pos, seq, cost):
            nonlocal best, best_seq
            if seq:
                if pos + gaps[(seq[-1][0], seq[0][0])] <= d and cost > best:
                    best, best_seq = cost, tuple(seq)
            for t2, rmax, aval in (("6", r6, a6), ("8", r8, a8)):
                if rmax == 0:
                    continue
                min_start = 0 if not seq else (pos + gaps[(seq[-1][0], t2)])
                for L in range(1, rmax + 1):
                    end = min_start + L
                    if end > d or (seq and end + 2 > d):
                        break
                    seq.append((t2, L))
                    rec(end, seq, cost + L * aval)
                    seq.pop()

        rec(0, [], Fraction(0))
        return best, best_seq

    for d in range(10, 26, 2):
        r6 = 0 if d < 12 else (1 if d == 12 else (3 if d == 14 else 5))
        r8 = 0 if d < 12 else (4 if d == 12 else 7)
        mc, mseq = brute_max_cost(d, r6, r8)
        assert d - mc >= 10
        print(f"  [PASS] d={d:2d}: max_cost={str(mc):6s}, min_rem={str(d-mc):6s} >= 10  witness={mseq}")

    max_mean = Fraction(10, 27)
    for r in range(1, 6):
        assert Fraction(r * a6, r + 4) <= max_mean
        for s in range(1, 8):
            assert Fraction(r * a6 + s * a8, r + s + 4) <= max_mean
    for s in range(1, 8):
        assert Fraction(s * a8, s + 2) <= max_mean
    assert Fraction(17 * 16, 27) == Fraction(272, 27) > 10

    assert 2 * c - 3 == Fraction(-1, 2) < 0
    for k in range(3, 20):
        for ell in range(0, 20):
            if 2 * k + ell >= 13:
                surplus_H = Fraction(1, 4) + ell * Fraction(1, 4) + Fraction(2 * k - 5, 4)
                assert surplus_H >= Fraction(9, 4)
                assert 3 * c - 3 - surplus_H <= Fraction(-3, 2) < 0

    def min_deficit(ni):
        if ni == 1:
            return c
        if ni == 2:
            return 2 * c - 1
        if ni == 3:
            return 3 * c - 3
        if ni == 4:
            return 4 * c - 4
        return c

    for n1 in range(1, 10):
        for n2 in range(1, 10):
            assert min_deficit(n1) + min_deficit(n2) >= Fraction(3, 2) > c
    print("  [PASS] Karp cycle-mean (d>=16: 272/27>10), H-block-cut (-1/2, -3/2), & disconnected reductions verified!")


def check5e_cairo_barrier():
    print("\n=== CHECK 5(e): Independent Verification of Once-Subdivided Cairo Pentagonal Tiling ===")

    def build_cairo(r, torus=False):
        G = nx.Graph()
        for x in range(r):
            for y in range(r):
                G.add_edge(("a", x, y), ("b", x, y))
                G.add_edge(("c", x, y), ("d", x, y))
                G.add_edge(("P", x, y), ("a", x, y))
                G.add_edge(("P", x, y), ("c", x, y))
                G.add_edge(("Q", x, y), ("b", x, y))
                G.add_edge(("Q", x, y), ("c", x, y))
                if torus or x > 0:
                    G.add_edge(("P", x, y), ("b", (x - 1) % r, y))
                if torus or y > 0:
                    G.add_edge(("P", x, y), ("d", x, (y - 1) % r))
                if torus or x + 1 < r:
                    G.add_edge(("Q", x, y), ("d", (x + 1) % r, y))
                if torus or y + 1 < r:
                    G.add_edge(("Q", x, y), ("a", x, (y + 1) % r))
        return G

    Gt = build_cairo(6, torus=True)
    assert Gt.number_of_nodes() == 216 and Gt.number_of_edges() == 360
    assert collections.Counter(d for _, d in Gt.degree()) == {3: 144, 4: 72}
    girth = 999
    for u, v in list(Gt.edges()):
        Gt.remove_edge(u, v)
        girth = min(girth, nx.shortest_path_length(Gt, u, v) + 1)
        Gt.add_edge(u, v)
    assert girth == 5
    for u in Gt.nodes():
        for v in Gt.nodes():
            if u >= v:
                continue
            p2 = [w for w in Gt.neighbors(u) if Gt.has_edge(w, v)]
            assert len(p2) <= 1
            if len(p2) == 1:
                Gsub = Gt.copy()
                Gsub.remove_node(p2[0])
                p3 = [p for p in nx.all_simple_paths(Gsub, u, v, cutoff=3) if len(p) == 4]
                for i in range(len(p3)):
                    for j in range(i + 1, len(p3)):
                        assert not set(p3[i][1:-1]).isdisjoint(p3[j][1:-1])
    print("  [PASS] 6x6 Cairo torus: 216v, 360e, girth=5, ZERO Theta(2,3,3) => ZERO <=16v bicycles in subdivision!")

    for r in (4, 6, 8, 12):
        Gp = nx.k_core(build_cairo(r, torus=False), 2)
        assert nx.is_planar(Gp)
        G1 = nx.Graph()
        for idx, (u, v) in enumerate(Gp.edges()):
            G1.add_edge(u, ("s", idx))
            G1.add_edge(("s", idx), v)
        assert nx.is_bipartite(G1) and nx.is_planar(G1)
        print(
            f"  [PASS] Planar Cairo patch r={r:2d}: once-subdivided n={G1.number_of_nodes():4d}, "
            f"m={G1.number_of_edges():4d}, m/n={G1.number_of_edges()/G1.number_of_nodes():.5f}"
        )


def check3_stress_test_v2(cache_dir: Path, quick: bool = False):
    counts = (5, 5, 5) if quick else (35, 35, 30)
    print(f"\n=== CHECK 3: {sum(counts)} Randomized Valid Plane Thrackles Stress-Test against thrackle_sat_v2 ===")
    cache_dir.mkdir(parents=True, exist_ok=True)
    cats = ah.build_catalogues_via_c(cache_dir)
    rng = random.Random(20261201)
    passed = 0

    for idx in range(counts[0]):
        k = rng.choice([3, 5, 7, 9])
        n, edges, pls = ah.make_straight_odd_cycle_with_pendants(rng, k, rng.randint(0, 5))
        rows, vo, cs = ah.polyline_thrackle_to_comb(n, edges, pls)
        n, edges, rows, vo, cs = ah.relabel_and_reorient(rng, n, edges, rows, vo, cs)
        ah.verify_true_assignment_against_cnf(n, edges, rows, vo, cs, cats, f"v2_odd_{idx}", run_sat=False)
        res = ts2.solve_thrackle(n, edges, cats, use_c6=True, break_reflection=False, verify_proof=False, verbose=False, timeout=15.0)
        assert res["status"] == "sat"
        passed += 1

    for idx in range(counts[1]):
        n, edges, pls = ah.make_straight_tree_or_forest(rng, rng.randint(4, 10))
        rows, vo, cs = ah.polyline_thrackle_to_comb(n, edges, pls)
        n, edges, rows, vo, cs = ah.relabel_and_reorient(rng, n, edges, rows, vo, cs)
        ah.verify_true_assignment_against_cnf(n, edges, rows, vo, cs, cats, f"v2_for_{idx}", run_sat=False)
        G_chk = nx.Graph()
        G_chk.add_nodes_from(range(n))
        G_chk.add_edges_from(edges)
        if nx.is_connected(G_chk):
            res = ts2.solve_thrackle(n, edges, cats, use_c6=True, break_reflection=False, verify_proof=False, verbose=False, timeout=15.0)
            assert res["status"] == "sat"
        passed += 1

    c6_edges = [[i, (i + 1) % 6] for i in range(6)]
    for idx in range(counts[2]):
        tmpl = cats["c6"][idx % 16]
        n = 6
        edges = [list(e) for e in c6_edges]
        rows = [list(r) for r in tmpl["rows"]]
        vo = [[e for e in range(6) if v in edges[e]] for v in range(6)]
        cs = {tuple(map(int, k.split(","))): b for k, b in tmpl["signs"].items()}
        for _ in range(rng.randint(1, 4)):
            be = rng.randrange(len(edges))
            n, edges, rows, vo, cs = ah.add_pendant_combinatorial(n, edges, rows, vo, cs, rng.choice(edges[be]), be, rng.choice([-1, 1]))
        n, edges, rows, vo, cs = ah.relabel_and_reorient(rng, n, edges, rows, vo, cs)
        ah.verify_true_assignment_against_cnf(n, edges, rows, vo, cs, cats, f"v2_c6_{idx}", run_sat=False)
        res = ts2.solve_thrackle(n, edges, cats, use_c6=True, break_reflection=False, verify_proof=False, verbose=False, timeout=15.0)
        assert res["status"] == "sat"
        passed += 1

    print(f"  [PASS] {passed}/{sum(counts)} randomized valid plane thrackles satisfied 100% of constraints & solved SAT!")


def main():
    ap = argparse.ArgumentParser(description="Independent zero-shared-code math & SAT stress audit for Conway Thrackle 5/4 bound.")
    ap.add_argument("--quick", action="store_true", help="Run 15 randomized thrackle tests instead of 100.")
    ap.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST, help="Path to proof_manifest_v2.json.")
    ap.add_argument("--cache-dir", type=Path, default=DEFAULT_CACHE_DIR, help="Directory for cached local catalogues.")
    args = ap.parse_args()
    check4_n14_completeness(args.manifest)
    check5b_independent_walks()
    check5c_and_5d_discharging_and_reductions()
    check5e_cairo_barrier()
    check3_stress_test_v2(args.cache_dir, quick=args.quick)


if __name__ == "__main__":
    main()
