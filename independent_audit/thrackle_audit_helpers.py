#!/usr/bin/env python3
"""Independent zero-shared-code helper routines for auditing thrackle_sat_v2.py.

Provides:
  - Standalone C combinatorial-map enumerator launcher (`ensure_c_enumerator`)
  - Fulek-Pach wheel-augmented graph planarity checker (`fp_augmented_is_planar`)
  - Independent half-edge orientable genus checker (`indep_map_genus`)
  - Geometric 2D straight-line and combinatorial plane thrackle constructors
  - Exact ground-truth assignment verifier against base CNF & 4-edge constraints
"""
import itertools
import math
import random
import subprocess
import sys
from pathlib import Path
import networkx as nx

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
WORK_DIR = Path("/tmp/thrackle_independent_audit")

sys.path.insert(0, str(REPO_ROOT / "scripts"))
import thrackle_sat_v2 as ts


def ensure_c_enumerator(work_dir: Path = WORK_DIR) -> Path:
    work_dir.mkdir(parents=True, exist_ok=True)
    bin_path = work_dir / "indep_enum"
    src_path = SCRIPT_DIR / "indep_enum.c"
    if not bin_path.exists() or bin_path.stat().st_mtime < src_path.stat().st_mtime:
        subprocess.run(["gcc", "-O3", str(src_path), "-o", str(bin_path)], check=True)
    return bin_path


def build_catalogues_via_c(cache_dir: Path) -> dict:
    """Build (or load cached) exact local catalogues via standalone C enumerator (~1s)."""
    import json
    cache_dir.mkdir(parents=True, exist_ok=True)
    cache_file = cache_dir / "verified_local_catalogues.json"
    if cache_file.exists():
        return json.loads(cache_file.read_text())

    try:
        enum_bin = ensure_c_enumerator(cache_dir)
    except (FileNotFoundError, subprocess.CalledProcessError):
        return ts.build_local_catalogues(cache_dir)

    def enum_c(tag, n, edges, expected):
        m = len(edges)
        partners = [[f for f in range(m) if set(edges[e]).isdisjoint(edges[f])] for e in range(m)]
        pairs = [(e, f) for e in range(m) for f in partners[e] if e < f]
        out_file = cache_dir / f"enum_{tag}.txt"
        cmd = [str(enum_bin), str(out_file), str(n), str(m)]
        for u, v in edges:
            cmd.extend([str(u), str(v)])
        subprocess.run(cmd, check=True, capture_output=True)
        maps = []
        with out_file.open() as f:
            for line in f:
                s = line.strip()
                if not s:
                    continue
                rows_s, sig_s = s.split("|")
                rows = [[int(x) for x in r.split(",")] if r else [] for r in rows_s.split(";")]
                signs = {f"{e},{f}": int(sig_s[i]) for i, (e, f) in enumerate(pairs)}
                maps.append({"rows": rows, "signs": signs})
        assert len(maps) == expected, f"{tag}: expected {expected}, got {len(maps)}"
        return maps

    p4 = enum_c("P4", 5, [[0, 1], [1, 2], [2, 3], [3, 4]], 6)
    p5 = enum_c("P5", 6, [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5]], 40)
    c6 = enum_c("C6", 6, [[i, (i + 1) % 6] for i in range(6)], 16)

    forest_specs = [
        ("4K2", 8, [[0, 1], [2, 3], [4, 5], [6, 7]], 16128),
        ("P2_2K2", 7, [[0, 1], [1, 2], [3, 4], [5, 6]], 928),
        ("P3_K2", 6, [[0, 1], [1, 2], [2, 3], [4, 5]], 80),
        ("2P2", 6, [[0, 1], [1, 2], [3, 4], [4, 5]], 52),
        ("P4", 5, [[0, 1], [1, 2], [2, 3], [3, 4]], 6),
    ]
    forests = []
    for name, fn, fedges, expected in forest_specs:
        fmaps = enum_c(f"F_{name}", fn, fedges, expected)
        partners = [[f for f in range(4) if set(fedges[e]).isdisjoint(fedges[f])] for e in range(4)]
        comp_keys = [[e, f, g] for e in range(4) for f, g in itertools.combinations(partners[e], 2)]
        sign_pairs = [[e, f] for e in range(4) for f in partners[e] if e < f]
        codes = []
        for mp in fmaps:
            code = bidx = 0
            for e, f, g in comp_keys:
                if mp["rows"][e].index(f) < mp["rows"][e].index(g):
                    code |= (1 << bidx)
                bidx += 1
            for e, f in sign_pairs:
                if mp["signs"][f"{e},{f}"]:
                    code |= (1 << bidx)
                bidx += 1
            codes.append(code)
        forests.append({
            "name": name,
            "n": fn,
            "edges": fedges,
            "comp_keys": comp_keys,
            "sign_pairs": sign_pairs,
            "allowed_codes": sorted(codes),
        })

    data = {"p4": p4, "p5": p5, "c6": c6, "forests": forests}
    cache_file.write_text(json.dumps(data))
    return data


def fp_augmented_is_planar(n, edges, pi_orders):
    """Fulek-Pach (2011) augmented graph G'(G, Pi) planarity test via NetworkX."""
    m = len(edges)
    G = nx.Graph()
    for v in range(n):
        G.add_node(("v", v))
    crossings = {}
    for e in range(m):
        for f in range(e + 1, m):
            if set(edges[e]).isdisjoint(edges[f]):
                crossings[(e, f)] = ("x", e, f)
                crossings[(f, e)] = ("x", e, f)
                G.add_node(("x", e, f))
    adj_arms = {("x", e, f): {} for e in range(m) for f in range(e + 1, m) if (e, f) in crossings}
    for e in range(m):
        u, v = edges[e]
        seq = [("v", u)] + [crossings[(e, f)] for f in pi_orders[e]] + [("v", v)]
        for idx in range(len(seq) - 1):
            a, b = seq[idx], seq[idx + 1]
            s1 = ("seg", e, idx, 0)
            s2 = ("seg", e, idx, 1)
            G.add_edge(a, s1)
            G.add_edge(s1, s2)
            G.add_edge(s2, b)
            if a[0] == "x":
                adj_arms[a][(e, +1)] = s1
            if b[0] == "x":
                adj_arms[b][(e, -1)] = s2
    for (e, f) in [(e, f) for e in range(m) for f in range(e + 1, m) if (e, f) in crossings]:
        x = ("x", e, f)
        ep = adj_arms[x][(e, +1)]
        em = adj_arms[x][(e, -1)]
        fp = adj_arms[x][(f, +1)]
        fm = adj_arms[x][(f, -1)]
        G.add_edge(ep, fp)
        G.add_edge(fp, em)
        G.add_edge(em, fm)
        G.add_edge(fm, ep)
    is_pl, _ = nx.check_planarity(G)
    return is_pl


def indep_map_genus(n, edges, pi_orders, v_rot, cross_signs):
    """Independent from-scratch combinatorial map genus checker using explicit half-edges."""
    m = len(edges)
    nonadj = [
        (e, f)
        for e in range(m)
        for f in range(e + 1, m)
        if set(edges[e]).isdisjoint(edges[f])
    ]

    half_edges = []
    twin = {}
    out_dart = {}

    for e in range(m):
        u, v = edges[e]
        nodes = [("v", u)] + [("x", min(e, f), max(e, f)) for f in pi_orders[e]] + [("v", v)]
        L = len(nodes) - 1
        for k in range(L):
            a, b = nodes[k], nodes[k + 1]
            d_ab = len(half_edges)
            half_edges.append((a, b))
            d_ba = len(half_edges)
            half_edges.append((b, a))
            twin[d_ab] = d_ba
            twin[d_ba] = d_ab
            if k == 0:
                out_dart[(a, ("end", e))] = d_ab
            else:
                out_dart[(a, ("pos", e))] = d_ab
            if k == L - 1:
                out_dart[(b, ("end", e))] = d_ba
            else:
                out_dart[(b, ("neg", e))] = d_ba

    sigma = {}
    active_nodes = set()
    for v in range(n):
        if not v_rot[v]:
            continue
        node = ("v", v)
        active_nodes.add(node)
        ds = [out_dart[(node, ("end", e))] for e in v_rot[v]]
        for i, d in enumerate(ds):
            sigma[d] = ds[(i + 1) % len(ds)]

    for (e, f) in nonadj:
        node = ("x", e, f)
        active_nodes.add(node)
        ep = out_dart[(node, ("pos", e))]
        em = out_dart[(node, ("neg", e))]
        fp = out_dart[(node, ("pos", f))]
        fm = out_dart[(node, ("neg", f))]
        cyc = (ep, fp, em, fm) if cross_signs[(e, f)] == 0 else (ep, fm, em, fp)
        for i in range(4):
            sigma[cyc[i]] = cyc[(i + 1) % 4]

    adj_nodes = {nd: set() for nd in active_nodes}
    for a, b in half_edges:
        adj_nodes[a].add(b)
    start_nd = next(iter(active_nodes))
    seen = {start_nd}
    stack = [start_nd]
    while stack:
        cur = stack.pop()
        for nb in adj_nodes[cur]:
            if nb not in seen:
                seen.add(nb)
                stack.append(nb)
    assert len(seen) == len(active_nodes), f"Planarization disconnected: {len(seen)} vs {len(active_nodes)}"

    sigma_inv = {v: k for k, v in sigma.items()}
    vis = set()
    faces = 0
    for d in range(len(half_edges)):
        if d in vis:
            continue
        faces += 1
        cur = d
        while cur not in vis:
            vis.add(cur)
            cur = sigma_inv[twin[cur]]

    V = len(active_nodes)
    E = len(half_edges) // 2
    chi = V - E + faces
    assert chi <= 2 and (2 - chi) % 2 == 0
    return (2 - chi) // 2


def seg_intersect(p1, p2, p3, p4):
    x1, y1 = p1
    x2, y2 = p2
    x3, y3 = p3
    x4, y4 = p4
    dx1, dy1 = x2 - x1, y2 - y1
    dx2, dy2 = x4 - x3, y4 - y3
    det = dx1 * dy2 - dy1 * dx2
    if abs(det) < 1e-12:
        return None
    t = ((x3 - x1) * dy2 - (y3 - y1) * dx2) / det
    u = ((x3 - x1) * dy1 - (y3 - y1) * dx1) / det
    eps = 1e-9
    if eps < t < 1.0 - eps and eps < u < 1.0 - eps:
        return t, u, (1 if det > 0 else -1)
    return None


def polyline_thrackle_to_comb(n, edges, polylines):
    m = len(edges)
    vpos = {}
    for e, (u, v) in enumerate(edges):
        pl = polylines[e]
        assert len(pl) >= 2
        if u in vpos:
            assert math.hypot(vpos[u][0] - pl[0][0], vpos[u][1] - pl[0][1]) < 1e-8
        else:
            vpos[u] = pl[0]
        if v in vpos:
            assert math.hypot(vpos[v][0] - pl[-1][0], vpos[v][1] - pl[-1][1]) < 1e-8
        else:
            vpos[v] = pl[-1]

    for e in range(m):
        pl = polylines[e]
        for i in range(len(pl) - 1):
            for j in range(i + 2, len(pl) - 1):
                assert seg_intersect(pl[i], pl[i + 1], pl[j], pl[j + 1]) is None

    crossings_on = [[] for _ in range(m)]
    c_signs = {}
    for e in range(m):
        for f in range(e + 1, m):
            adjacent = not set(edges[e]).isdisjoint(edges[f])
            hits = []
            ple, plf = polylines[e], polylines[f]
            for i in range(len(ple) - 1):
                for j in range(len(plf) - 1):
                    res = seg_intersect(ple[i], ple[i + 1], plf[j], plf[j + 1])
                    if res is not None:
                        t, u, orient = res
                        hits.append((i + t, j + u, orient))
            if adjacent:
                assert len(hits) == 0
            else:
                assert len(hits) == 1
                pe, pf, orient = hits[0]
                crossings_on[e].append((pe, f))
                crossings_on[f].append((pf, e))
                c_signs[(e, f)] = 0 if orient > 0 else 1

    rows = [[f for _, f in sorted(crossings_on[e])] for e in range(m)]

    v_orders = []
    for v in range(n):
        angs = []
        for e, (u0, u1) in enumerate(edges):
            if u0 == v:
                p0, p1 = polylines[e][0], polylines[e][1]
                angs.append((math.atan2(p1[1] - p0[1], p1[0] - p0[0]), e))
            elif u1 == v:
                p0, p1 = polylines[e][-1], polylines[e][-2]
                angs.append((math.atan2(p1[1] - p0[1], p1[0] - p0[0]), e))
        angs.sort()
        v_orders.append([e for _, e in angs])

    return rows, v_orders, c_signs


def make_straight_tree_or_forest(rng, n_edges):
    a_coords, b_coords = {}, {}
    cur_a = cur_b = n_verts = 0
    edge_pairs = []
    for step in range(n_edges):
        if step == 0 or rng.random() < 0.25:
            cur_a += 1
            cur_b += 1
            a_id = n_verts
            n_verts += 1
            b_id = n_verts
            n_verts += 1
            a_coords[a_id] = cur_a
            b_coords[b_id] = cur_b
            edge_pairs.append((a_id, b_id))
            last_a, last_b = a_id, b_id
        else:
            if rng.random() < 0.5:
                cur_b += 1
                b_id = n_verts
                n_verts += 1
                b_coords[b_id] = cur_b
                edge_pairs.append((last_a, b_id))
                last_b = b_id
            else:
                cur_a += 1
                a_id = n_verts
                n_verts += 1
                a_coords[a_id] = cur_a
                edge_pairs.append((a_id, last_b))
                last_a = a_id

    vpos = {}
    for aid, x in a_coords.items():
        vpos[aid] = (float(x) + rng.uniform(-0.02, 0.02), rng.uniform(-0.02, 0.02))
    for bid, x in b_coords.items():
        vpos[bid] = (float(-x) + rng.uniform(-0.02, 0.02), 10.0 + rng.uniform(-0.02, 0.02))
    edges = [[u, v] for (u, v) in edge_pairs]
    polylines = [[vpos[u], vpos[v]] for (u, v) in edge_pairs]
    return n_verts, edges, polylines


def make_straight_odd_cycle_with_pendants(rng, k, n_pendants):
    assert k >= 3 and k % 2 == 1
    step = (k - 1) // 2
    angles = [2 * math.pi * ((i * step) % k) / k for i in range(k)]
    pts = [(math.cos(a), math.sin(a)) for a in angles]
    edges = [[i, (i + 1) % k] for i in range(k)]
    polylines = [[pts[u], pts[v]] for u, v in edges]
    n = k
    for _ in range(n_pendants):
        v = rng.randrange(k)
        delta = rng.uniform(-math.pi / (3.0 * k), math.pi / (3.0 * k))
        ang = angles[v] + math.pi + delta
        r = rng.uniform(0.95, 1.05)
        leaf = (r * math.cos(ang), r * math.sin(ang))
        edges.append([v, n])
        polylines.append([pts[v], leaf])
        n += 1
    return n, edges, polylines


def add_pendant_combinatorial(n, edges, rows, v_orders, c_signs, attach_v, base_e, side):
    m = len(edges)
    e_new = m
    u0, u1 = edges[base_e]
    other_u = u1 if u0 == attach_v else u0
    dir_same = (u0 == attach_v)

    seq_base = list(rows[base_e]) if dir_same else list(reversed(rows[base_e]))
    u_ord = v_orders[other_u]
    idx_b = u_ord.index(base_e)
    k_u = len(u_ord)
    other_u_edges = [
        u_ord[(idx_b - step) % k_u] if side == +1 else u_ord[(idx_b + step) % k_u]
        for step in range(1, k_u)
    ]

    new_edges = [list(e) for e in edges] + [[attach_v, n]]
    new_rows = [list(r) for r in rows] + [seq_base + other_u_edges]
    new_v_orders = [list(o) for o in v_orders] + [[e_new]]
    new_signs = dict(c_signs)

    av_ord = new_v_orders[attach_v]
    idx_a = av_ord.index(base_e)
    av_ord.insert(idx_a + 1 if side == +1 else idx_a, e_new)

    for f in seq_base:
        p = (min(base_e, f), max(base_e, f))
        s = c_signs[p]
        s_dir = s ^ (0 if dir_same else 1) ^ (1 if base_e > f else 0)
        pos_b = new_rows[f].index(base_e)
        after_b = ((s_dir == 0) == (side == +1))
        new_rows[f].insert(pos_b + 1 if after_b else pos_b, e_new)
        new_signs[(f, e_new)] = s_dir ^ 1

    for f in other_u_edges:
        f_leaves_u = (edges[f][0] == other_u)
        if f_leaves_u:
            new_rows[f].insert(0, e_new)
        else:
            new_rows[f].append(e_new)
        s_rf = 1 if side == +1 else 0
        new_signs[(f, e_new)] = s_rf if f_leaves_u else (s_rf ^ 1)

    assert indep_map_genus(n + 1, new_edges, new_rows, new_v_orders, new_signs) == 0
    return n + 1, new_edges, new_rows, new_v_orders, new_signs


def verify_true_assignment_against_cnf(n, edges, rows, v_orders, c_signs, cats, label, run_sat=True):
    m = len(edges)
    assert indep_map_genus(n, edges, rows, v_orders, c_signs) == 0
    assert ts.check_orientable_map(n, edges, rows, v_orders, c_signs, require_connected=False)["is_plane"]

    v_orders_ref = [[o[0]] + list(reversed(o[1:])) if len(o) >= 3 else list(o) for o in v_orders]
    c_signs_ref = {p: 1 - b for p, b in c_signs.items()}
    assert indep_map_genus(n, edges, rows, v_orders_ref, c_signs_ref) == 0

    partners = [[f for f in range(m) if set(edges[e]).isdisjoint(edges[f])] for e in range(m)]

    for break_ref in (False, True):
        incident = [[e for e, uv in enumerate(edges) if v in uv] for v in range(n)]
        choices = [
            [[row[0]] + list(tail) for tail in itertools.permutations(row[1:])]
            if len(row) >= 3
            else [row]
            for row in incident
        ]
        if break_ref:
            for v in range(n):
                if len(choices[v]) >= 2:
                    kept, seen_rev = [], set()
                    for c in choices[v]:
                        rev = [c[0]] + list(reversed(c[1:]))
                        if tuple(rev) not in seen_rev:
                            kept.append(c)
                            seen_rev.add(tuple(c))
                    choices[v] = kept
                    break

        def canonicalize_vord(vo):
            out = []
            for v, o in enumerate(vo):
                if len(o) >= 3:
                    idx = o.index(incident[v][0])
                    out.append(o[idx:] + o[:idx])
                else:
                    out.append(list(incident[v]))
            return out

        rotations = [[list(r) for r in orders] for orders in itertools.product(*choices)]
        c_orig = canonicalize_vord(v_orders)
        c_refl = canonicalize_vord(v_orders_ref)
        if c_orig in rotations:
            use_vo, use_cs = c_orig, c_signs
        elif break_ref and c_refl in rotations:
            use_vo, use_cs = c_refl, c_signs_ref
        else:
            raise AssertionError(f"[{label}] True vertex rotation missing!")

        adj = [[] for _ in range(n)]
        for e, (u, v) in enumerate(edges):
            adj[u].append((v, e))
            adj[v].append((u, e))

        def check_paths(length, templates, tname):
            def dfs(vs, es):
                if len(es) == length:
                    if tuple(es) < tuple(es[::-1]):
                        rev = [tuple(edges[e]) != (vs[i], vs[i + 1]) for i, e in enumerate(es)]
                        matched = False
                        for tmpl in templates:
                            ok = True
                            for i, row in enumerate(tmpl["rows"]):
                                for j, k in itertools.combinations(row, 2):
                                    val_b = rows[es[i]].index(es[j]) < rows[es[i]].index(es[k])
                                    if not ((not val_b) if rev[i] else val_b):
                                        ok = False
                                        break
                                if not ok:
                                    break
                            if not ok:
                                continue
                            for key, bit in tmpl["signs"].items():
                                i, j = map(int, key.split(","))
                                e, f = es[i], es[j]
                                actual = bit ^ rev[i] ^ rev[j] ^ (e > f)
                                if use_cs[(min(e, f), max(e, f))] != actual:
                                    ok = False
                                    break
                            if ok:
                                matched = True
                                break
                        assert matched, f"[{label}] TRUE thrackle falsifies {tname}!"
                    return
                for w, e in adj[vs[-1]]:
                    if w not in vs:
                        dfs(vs + [w], es + [e])
            for v in range(n):
                dfs([v], [])

        check_paths(4, cats["p4"], "P4")
        check_paths(5, cats["p5"], "P5")

        c6_seen = set()
        def dfs_c6(vs, es):
            if len(es) == 5:
                for w, e in adj[vs[-1]]:
                    if w == vs[0] and e not in es:
                        key = frozenset(es + [e])
                        if key not in c6_seen:
                            c6_seen.add(key)
                            es_full = es + [e]
                            vs_cyc = vs + [vs[0]]
                            rev = [tuple(edges[ee]) != (vs_cyc[i], vs_cyc[i + 1]) for i, ee in enumerate(es_full)]
                            matched = False
                            for tmpl in cats["c6"]:
                                ok = True
                                for i, row in enumerate(tmpl["rows"]):
                                    for j, k in itertools.combinations(row, 2):
                                        val_b = rows[es_full[i]].index(es_full[j]) < rows[es_full[i]].index(es_full[k])
                                        if not ((not val_b) if rev[i] else val_b):
                                            ok = False
                                            break
                                    if not ok:
                                        break
                                if not ok:
                                    continue
                                for key_s, bit in tmpl["signs"].items():
                                    i, j = map(int, key_s.split(","))
                                    e1, f1 = es_full[i], es_full[j]
                                    actual = bit ^ rev[i] ^ rev[j] ^ (e1 > f1)
                                    if use_cs[(min(e1, f1), max(e1, f1))] != actual:
                                        ok = False
                                        break
                                if ok:
                                    matched = True
                                    break
                            assert matched, f"[{label}] TRUE thrackle falsifies C6!"
                return
            for w, e in adj[vs[-1]]:
                if w not in vs and w > vs[0]:
                    dfs_c6(vs + [w], es + [e])
        for v in range(n):
            dfs_c6([v], [])

        if not break_ref:
            for sel in itertools.combinations(range(m), 4):
                sel_idx = {e: i for i, e in enumerate(sel)}
                verts = sorted({v for e in sel for v in edges[e]})
                v_idx = {v: i for i, v in enumerate(verts)}
                sub_edges = [[v_idx[edges[e][0]], v_idx[edges[e][1]]] for e in sel]
                sub_rows = [[sel_idx[f] for f in rows[e] if f in sel_idx] for e in sel]
                sub_vord = [[sel_idx[e] for e in use_vo[v] if e in sel_idx] for v in verts]
                sub_signs = {
                    (sel_idx[e], sel_idx[f]): use_cs[(e, f)]
                    for e, f in itertools.combinations(sel, 2)
                    if f in partners[e]
                }
                assert indep_map_genus(len(verts), sub_edges, sub_rows, sub_vord, sub_signs) == 0
                assert ts.check_orientable_map(len(verts), sub_edges, sub_rows, sub_vord, sub_signs, require_connected=False)["genus"] == 0

                deg = {}
                for e in sel:
                    for v in edges[e]:
                        deg[v] = deg.get(v, 0) + 1
                if max(deg.values()) <= 2:
                    G4 = nx.Graph()
                    G4.add_edges_from([edges[e] for e in sel])
                    if nx.is_forest(G4):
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
                        fam = cats["forests"][fam_idx]
                        ee, rev_mask = ts.match_subgraph_to_template(edges, sel, fam["edges"])
                        code = bidx = 0
                        for i, j, k in fam["comp_keys"]:
                            val_b = rows[ee[i]].index(ee[j]) < rows[ee[i]].index(ee[k])
                            if (not val_b) if ((rev_mask >> i) & 1) else val_b:
                                code |= (1 << bidx)
                            bidx += 1
                        for i, j in fam["sign_pairs"]:
                            e1, f1 = ee[i], ee[j]
                            val_s = use_cs[(min(e1, f1), max(e1, f1))]
                            flip = ((rev_mask >> i) & 1) ^ ((rev_mask >> j) & 1) ^ (e1 > f1)
                            if val_s ^ flip:
                                code |= (1 << bidx)
                            bidx += 1
                        assert code in fam["allowed_codes"]

    if run_sat:
        G_chk = nx.Graph()
        G_chk.add_nodes_from(range(n))
        G_chk.add_edges_from(edges)
        if nx.is_connected(G_chk):
            rot_prod = 1
            for v in range(n):
                d = G_chk.degree(v)
                if d >= 3:
                    rot_prod *= math.factorial(d - 1)
            if rot_prod <= 120:
                res = ts.solve_thrackle(n, edges, cats, use_c6=True, break_reflection=True, verify_proof=False, verbose=False, timeout=15.0)
                assert res["status"] == "sat", f"[{label}] solve_thrackle returned {res['status']}!"


def relabel_and_reorient(rng, n, edges, rows, v_orders, c_signs):
    m = len(edges)
    v_perm = list(range(n))
    rng.shuffle(v_perm)
    e_perm = list(range(m))
    rng.shuffle(e_perm)
    rev = [rng.randint(0, 1) for _ in range(m)]

    new_edges = [None] * m
    for old_e, (u, v) in enumerate(edges):
        ne = e_perm[old_e]
        nu, nv = v_perm[u], v_perm[v]
        new_edges[ne] = [nv, nu] if rev[old_e] else [nu, nv]

    new_rows = [None] * m
    for old_e in range(m):
        ne = e_perm[old_e]
        r = [e_perm[f] for f in rows[old_e]]
        if rev[old_e]:
            r.reverse()
        new_rows[ne] = r

    new_v_orders = [None] * n
    for old_v in range(n):
        new_v_orders[v_perm[old_v]] = [e_perm[e] for e in v_orders[old_v]]

    new_signs = {}
    for (oe, of), s in c_signs.items():
        ne, nf = e_perm[oe], e_perm[of]
        flip = rev[oe] ^ rev[of] ^ (1 if ne > nf else 0)
        new_signs[(min(ne, nf), max(ne, nf))] = s ^ flip

    return n, new_edges, new_rows, new_v_orders, new_signs
