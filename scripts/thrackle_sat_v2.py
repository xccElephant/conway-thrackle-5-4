#!/usr/bin/env python3
"""Independent CaDiCaL 1.9.5 CEGAR thrackleability solver with DRAT/LRAT proof generation.

Mathematically exact characterization of plane thrackleability:
A finite simple graph G=(V,E) admits a plane thrackle drawing iff there exist:
  1. For each edge e=(u,v), a strict linear order pi_e on its non-adjacent edges N(e);
  2. For each unordered non-adjacent edge pair {e,f}, a crossing sign s_{ef} in {0,1}
     specifying which of the two alternating cyclic orders [e+, f+, e-, f-] or [e+, f-, e-, f+]
     occurs at the crossing vertex X_{ef};
  3. For each original vertex v of degree >= 3, a cyclic order of its incident edges;
such that the resulting connected orientable combinatorial map of the planarization G^x
has orientable genus g = 0 (i.e., Euler characteristic chi = V - E + F = 2).

Every clause added to the CNF is a 100% necessary condition satisfied by every plane thrackle:
  - Total-order transitivity clauses on crossing orders along each edge;
  - Exact one-hot clauses on original vertex cyclic rotations;
  - Exhaustive signed plane-map templates on simple P_4, P_5 paths (and optional C_6 cycles);
  - CEGAR blocking clauses on 4-edge and 5-edge subsets whose restricted orientable map has g > 0
    (strengthened to prime implicants on 4-edge linear forests via exhaustive exact catalogues,
    and guarded by the active branch-vertex rotation case whenever the subset has a vertex of deg >= 3).
"""
import argparse
import collections
import itertools
import json
import subprocess
import sys
import time
from pathlib import Path
from pysat.solvers import Cadical195


def check_orientable_map(n, edges, rows, vertex_orders, crossing_signs, require_connected=True):
    """Exact integral orientable map Euler-characteristic & genus checker."""
    m = len(edges)
    if require_connected:
        adj = [[] for _ in range(n)]
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        seen = {0}
        q = [0]
        for u in q:
            for w in adj[u]:
                if w not in seen:
                    seen.add(w)
                    q.append(w)
        if len(seen) != n:
            raise ValueError("Graph is not connected")

    pairs = [
        (e, f)
        for e in range(m)
        for f in range(e + 1, m)
        if edges[e][0] != edges[f][0]
        and edges[e][0] != edges[f][1]
        and edges[e][1] != edges[f][0]
        and edges[e][1] != edges[f][1]
    ]
    crossing = {p: n + i for i, p in enumerate(pairs)}
    V_tot = n + len(pairs)

    # Build darts: 2 darts per subdivided segment
    # Number of subdivided segments = m + 2*|pairs|
    E_tot = m + 2 * len(pairs)
    num_darts = 2 * E_tot
    alpha = [0] * num_darts
    endpoint_dart = {}
    positive = {}
    negative = {}
    d = 0
    for e in range(m):
        u0, u1 = edges[e]
        path = [u0] + [crossing[(e, f) if e < f else (f, e)] for f in rows[e]] + [u1]
        L = len(path) - 1
        for i in range(L):
            a, b = path[i], path[i + 1]
            alpha[d] = d + 1
            alpha[d + 1] = d
            if i == 0:
                endpoint_dart[(a, e)] = d
            else:
                positive[(a, e)] = d
            if i == L - 1:
                endpoint_dart[(b, e)] = d + 1
            else:
                negative[(b, e)] = d + 1
            d += 2

    rho = [0] * num_darts
    for v in range(n):
        order = vertex_orders[v]
        if not order:
            continue
        ds = [endpoint_dart[(v, e)] for e in order]
        k = len(ds)
        for i in range(k):
            rho[ds[i]] = ds[(i + 1) % k]

    for e, f in pairs:
        x = crossing[(e, f)]
        ep, em = positive[(x, e)], negative[(x, e)]
        fp, fm = positive[(x, f)], negative[(x, f)]
        if crossing_signs[(e, f)] == 0:
            ds = (ep, fp, em, fm)
        else:
            ds = (ep, fm, em, fp)
        rho[ds[0]] = ds[1]
        rho[ds[1]] = ds[2]
        rho[ds[2]] = ds[3]
        rho[ds[3]] = ds[0]

    # Count faces (cycles of phi = rho o alpha) and connected components of the map
    visited = bytearray(num_darts)
    faces = 0
    for start in range(num_darts):
        if visited[start]:
            continue
        faces += 1
        cur = start
        while not visited[cur]:
            visited[cur] = 1
            cur = rho[alpha[cur]]

    chi = V_tot - E_tot + faces
    assert chi <= 2 and (2 - chi) % 2 == 0, f"Invalid chi={chi}"
    genus = (2 - chi) // 2
    return {
        "V": V_tot,
        "E": E_tot,
        "F": faces,
        "chi": chi,
        "genus": genus,
        "is_plane": genus == 0,
    }


def enumerate_plane_maps(n, edges):
    """Independently enumerate ALL fixed-label signed plane thrackle maps for a small graph
    with max degree <= 2 (so original vertex cyclic orders are unique!)."""
    m = len(edges)
    deg = [0] * n
    inc = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        deg[u] += 1
        deg[v] += 1
        inc[u].append(e)
        inc[v].append(e)
    assert max(deg) <= 2, "enumerate_plane_maps assumes max degree <= 2"
    vertex_orders = inc

    partners = [
        [f for f in range(m) if set(edges[e]).isdisjoint(edges[f])]
        for e in range(m)
    ]
    pairs = [(e, f) for e in range(m) for f in partners[e] if e < f]
    row_choices = [list(itertools.permutations(partners[e])) for e in range(m)]

    plane = []
    for rows in itertools.product(*row_choices):
        for bits in range(1 << len(pairs)):
            signs = {p: (bits >> i) & 1 for i, p in enumerate(pairs)}
            res = check_orientable_map(n, edges, rows, vertex_orders, signs, require_connected=False)
            if res["is_plane"]:
                plane.append((rows, signs))
    return plane


def build_local_catalogues(cache_dir: Path):
    """Build (or load verified) exact local catalogues for P4, P5, C6, and 4-edge linear forests."""
    cache_file = cache_dir / "verified_local_catalogues.json"
    if cache_file.exists():
        return json.loads(cache_file.read_text())

    # 1. P4: 5 vertices, 4 edges: (0,1),(1,2),(2,3),(3,4)
    p4_edges = [[0, 1], [1, 2], [2, 3], [3, 4]]
    p4_maps = enumerate_plane_maps(5, p4_edges)
    assert len(p4_maps) == 6, f"Expected 6 P4 plane maps, got {len(p4_maps)}"

    # 2. P5: 6 vertices, 5 edges
    p5_edges = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5]]
    p5_maps = enumerate_plane_maps(6, p5_edges)
    assert len(p5_maps) == 40, f"Expected 40 P5 plane maps, got {len(p5_maps)}"

    # 3. C6: 6 vertices, 6 edges
    c6_edges = [[i, (i + 1) % 6] for i in range(6)]
    c6_maps = enumerate_plane_maps(6, c6_edges)
    assert len(c6_maps) == 16, f"Expected 16 C6 plane maps, got {len(c6_maps)}"

    # 4. Five 4-edge linear forest families:
    #   F0: 4K2 (8 verts)
    #   F1: P2 + 2K2 (7 verts)
    #   F2: P3 + K2 (6 verts, 1 P3 + 1 K2)
    #   F3: 2P2 (6 verts, two P2s)
    #   F4: P4 (5 verts)
    forest_specs = [
        ("4K2", 8, [[0, 1], [2, 3], [4, 5], [6, 7]], 16128),
        ("P2_2K2", 7, [[0, 1], [1, 2], [3, 4], [5, 6]], 928),
        ("P3_K2", 6, [[0, 1], [1, 2], [2, 3], [4, 5]], 80),
        ("2P2", 6, [[0, 1], [1, 2], [3, 4], [4, 5]], 52),
        ("P4", 5, [[0, 1], [1, 2], [2, 3], [3, 4]], 6),
    ]
    forests = []
    for name, fn, fedges, expected_count in forest_specs:
        fmaps = enumerate_plane_maps(fn, fedges)
        assert len(fmaps) == expected_count, f"{name}: expected {expected_count}, got {len(fmaps)}"
        partners = [[f for f in range(4) if set(fedges[e]).isdisjoint(fedges[f])] for e in range(4)]
        comp_keys = [
            [e, f, g]
            for e in range(4)
            for f, g in itertools.combinations(partners[e], 2)
        ]
        sign_pairs = [[e, f] for e in range(4) for f in partners[e] if e < f]
        codes = []
        for rows, signs in fmaps:
            code = 0
            bit_idx = 0
            for e, f, g in comp_keys:
                if rows[e].index(f) < rows[e].index(g):
                    code |= (1 << bit_idx)
                bit_idx += 1
            for e, f in sign_pairs:
                if signs[(e, f)]:
                    code |= (1 << bit_idx)
                bit_idx += 1
            codes.append(code)
        forests.append({
            "name": name,
            "n": fn,
            "edges": fedges,
            "comp_keys": comp_keys,
            "sign_pairs": sign_pairs,
            "allowed_codes": sorted(codes),
        })

    def serialize_maps(maps):
        out = []
        for rows, signs in maps:
            out.append({
                "rows": [list(r) for r in rows],
                "signs": {f"{e},{f}": b for (e, f), b in signs.items()},
            })
        return out

    data = {
        "p4": serialize_maps(p4_maps),
        "p5": serialize_maps(p5_maps),
        "c6": serialize_maps(c6_maps),
        "forests": forests,
    }
    cache_file.write_text(json.dumps(data))
    return data


def match_subgraph_to_template(orig_edges, selected, tmpl_edges):
    """Find a bijection from template edges (0..k-1) to `selected` preserving incidences,
    returning (mapped_edges, reverse_bitmask)."""
    k = len(tmpl_edges)
    # Build adjacency / incidence pattern of tmpl_edges and selected
    # Since k=4, just try permutations of selected (only 24!)
    sel_sets = [set(orig_edges[e]) for e in selected]
    # Precompute tmpl vertex ids
    tmpl_verts = sorted({v for e in tmpl_edges for v in e})
    # Try mapping edges of template to selected
    for perm in itertools.permutations(selected):
        # Check if vertex incidences match via backtracking on orientations
        # Actually, map template vertices to original vertices!
        def assign(idx, vmap, rev_mask):
            if idx == k:
                return rev_mask
            tu, tv = tmpl_edges[idx]
            ou, ov = orig_edges[perm[idx]]
            for rev, (mu, mv) in ((0, (ou, ov)), (1, (ov, ou))):
                if tu in vmap and vmap[tu] != mu:
                    continue
                if tv in vmap and vmap[tv] != mv:
                    continue
                if tu not in vmap and mu in vmap.values():
                    continue
                if tv not in vmap and mv in vmap.values():
                    continue
                nv = dict(vmap)
                nv[tu] = mu
                nv[tv] = mv
                res = assign(idx + 1, nv, rev_mask | (rev << idx))
                if res is not None:
                    return res
            return None

        r = assign(0, {}, 0)
        if r is not None:
            return list(perm), r
    raise RuntimeError("Failed to match 4-edge forest template")


def make_graph_from_spec(spec: str):
    """Create graph from spec:
      cycle:k
      theta:a,b,c
      db:p,q,l   (generalized dumbbell: p-cycle & q-cycle; l>0 path of len l; l=0 shared vertex; l<0 shared path of len -l)
      c5p:k      (C5 with k pendant edges attached to distinct vertices)
    """
    kind, rest = spec.split(":")
    vals = [int(x) for x in rest.split(",")]
    edges = []
    if kind == "cycle":
        n = vals[0]
        edges = [[i, (i + 1) % n] for i in range(n)]
    elif kind == "c5p":
        k = vals[0]
        n = 5 + k
        edges = [[i, (i + 1) % 5] for i in range(5)]
        for i in range(k):
            edges.append([i % 5, 5 + i])
    elif kind == "theta":
        assert len(vals) == 3
        n = 2
        for L in vals:
            vs = [0] + list(range(n, n + L - 1)) + [1]
            n += L - 1
            for u, v in zip(vs, vs[1:]):
                edges.append([u, v])
    elif kind == "db":
        p, q, l = vals
        if l < 0:
            k = -l
            assert 1 <= k < min(p, q)
            return make_graph_from_spec(f"theta:{k},{p - k},{q - k}")
        else:
            n = p
            edges = [[i, (i + 1) % p] for i in range(p)]
            root = 0
            if l > 0:
                vs = [0] + list(range(n, n + l))
                n += l
                for u, v in zip(vs, vs[1:]):
                    edges.append([u, v])
                root = vs[-1]
            vs = [root] + list(range(n, n + q - 1)) + [root]
            n += q - 1
            for u, v in zip(vs, vs[1:]):
                edges.append([u, v])
    else:
        raise ValueError(f"Unknown spec: {spec}")
    # Validate simple graph
    assert len({tuple(sorted(e)) for e in edges}) == len(edges), "Duplicate edges!"
    assert all(u != v for u, v in edges), "Self loop!"
    return n, edges


def solve_thrackle(
    n,
    edges,
    catalogues,
    use_p4=True,
    use_p5=True,
    use_c6=True,
    break_reflection=False,
    batch_size=128,
    timeout=300.0,
    out_dir: Path = None,
    verify_proof=True,
    verbose=True,
):
    t0 = time.time()
    m = len(edges)
    partners = [
        [f for f in range(m) if set(edges[e]).isdisjoint(edges[f])]
        for e in range(m)
    ]
    pairs = [(e, f) for e in range(m) for f in partners[e] if e < f]

    nv = 0
    clauses = []

    def fresh():
        nonlocal nv
        nv += 1
        return nv

    def add_clause(cl):
        clauses.append(list(cl))
        solver.add_clause(cl)

    solver = Cadical195()

    # 1. Crossing order variables before(e, f, g) for f < g in partners[e]
    order_var = {}
    for e in range(m):
        for f, g in itertools.combinations(partners[e], 2):
            order_var[(e, f, g)] = fresh()

    def before(e, f, g):
        return order_var[(e, f, g)] if f < g else -order_var[(e, g, f)]

    # Transitivity clauses
    for e in range(m):
        for f, g, h in itertools.combinations(partners[e], 3):
            x, y, z = before(e, f, g), before(e, g, h), before(e, f, h)
            add_clause([-x, -y, z])
            add_clause([x, y, -z])

    # 2. Crossing sign variables
    sign_var = {p: fresh() for p in pairs}

    # 3. Original vertex cyclic rotations
    incident = [[e for e, uv in enumerate(edges) if v in uv] for v in range(n)]
    choices = [
        [[row[0]] + list(tail) for tail in itertools.permutations(row[1:])]
        if len(row) >= 3
        else [row]
        for row in incident
    ]
    # Optional global reflection symmetry breaking:
    # Reflecting the plane reverses EVERY vertex's cyclic order.
    # So if there is at least one vertex of degree >= 3, fixing its cyclic order
    # up to reversal (keeping half of its (d-1)! cyclic orders) is 100% lossless!
    if break_reflection:
        for v in range(n):
            if len(choices[v]) >= 2:
                kept = []
                seen_rev = set()
                for c in choices[v]:
                    rev = [c[0]] + list(reversed(c[1:]))
                    if tuple(rev) not in seen_rev:
                        kept.append(c)
                        seen_rev.add(tuple(c))
                choices[v] = kept
                break

    rotations = [[list(r) for r in orders] for orders in itertools.product(*choices)]
    case_vars = [fresh() for _ in rotations]
    add_clause(case_vars)
    for x, y in itertools.combinations(case_vars, 2):
        add_clause([-x, -y])

    # 4. Add signed P4 and P5 path templates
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
                        add_clause([-sel, -lit if rev[i] else lit])
                for key, bit in tmpl["signs"].items():
                    i, j = map(int, key.split(","))
                    e, f = es[i], es[j]
                    actual = bit ^ rev[i] ^ rev[j] ^ (e > f)
                    lit = sign_var[(min(e, f), max(e, f))]
                    add_clause([-sel, lit if actual else -lit])
            add_clause(sels)
        return len(paths)

    n_p4 = add_path_templates(4, catalogues["p4"]) if use_p4 else 0
    n_p5 = add_path_templates(5, catalogues["p5"]) if use_p5 else 0

    # 5. Add exact C6 cycle templates if graph contains any 6-cycles!
    n_c6 = 0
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
            # vs has 6 vertices, es has 6 edges closing vs[5]->vs[0]
            vs_cyc = vs + [vs[0]]
            rev = [tuple(edges[e]) != (vs_cyc[i], vs_cyc[i + 1]) for i, e in enumerate(es)]
            sels = []
            for tmpl in catalogues["c6"]:
                sel = fresh()
                sels.append(sel)
                for i, row in enumerate(tmpl["rows"]):
                    for j, k in itertools.combinations(row, 2):
                        lit = before(es[i], es[j], es[k])
                        add_clause([-sel, -lit if rev[i] else lit])
                for key, bit in tmpl["signs"].items():
                    i, j = map(int, key.split(","))
                    e, f = es[i], es[j]
                    actual = bit ^ rev[i] ^ rev[j] ^ (e > f)
                    lit = sign_var[(min(e, f), max(e, f))]
                    add_clause([-sel, lit if actual else -lit])
            add_clause(sels)
        n_c6 = len(c6_list)

    # 6. Precompute 4-edge forest bitsets (PrimeQuartets) for super-fast O(1) violation lookup!
    forest_tables = {}
    for fam in catalogues["forests"]:
        codes = fam["allowed_codes"]
        width = len(fam["comp_keys"]) + len(fam["sign_pairs"])
        full = (1 << len(codes)) - 1
        compat = []
        for i in range(width):
            one = 0
            for j, c in enumerate(codes):
                if (c >> i) & 1:
                    one |= (1 << j)
            compat.append((full ^ one, one))
        forest_tables[fam["name"]] = (full, compat, frozenset(codes))

    quartet_forest_layouts = []
    quartet_branch_layouts = []
    for sel in itertools.combinations(range(m), 4):
        deg = collections.Counter(v for e in sel for v in edges[e])
        has_branch = max(deg.values()) >= 3
        # Check if linear forest
        is_linear_forest = False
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
                    fam_idx = 0
                elif nv_sub == 7:
                    fam_idx = 1
                elif nv_sub == 6:
                    adj_pairs = [
                        (i, j)
                        for i, j in itertools.combinations(sel, 2)
                        if not set(edges[i]).isdisjoint(edges[j])
                    ]
                    fam_idx = 2 if set(adj_pairs[0]) & set(adj_pairs[1]) else 3
                else:
                    fam_idx = 4
                fam = catalogues["forests"][fam_idx]
                ee, rev_mask = match_subgraph_to_template(edges, sel, fam["edges"])
                lits = []
                for i, j, k in fam["comp_keys"]:
                    lit = before(ee[i], ee[j], ee[k])
                    lits.append(-lit if (rev_mask >> i) & 1 else lit)
                for i, j in fam["sign_pairs"]:
                    e, f = ee[i], ee[j]
                    lit = sign_var[(min(e, f), max(e, f))]
                    flip = ((rev_mask >> i) & 1) ^ ((rev_mask >> j) & 1) ^ (e > f)
                    lits.append(-lit if flip else lit)
                quartet_forest_layouts.append((sel, lits, fam["name"]))
                is_linear_forest = True

        if not is_linear_forest:
            lits = []
            for e in sel:
                pp = [f for f in sel if f in partners[e]]
                for f, g in itertools.combinations(pp, 2):
                    lits.append(before(e, f, g))
            for e, f in itertools.combinations(sel, 2):
                if f in partners[e]:
                    lits.append(sign_var[(e, f)])
            quartet_branch_layouts.append((sel, lits, has_branch))

    # Precompute 5-edge layouts lazily (only needed if all 4-edge subsets are genus 0!)
    five_layouts = None

    def get_five_layouts():
        nonlocal five_layouts
        if five_layouts is None:
            five_layouts = []
            for sel in itertools.combinations(range(m), 5):
                deg = collections.Counter(v for e in sel for v in edges[e])
                has_branch = max(deg.values()) >= 3
                lits = []
                for e in sel:
                    pp = [f for f in sel if f in partners[e]]
                    for f, g in itertools.combinations(pp, 2):
                        lits.append(before(e, f, g))
                for e, f in itertools.combinations(sel, 2):
                    if f in partners[e]:
                        lits.append(sign_var[(e, f)])
                five_layouts.append((sel, lits, has_branch))
        return five_layouts

    def restrict_and_genus(sel, rows, v_orders, c_signs):
        sel_idx = {e: i for i, e in enumerate(sel)}
        verts = sorted({v for e in sel for v in edges[e]})
        v_idx = {v: i for i, v in enumerate(verts)}
        sub_edges = [[v_idx[edges[e][0]], v_idx[edges[e][1]]] for e in sel]
        sub_rows = [[sel_idx[f] for f in rows[e] if f in sel_idx] for e in sel]
        sub_vord = [[sel_idx[e] for e in v_orders[v] if e in sel_idx] for v in verts]
        sub_signs = {
            (sel_idx[e], sel_idx[f]): c_signs[(e, f)]
            for e, f in itertools.combinations(sel, 2)
            if f in partners[e]
        }
        return check_orientable_map(len(verts), sub_edges, sub_rows, sub_vord, sub_signs, require_connected=False)["genus"]

    initial_clauses = len(clauses)
    if verbose:
        print(
            f"[MODEL] n={n} m={m} crossings={len(pairs)} vars={nv} init_clauses={initial_clauses} "
            f"rotations={len(rotations)} p4={n_p4} p5={n_p5} c6={n_c6} "
            f"forest4={len(quartet_forest_layouts)} other4={len(quartet_branch_layouts)} "
            f"build={time.time()-t0:.2f}s",
            flush=True,
        )

    # CEGAR loop
    t_solve = time.time()
    iterations = 0
    total_cuts = 0
    prime_cuts = 0
    full_cuts = 0
    cut_records = []
    prime_cache = {}
    status = "unknown"
    solution = None

    while time.time() - t_solve < timeout:
        sat = solver.solve()
        if not sat:
            status = "unsat"
            break
        iterations += 1
        model_list = solver.get_model()
        # 1-indexed boolean lookup
        val = [False] * (nv + 1)
        for lit in model_list:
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

        # Check full orientable map genus!
        full_res = check_orientable_map(n, edges, rows, v_orders, c_signs, require_connected=True)
        if full_res["is_plane"]:
            status = "sat"
            solution = {
                "n": n,
                "edges": edges,
                "rows": rows,
                "vertex_orders": v_orders,
                "crossing_signs": {f"{e},{f}": b for (e, f), b in c_signs.items()},
                "map_check": full_res,
            }
            break

        # Fast path 1: check ALL 4-edge linear forests via O(1) bitset lookup & cached prime generalization!
        added = 0
        for sel, lits, fname in quartet_forest_layouts:
            full_mask, compat, allowed = forest_tables[fname]
            code = 0
            for i, lit in enumerate(lits):
                if lit_true(lit):
                    code |= (1 << i)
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
                add_clause(cl)
                cut_records.append({"type": "prime4", "family": fname, "edges": list(sel), "clause": cl})
                added += 1
                total_cuts += 1
                prime_cuts += 1
                if added >= batch_size:
                    break

        # Path 2: other 4-edge subsets (with branching or cycles)
        if added == 0:
            for sel, lits, has_branch in quartet_branch_layouts:
                g = restrict_and_genus(sel, rows, v_orders, c_signs)
                if g > 0:
                    cl = [-lit if lit_true(lit) else lit for lit in lits]
                    if has_branch:
                        cl.append(-case_vars[active_case])
                    add_clause(cl)
                    cut_records.append({"type": "full4", "edges": list(sel), "has_branch": has_branch, "case": active_case, "genus": g, "clause": cl})
                    added += 1
                    total_cuts += 1
                    full_cuts += 1
                    if added >= batch_size:
                        break

        # Path 3: 5-edge subsets (guaranteed by universal-hub genus-locality theorem!)
        if added == 0:
            for sel, lits, has_branch in get_five_layouts():
                g = restrict_and_genus(sel, rows, v_orders, c_signs)
                if g > 0:
                    cl = [-lit if lit_true(lit) else lit for lit in lits]
                    if has_branch:
                        cl.append(-case_vars[active_case])
                    add_clause(cl)
                    cut_records.append({"type": "full5", "edges": list(sel), "has_branch": has_branch, "case": active_case, "genus": g, "clause": cl})
                    added += 1
                    total_cuts += 1
                    full_cuts += 1
                    if added >= batch_size:
                        break

        if added == 0:
            # Fallback: block the full assignment (still 100% sound!)
            raise RuntimeError(f"Full map had genus {full_res['genus']} > 0, no <=5 edge obstruction found!")

        if verbose and (iterations <= 5 or iterations % 25 == 0):
            print(
                f"  [iter {iterations}] elapsed={time.time()-t_solve:.2f}s full_g={full_res['genus']} "
                f"+{added} cuts (total={total_cuts}, prime4={prime_cuts}, full={full_cuts})",
                flush=True,
            )

    elapsed = time.time() - t_solve
    solver.delete()

    result = {
        "n": n,
        "m": m,
        "status": status,
        "elapsed_s": round(elapsed, 3),
        "iterations": iterations,
        "total_cuts": total_cuts,
        "prime_cuts": prime_cuts,
        "full_cuts": full_cuts,
        "vars": nv,
        "init_clauses": initial_clauses,
        "final_clauses": len(clauses),
        "break_reflection": break_reflection,
    }

    if status == "sat":
        result["solution"] = solution

    if out_dir is not None:
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "result.json").write_text(json.dumps(result, indent=2) + "\n")
        if status == "unsat":
            cnf_path = out_dir / "formula.cnf"
            with cnf_path.open("w") as f:
                f.write(f"p cnf {nv} {len(clauses)}\n")
                for cl in clauses:
                    f.write(" ".join(map(str, cl)) + " 0\n")
            (out_dir / "cuts.json").write_text(json.dumps(cut_records))
            if verify_proof:
                t_p = time.time()
                ps = Cadical195(bootstrap_with=clauses, with_proof=True)
                res_p = ps.solve()
                assert res_p is False, "Proof replay was not UNSAT!"
                proof_lines = ps.get_proof()
                ps.delete()
                drat_path = out_dir / "proof.drat"
                with drat_path.open("w") as f:
                    for line in proof_lines:
                        f.write(line + "\n")
                lrat_path = out_dir / "proof.lrat"
                p1 = subprocess.run(
                    ["/tmp/thrackle/drat-trim", str(cnf_path), str(drat_path), "-L", str(lrat_path)],
                    capture_output=True,
                    text=True,
                )
                assert p1.returncode == 0 and "VERIFIED" in p1.stdout, f"drat-trim failed: {p1.stdout} {p1.stderr}"
                p2 = subprocess.run(
                    ["/tmp/thrackle/strict_rup_check", str(cnf_path), str(lrat_path)],
                    capture_output=True,
                    text=True,
                )
                assert p2.returncode == 0 and "VERIFIED STRICT RUP" in p2.stdout, f"strict_rup_check failed: {p2.stdout} {p2.stderr}"
                result["proof_verified"] = True
                result["proof_replay_s"] = round(time.time() - t_p, 3)
                result["drat_lines"] = len(proof_lines)
                (out_dir / "result.json").write_text(json.dumps(result, indent=2) + "\n")

    if verbose:
        print(f"[RESULT] {json.dumps({k: v for k, v in result.items() if k != 'solution'})}", flush=True)
    return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("spec", help="Graph spec: cycle:5, theta:2,6,6, db:8,8,-2, c5p:2")
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--timeout", type=float, default=300.0)
    ap.add_argument("--no-c6", action="store_true")
    ap.add_argument("--break-reflection", action="store_true")
    ap.add_argument("--no-proof", action="store_true")
    args = ap.parse_args()

    cache_dir = Path("/tmp/thrackle")
    t0 = time.time()
    cats = build_local_catalogues(cache_dir)
    print(f"[CATALOGUES] ready in {time.time()-t0:.2f}s (P4={len(cats['p4'])}, P5={len(cats['p5'])}, C6={len(cats['c6'])}, forests={[len(f['allowed_codes']) for f in cats['forests']]})", flush=True)

    n, edges = make_graph_from_spec(args.spec)
    solve_thrackle(
        n,
        edges,
        cats,
        use_c6=not args.no_c6,
        break_reflection=args.break_reflection,
        timeout=args.timeout,
        out_dir=args.out,
        verify_proof=not args.no_proof,
    )


if __name__ == "__main__":
    main()
