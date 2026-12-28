# Conway's Thrackle Conjecture for $n \le 14$ and the Sharp $5/4$ Upper Bound

**Author:** Chucheng Xiang (`xcc2020@mail.ustc.edu.cn`, ORCID [`0009-0000-3310-5528`](https://orcid.org/0009-0000-3310-5528))<br>
**Release:** `v1.1.0` (manuscript, bibliography, and metadata update; historical proof-archive release [`v1.0.0`](https://github.com/xccElephant/conway-thrackle-5-4/releases/tag/v1.0.0) preserved unchanged)<br>
**Zenodo DOI:** [`doi:10.5281/zenodo.24792751`](https://doi.org/10.5281/zenodo.24792751) (Concept DOI: [`10.5281/zenodo.24792750`](https://doi.org/10.5281/zenodo.24792750))<br>
**Preprint:** [`aiXiv:2612.01074`](https://aixiv.online/abs/2612.01074) · [`hexagon:2612.00533v1`](https://hexagonmath.org/2612.00533v1) · [`paper/conway_thrackle_5_4.pdf`](paper/conway_thrackle_5_4.pdf) ([LaTeX source](paper/conway_thrackle_5_4.tex))<br>
**Proof Dataset (GitHub Release `v1.0.0`, 2.95 GiB / 3,024.50 MiB compressed):** <https://github.com/xccElephant/conway-thrackle-5-4/releases/tag/v1.0.0> · [Zenodo Record `24792751`](https://zenodo.org/records/24792751)

---

## Main Results

Let $G = (V, E)$ be a finite simple thrackleable graph on $n = |V(G)|$ vertices and $m = |E(G)|$ edges, let $t(n)$ be the maximum number of edges in an $n$-vertex thrackleable graph, and let $C_{78} := \sup_{n \ge 1} t(n)/n$.

1. **Theorem 1 ($n \le 14$):** Every thrackleable graph on $n \le 14$ vertices satisfies $m \le n$.
   - Extends Pammer (2014) / Simon (2026) ($n \le 12$, 126 minimal bicycles) by two full vertices via exhaustive census and formally verified UNSAT proofs for all **40** minimal 13-vertex bicycles (15 thetas + 25 dumbbells) and all **48** minimal 14-vertex bicycles (18 thetas + 30 dumbbells).
2. **Theorem 2 (Five 15–16 Vertex Generalized Dumbbells):** The five generalized dumbbells
   - $\mathrm{DB}(6, 12, -2) = \Theta(2, 4, 10)$ ($n=15, m=16$),
   - $\mathrm{DB}(8, 8, 0)$ ($n=15, m=16$),
   - $\mathrm{DB}(8, 10, -2) = \Theta(2, 6, 8)$ ($n=15, m=16$),
   - $\mathrm{DB}(8, 8, 1)$ ($n=16, m=17$, 8/8 exhaustive Boolean cubes),
   - $\mathrm{DB}(8, 10, -1) = \Theta(1, 7, 9)$ ($n=16, m=17$, 8/8 exhaustive Boolean cubes)
   are not thrackleable. All five proofs use zero symmetry breaking (`break_reflection = False`) and pure 4-edge linear-forest prime implicant cuts (`full_cuts = 0`).
3. **Theorem 3 (Global Upper Bound $5/4$):** Every thrackleable graph on $n \ge 5$ vertices satisfies
   $$m \le \left\lfloor \frac{5(n - 1)}{4} \right\rfloor = 1.25\,(n - 1).$$
   Combined with Theorem 1, $t(n) < \frac{5}{4} n$ for all $n \ge 1$, establishing $C_{78} \le \frac{5}{4} = 1.2500$ (improving the November 2026 record of $4/3$ and reducing the gap to Conway's $m \le n$ conjecture by 25%).
4. **Proposition 4 (Tightness Barrier):** Subdividing every edge of the $r \times r$ Cairo pentagonal tiling once yields a family of bipartite planar graphs of girth $10$ with no connected bicyclic subgraph on $\le 16$ vertices and $m/n \to \frac{5}{4}$. Hence $\frac{5}{4}$ is sharp for any local exclusion argument restricted to $\le 16$-vertex obstructions.

---

## Prior-Art Summary

| Reference | Upper Bound / Small-$n$ Bound | Method |
| --- | --- | --- |
| Lovász–Pach–Szegedy (*DCG* 1997) | $m \le 2n - 3$ | Bipartite planar embedding and $C_4$ exclusion |
| Cairns–Nikolayevsky (*DCG* 2000, 2009) | $m \le \frac{3}{2}(n - 1)$ | Generalized thrackles and $\mathbb{RP}^2$ parity embeddings |
| Fulek–Pach (*CGTA* 2011) | $m \le \frac{167}{117}n \approx 1.4274n$ | Crossing-order augmented graph planarity search |
| Pammer (MSc thesis 2014) | $t(n) \le n$ ($n \le 12$) | Rotation-system enumeration |
| Goddyn–Xu (*DCG* 2017; Xu 2014) | $m \le \frac{7}{5}(n - 1) = 1.4(n-1)$ | Planar discharging |
| Fulek–Pach (*DAM* 2019) / Xu (*Appl. Math. Comput.* 2021) | $m \le 1.3984n$ / $m \le 1.393(n-1)$ | Refined discharging on 8-face half-edges |
| Tóth (2026) / Scoppetto (`arXiv:2610.17508v1`, Oct 2026) | $m \le \frac{18}{13}(n-1) \approx 1.3846(n-1)$ | Exclusion of $\mathrm{DB}(6,8,-2)$ + discharging |
| Simon (`arXiv:2610.31589v2`, Nov 2026) | $m \le \lfloor \frac{4}{3}(n-1) \rfloor$ ($n \ge 4$) | Re-verification of $n \le 12$ + $S^2/\mathbb{RP}^2$ discharging |
| Tomar (`hexagon:2611.00383v3`, Nov 2026) | $m \le \frac{4}{3}(n-1)$ ($n \ge 4$) | Exclusion of $\mathrm{DB}(6,8,-1), \mathrm{DB}(6,10,-3)$ + Lean 4 |
| **This paper (Dec 2026)** | **$t(n) \le n$ ($n \le 14$), $m \le \lfloor \frac{5(n-1)}{4} \rfloor$ ($n \ge 5$)** | **CEGAR SAT + 8-cube splitting + HOL4 `CakeLPR` + neutral-gap $\mathbb{RP}^2$ discharging** |

---

## Repository and Proof Dataset Architecture

To keep the Git tree lightweight (`< 1 MB`), the five compressed CNF + LRAT proof archives (`3,024.50 MiB` / `2.95 GiB` compressed across 5 `.tar.xz` assets, each `< 1.0 GiB`; `15,937.76 MB` uncompressed) are hosted on GitHub Release `v1.0.0` at <https://github.com/xccElephant/conway-thrackle-5-4/releases/tag/v1.0.0>, with the preprint, LaTeX source, SHA-256 manifests, triple-checker logs, and verification scripts permanently archived on Zenodo at [`doi:10.5281/zenodo.24792751`](https://doi.org/10.5281/zenodo.24792751):

| Archive (Release `v1.0.0` / Zenodo mirror) | Scope | Proof Units | Compressed Size | Archive SHA-256 |
| --- | --- | ---: | ---: | --- |
| `proofs_44.tar.xz` | v1 census: 40 $n=13$ + 3 $14$v + $\mathrm{DB}(6,12,-2)$ | 44 | 325.73 MiB | `f4e82702c87134016cb094c9017d53248cd8f5017044c998a67bf52a06189202` |
| `proofs_v2_n14_48.tar.xz` | Complete $n=14$ minimal bicycle census | 48 | 1,001.05 MiB | `7c8eb460cb55812292ee7fb3303256d3bbe31b4e1f5426bb214dd1bf4099e2dc` |
| `proofs_v2_15v_2.tar.xz` | $\mathrm{DB}(8,8,0)$ and $\mathrm{DB}(8,10,-2)$ | 2 | 138.94 MiB | `0c5fdfd02bf010a25ff07fa9f38162ae05189ecab27620caa6e338b3b345e398` |
| `proofs_v2_db881_8cubes.tar.xz` | $\mathrm{DB}(8,8,1)$ (8 exhaustive cubes) | 8 | 669.30 MiB | `2ca7271f18f053687e17e026cf833b41981b6cbc47c8a8374eeeb1e9e0057ea6` |
| `proofs_v2_db810m1_8cubes.tar.xz` | $\mathrm{DB}(8,10,-1)$ (8 exhaustive cubes) | 8 | 889.48 MiB | `ea7666b67842277d50d4e226d9a6c8d072df1ea49f3f1ccfeb8d4715ab3a0994` |

**Exact proof-unit accounting (no double counting):** The 5 archives contain $44 + 66 = 110$ archived proof units. Three 14-vertex proofs ($\mathrm{DB}(6,10,-1)=\Theta(1,5,9)$, $\mathrm{DB}(8,8,-1)=\Theta(1,7,7)$, and $\mathrm{DB}(6,12,-3)=\Theta(3,3,9)$) appear byte-identically in both `proofs_44.tar.xz` and `proofs_v2_n14_48.tar.xz`. Removing those 3 duplicates leaves **107 distinct proof units** across **93 distinct graphs** ($40$ for $n=13$, $1$ for $\mathrm{DB}(6,12,-2)$, $48$ for $n=14$, $2$ for the v2 15-vertex dumbbells, and $16$ cubes for the two 16-vertex dumbbells), totaling `12,337,651` distinct-unit CNF clauses and `86,489,819` DRAT proof steps. Every single archived unit (110/110) has been independently verified by `strict_rup_check`, `lrat-check` (`marijnheule/drat-trim` commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`), and HOL4/CakeML formally verified `cake_lpr` (`tanyongkiam/cake_lpr` commit `033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2`).

---

## One-Command Verification

### 1. Mathematical & Independent Audit Verification (no large downloads needed)

```bash
pip install -r requirements.txt
python3 scripts/verify_bound_5_4.py
python3 independent_audit/audit_v2_math.py --quick
```

To run the full 100-thrackle randomized stress test (in addition to all exhaustive DFS walk audits, cyclic-packing checks, Karp cycle-mean checks, $H$-block-cut checks, and $6 \times 6$ Cairo torus verification):

```bash
python3 independent_audit/audit_v2_math.py
```

### 2. Full Cryptographic + `lrat-check` + HOL4/CakeML `CakeLPR` Proof Verification

First build HOL4/CakeML formally verified `cake_lpr` from its pinned upstream commit:

```bash
git clone https://github.com/tanyongkiam/cake_lpr.git /tmp/cake_lpr
cd /tmp/cake_lpr && git checkout 033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2
sha256sum -c cake_lpr.sha256
make cake_lpr
```

Then download and verify all 5 proof archives directly from GitHub Release `v1.0.0`, from a Zenodo record ID, or from a local directory containing the `.tar.xz` files:

```bash
# Directly from GitHub Release v1.0.0:
python3 scripts/verify_from_zenodo.py \
  --base-url https://github.com/xccElephant/conway-thrackle-5-4/releases/download/v1.0.0 \
  --cake-lpr /tmp/cake_lpr/cake_lpr

# Or directly from Zenodo Record 24792751 (doi:10.5281/zenodo.24792751):
python3 scripts/verify_from_zenodo.py --zenodo-record 24792751 --cake-lpr /tmp/cake_lpr/cake_lpr

# Or from a local directory of .tar.xz archives:
python3 scripts/verify_from_zenodo.py --local-dir /path/to/archives --cake-lpr /tmp/cake_lpr/cake_lpr
```

To additionally re-audit all `9,482,551` v2 CNF clauses from first principles using the independent C combinatorial-map enumerator (`independent_audit/indep_enum.c`):

```bash
python3 independent_audit/audit_v2_proofs.py \
  --archives-dir /path/to/archives \
  --cake-lpr /tmp/cake_lpr/cake_lpr
```

---

## Repository Layout

- `paper/`: LaTeX source (`conway_thrackle_5_4.tex`) and compiled PDF (`conway_thrackle_5_4.pdf`).
- `scripts/`:
  - `thrackle_sat_v2.py`: CaDiCaL 1.9.5 CEGAR plane-thrackleability solver (`break_reflection=False`).
  - `cubed_thrackle_sat.py`: Exhaustive $2^k$ Boolean cube-splitting CEGAR solver for 16-vertex targets.
  - `verify_bound_5_4.py`: Exact rational discharging, exhaustive walk/union DFS, $H$-block-cut reduction, and Cairo tiling barrier verification.
  - `verify_from_zenodo.py`: End-to-end downloader, SHA-256 verifier, 8-cube completeness checker, and `lrat-check`/`cake_lpr` runner.
- `manifests/`: Complete JSON manifests (`proof_manifest_v1.json`, `proof_manifest_v2.json`) recording SHA-256 digests and checker summaries for all 110 archived (107 distinct) proof units (full triple-checker logs are archived in Zenodo Record `24792751`).
- `checkers/`: Bundled C/C++ source for `drat-trim`, `lrat-check`, and `strict_rup_check` with upstream provenance (`drat-trim-PROVENANCE.json`).
- `independent_audit/`: Zero-shared-code adversarial audit suite (`indep_enum.c`, `thrackle_audit_helpers.py`, `audit_v2_math.py`, `audit_v2_proofs.py`).

---

## Verification Independence

Every computer-assisted theorem in this repository rests exclusively on explicit CNF+LRAT refutations certified by the HOL4/CakeML formally verified `CakeLPR` checker (and independently checked by `lrat-check` and `strict_rup_check`), deterministic exact rational and combinatorial verification scripts, and self-contained human-readable proofs presented in `paper/conway_thrackle_5_4.pdf`.

## License

Code, scripts, and manifests are released under the MIT License; the manuscript and Zenodo proof archives are released under CC-BY-4.0 (see [`LICENSE`](LICENSE)).
