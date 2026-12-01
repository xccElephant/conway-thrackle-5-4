// Completely independent C enumerator for ALL signed plane thrackle maps (both chiralities)
// on any small graph with max degree <= 2. Zero shared code with thrackle_sat.py.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int N, M;
static int edges[10][2];
static int partners[10][10], npart[10];
static int pairs[50][2], npairs;
static int pair_idx[10][10];
static int v_inc[10][2], v_deg[10];

// Pre-allocated map arrays
static int alpha_arr[200], sigma_arr[200], vis[200];
static int end_dart[10][10], pos_dart[60][10], neg_dart[60][10];

static int cur_row[10][10];
static long long total_checked = 0;
static long long plane_found = 0;
static FILE *out_fp = NULL;

static void check_all_signs(void) {
    int V = N + npairs;
    int E = M + 2 * npairs;
    int D = 2 * E;

    int d = 0;
    for (int e = 0; e < M; ++e) {
        int L = npart[e] + 1;
        int prev_node = edges[e][0]; // < N means original vertex, >= N means crossing
        for (int k = 0; k < L; ++k) {
            int next_node = (k == L - 1) ? edges[e][1] : (N + pair_idx[e][cur_row[e][k]]);
            alpha_arr[d] = d + 1;
            alpha_arr[d + 1] = d;
            if (k == 0) end_dart[prev_node][e] = d;
            else pos_dart[prev_node - N][e] = d;
            if (k == L - 1) end_dart[next_node][e] = d + 1;
            else neg_dart[next_node - N][e] = d + 1;
            d += 2;
            prev_node = next_node;
        }
    }

    // Vertex rotations (unique for deg <= 2)
    for (int v = 0; v < N; ++v) {
        if (v_deg[v] == 1) {
            int d0 = end_dart[v][v_inc[v][0]];
            sigma_arr[d0] = d0;
        } else if (v_deg[v] == 2) {
            int d0 = end_dart[v][v_inc[v][0]];
            int d1 = end_dart[v][v_inc[v][1]];
            sigma_arr[d0] = d1;
            sigma_arr[d1] = d0;
        }
    }

    int limit = 1 << npairs;
    for (int bits = 0; bits < limit; ++bits) {
        total_checked++;
        for (int p = 0; p < npairs; ++p) {
            int e = pairs[p][0], f = pairs[p][1];
            int ep = pos_dart[p][e], em = neg_dart[p][e];
            int fp = pos_dart[p][f], fm = neg_dart[p][f];
            if (((bits >> p) & 1) == 0) {
                sigma_arr[ep] = fp; sigma_arr[fp] = em; sigma_arr[em] = fm; sigma_arr[fm] = ep;
            } else {
                sigma_arr[ep] = fm; sigma_arr[fm] = em; sigma_arr[em] = fp; sigma_arr[fp] = ep;
            }
        }
        memset(vis, 0, D * sizeof(int));
        int faces = 0;
        for (int s = 0; s < D; ++s) {
            if (vis[s]) continue;
            faces++;
            int cur = s;
            while (!vis[cur]) {
                vis[cur] = 1;
                cur = sigma_arr[alpha_arr[cur]];
            }
        }
        int chi = V - E + faces;
        if (chi == 2) {
            plane_found++;
            if (out_fp) {
                for (int e = 0; e < M; ++e) {
                    if (e) fputc(';', out_fp);
                    for (int k = 0; k < npart[e]; ++k) {
                        if (k) fputc(',', out_fp);
                        fprintf(out_fp, "%d", cur_row[e][k]);
                    }
                }
                fputc('|', out_fp);
                for (int p = 0; p < npairs; ++p) {
                    fputc(((bits >> p) & 1) ? '1' : '0', out_fp);
                }
                fputc('\n', out_fp);
            }
        }
    }
}

static void swap_int(int *a, int *b) { int t = *a; *a = *b; *b = t; }

static void gen_perms(int e, int idx) {
    if (e == M) {
        check_all_signs();
        return;
    }
    if (idx == npart[e]) {
        gen_perms(e + 1, 0);
        return;
    }
    for (int i = idx; i < npart[e]; ++i) {
        swap_int(&cur_row[e][idx], &cur_row[e][i]);
        gen_perms(e, idx + 1);
        swap_int(&cur_row[e][idx], &cur_row[e][i]);
    }
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s out_file N M u0 v0 ...\n", argv[0]);
        return 1;
    }
    out_fp = fopen(argv[1], "w");
    N = atoi(argv[2]);
    M = atoi(argv[3]);
    for (int e = 0; e < M; ++e) {
        edges[e][0] = atoi(argv[4 + 2 * e]);
        edges[e][1] = atoi(argv[5 + 2 * e]);
        v_inc[edges[e][0]][v_deg[edges[e][0]]++] = e;
        v_inc[edges[e][1]][v_deg[edges[e][1]]++] = e;
    }
    npairs = 0;
    for (int e = 0; e < M; ++e) {
        npart[e] = 0;
        for (int f = 0; f < M; ++f) {
            if (edges[e][0] != edges[f][0] && edges[e][0] != edges[f][1] &&
                edges[e][1] != edges[f][0] && edges[e][1] != edges[f][1]) {
                partners[e][npart[e]] = f;
                cur_row[e][npart[e]] = f;
                npart[e]++;
                if (e < f) {
                    pair_idx[e][f] = pair_idx[f][e] = npairs;
                    pairs[npairs][0] = e;
                    pairs[npairs][1] = f;
                    npairs++;
                }
            }
        }
    }
    gen_perms(0, 0);
    fclose(out_fp);
    printf("checked=%lld plane=%lld\n", total_checked, plane_found);
    return 0;
}
