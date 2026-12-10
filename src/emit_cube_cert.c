#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
#include <omp.h>
#include "exact_z5_check.h"

/* Growable byte buffer for thread-local DFS certificate recording */
typedef struct {
    uint8_t *data;
    size_t len, cap;
} ByteBuf;

static void buf_init(ByteBuf *b) { b->cap = 65536; b->len = 0; b->data = (uint8_t*)malloc(b->cap); }
static inline void buf_push(ByteBuf *b, uint8_t v) {
    if (b->len == b->cap) { b->cap *= 2; b->data = (uint8_t*)realloc(b->data, b->cap); }
    b->data[b->len++] = v;
}

static double A_PHI_F[3][3];
static double PHI_F;
static double M_F;

static void init_floats(void) {
    PHI_F = 0.5 * (1.0 + sqrt(5.0));
    M_F = 6.0 / (PHI_F * PHI_F * PHI_F);
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++)
            A_PHI_F[r][c] = 0.5 * (A_PHI_A[r][c] + A_PHI_B[r][c] * sqrt(5.0));
}

static inline double det3_f(const double a[3], const double b[3], const double c[3]) {
    return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]);
}

static inline void unpack_B_f(int pat, const double x[8], double B[3][3]) {
    if (pat == 0) {
        B[0][0]=1.0;  B[0][1]=x[4]; B[0][2]=x[6];
        B[1][0]=x[2]; B[1][1]=x[0]; B[1][2]=x[7];
        B[2][0]=x[3]; B[2][1]=x[5]; B[2][2]=x[1];
    } else if (pat == 1) {
        B[0][0]=1.0;  B[0][1]=x[0]; B[0][2]=x[6];
        B[1][0]=x[2]; B[1][1]=x[4]; B[1][2]=x[1];
        B[2][0]=x[3]; B[2][1]=x[5]; B[2][2]=x[7];
    } else if (pat == 2) {
        B[0][0]=1.0;  B[0][1]=x[4]; B[0][2]=x[1];
        B[1][0]=x[2]; B[1][1]=x[0]; B[1][2]=x[6];
        B[2][0]=x[3]; B[2][1]=x[5]; B[2][2]=x[7];
    } else if (pat == 3) {
        B[0][0]=1.0;  B[0][1]=x[4]; B[0][2]=x[6];
        B[1][0]=x[2]; B[1][1]=x[0]; B[1][2]=x[1];
        B[2][0]=x[3]; B[2][1]=x[5]; B[2][2]=x[7];
    } else {
        B[0][0]=1.0;  B[0][1]=x[0]; B[0][2]=x[1];
        B[1][0]=x[2]; B[1][1]=x[4]; B[1][2]=x[6];
        B[2][0]=x[3]; B[2][1]=x[5]; B[2][2]=x[7];
    }
}

static int find_loc_candidate(int mode, int pat, const double Bm[3][3], const DyadicBox *box) {
    (void)Bm;
    if (mode != 1) return -1;
    int nc = (pat==0)?N_PHI_P0:((pat==1)?N_PHI_P1:((pat==2)?N_PHI_P2:((pat==3)?N_PHI_P3:N_PHI_P4)));
    for (int k = 0; k < nc; k++) {
        if (exact_check_loc(mode, pat, box, k)) return k;
    }
    return -1;
}

typedef struct { uint64_t dom, det, prim, dual, loc, split, fail; } EStats;

static void emit_dfs(int mode, int pat, const DyadicBox *box, int depth, int max_d,
                     int hz, int hsig, ByteBuf *out, EStats *st) {
    /* 1. Exact DOM */
    if (exact_check_dom(pat, box)) {
        buf_push(out, TAG_DOM);
        st->dom++;
        return;
    }

    double lo[8], hi[8], mid[8];
    for (int i = 0; i < 8; i++) {
        double inv = 1.0 / (double)((int64_t)1 << box->sh[i]);
        lo[i] = box->lo[i] * inv;
        hi[i] = box->hi[i] * inv;
        mid[i] = 0.5 * (lo[i] + hi[i]);
    }
    double Bm[3][3];
    unpack_B_f(pat, mid, Bm);

    /* 2. Exact LOC (at depth >= 20) */
    if (depth >= 20) {
        int lk = find_loc_candidate(mode, pat, Bm, box);
        if (lk >= 0) {
            buf_push(out, TAG_LOC);
            buf_push(out, (uint8_t)lk);
            st->loc++;
            return;
        }
    }

    /* 3. Fast float candidate filter for PRIM -> confirm with EXACT __int128 check! */
    double thresh_m[3] = {1.0, mid[0], mid[1]};
    for (int vi = 0; vi < nV_i; vi++) {
        double tm2 = 2.0 * thresh_m[V_mt_i[vi]];
        const int *v2 = V2_i[vi];
        if (fabs(Bm[0][0]*v2[0] + Bm[0][1]*v2[1] + Bm[0][2]*v2[2]) >= tm2) continue;
        if (fabs(Bm[1][0]*v2[0] + Bm[1][1]*v2[1] + Bm[1][2]*v2[2]) >= tm2) continue;
        if (fabs(Bm[2][0]*v2[0] + Bm[2][1]*v2[1] + Bm[2][2]*v2[2]) >= tm2) continue;
        if (exact_check_prim(pat, box, vi)) {
            buf_push(out, TAG_PRIM);
            buf_push(out, (uint8_t)vi);
            st->prim++;
            return;
        }
    }

    /* 4. Hint DUAL -> confirm with EXACT __int128 Z[sqrt(5)] check! */
    if (hz >= 0 && exact_check_dual(pat, box, hz, hsig)) {
        buf_push(out, (hsig > 0) ? TAG_DUAL_POS : TAG_DUAL_NEG);
        buf_push(out, (uint8_t)hz);
        st->dual++;
        return;
    }

    /* 5. Midpoint float filter for DET / DUAL -> confirm with EXACT __int128 check! */
    double c0[3] = {Bm[1][1]*Bm[2][2]-Bm[1][2]*Bm[2][1], Bm[1][2]*Bm[2][0]-Bm[1][0]*Bm[2][2], Bm[1][0]*Bm[2][1]-Bm[1][1]*Bm[2][0]};
    double dm = Bm[0][0]*c0[0] + Bm[0][1]*c0[1] + Bm[0][2]*c0[2];
    double det_lo_req = mode * lo[0] * lo[1];
    double det_hi_req = mode * M_F;

    if (fabs(dm) < det_lo_req && exact_check_det(mode, pat, box, TAG_DET_LO)) {
        buf_push(out, TAG_DET_LO);
        st->det++;
        return;
    }
    if (dm > det_hi_req && exact_check_det(mode, pat, box, TAG_DET_HI_POS)) {
        buf_push(out, TAG_DET_HI_POS);
        st->det++;
        return;
    }
    if (dm < -det_hi_req && exact_check_det(mode, pat, box, TAG_DET_HI_NEG)) {
        buf_push(out, TAG_DET_HI_NEG);
        st->det++;
        return;
    }

    if (fabs(dm) > 1e-10) {
        int sig = (dm >= 0.0) ? 1 : -1;
        double c1[3] = {Bm[2][1]*Bm[0][2]-Bm[2][2]*Bm[0][1], Bm[2][2]*Bm[0][0]-Bm[2][0]*Bm[0][2], Bm[2][0]*Bm[0][1]-Bm[2][1]*Bm[0][0]};
        double c2[3] = {Bm[0][1]*Bm[1][2]-Bm[0][2]*Bm[1][1], Bm[0][2]*Bm[1][0]-Bm[0][0]*Bm[1][2], Bm[0][0]*Bm[1][1]-Bm[0][1]*Bm[1][0]};
        int best_z = -1; double best_gap = 0.0;
        for (int i = 0; i < nZ_i; i++) {
            const int *z = Z_i[i];
            double lhs = fabs(z[0]*c0[0]+z[1]*c0[1]+z[2]*c0[2])
                       + fabs(z[0]*c1[0]+z[1]*c1[1]+z[2]*c1[2])
                       + fabs(z[0]*c2[0]+z[1]*c2[1]+z[2]*c2[2]);
            double gap = PHI_F * fabs(dm) - lhs;
            if (gap > best_gap) { best_gap = gap; best_z = i; }
        }
        if (best_z >= 0) {
            hz = best_z; hsig = sig;
            if (exact_check_dual(pat, box, best_z, sig)) {
                buf_push(out, (sig > 0) ? TAG_DUAL_POS : TAG_DUAL_NEG);
                buf_push(out, (uint8_t)best_z);
                st->dual++;
                return;
            }
        }
    }

    if (depth >= max_d) {
        st->fail++;
        return;
    }

    /* Split widest coordinate (exact dyadic) */
    int bd = 0; double bw = hi[0] - lo[0];
    for (int i = 1; i < 8; i++) {
        double w = hi[i] - lo[i];
        if (w > bw) { bw = w; bd = i; }
    }
    DyadicBox Lbox, Rbox;
    split_dyadic_box(box, bd, &Lbox, &Rbox);
    buf_push(out, (uint8_t)(TAG_SPLIT_BASE + bd));
    st->split++;
    emit_dfs(mode, pat, &Lbox, depth + 1, max_d, hz, hsig, out, st);
    emit_dfs(mode, pat, &Rbox, depth + 1, max_d, hz, hsig, out, st);
}

/* Pre-split tree to depth 6 (64 leaves) in exact DFS order, storing internal split dims */
typedef struct {
    int dim;
    int left, right; /* child node index, or -1 if leaf */
    int leaf_id;
    DyadicBox box;
} TopNode;

static TopNode top_nodes[128];
static int n_top = 0, n_leaves_top = 0;

static int build_top(const DyadicBox *box, int depth) {
    int id = n_top++;
    top_nodes[id].box = *box;
    if (depth == 6) {
        top_nodes[id].dim = -1;
        top_nodes[id].left = top_nodes[id].right = -1;
        top_nodes[id].leaf_id = n_leaves_top++;
        return id;
    }
    int bd = 0; double bw = -1.0;
    for (int i = 0; i < 8; i++) {
        double w = (double)(box->hi[i] - box->lo[i]) / (double)((int64_t)1 << box->sh[i]);
        if (w > bw) { bw = w; bd = i; }
    }
    DyadicBox Lbox, Rbox;
    split_dyadic_box(box, bd, &Lbox, &Rbox);
    top_nodes[id].dim = bd;
    top_nodes[id].leaf_id = -1;
    top_nodes[id].left = build_top(&Lbox, depth + 1);
    top_nodes[id].right = build_top(&Rbox, depth + 1);
    return id;
}

static void write_top_dfs(FILE *fp, int id, const ByteBuf *leaf_bufs) {
    if (top_nodes[id].dim < 0) {
        int lid = top_nodes[id].leaf_id;
        fwrite(leaf_bufs[lid].data, 1, leaf_bufs[lid].len, fp);
        return;
    }
    uint8_t tag = (uint8_t)(TAG_SPLIT_BASE + top_nodes[id].dim);
    fwrite(&tag, 1, 1, fp);
    write_top_dfs(fp, top_nodes[id].left, leaf_bufs);
    write_top_dfs(fp, top_nodes[id].right, leaf_bufs);
}

int main(void) {
    init_floats();
    double t_all = omp_get_wtime();
    uint64_t grand_fail = 0, grand_leaves = 0, grand_bytes = 0;
    for (int mode = 1; mode <= 2; mode++) {
        init_exact_lattices(mode);
        for (int pat = 0; pat < 5; pat++) {
            DyadicBox root;
            init_root_box(pat, &root);
            n_top = 0; n_leaves_top = 0;
            int root_id = build_top(&root, 0);

            DyadicBox leaf_boxes[64];
            for (int i = 0; i < n_top; i++)
                if (top_nodes[i].leaf_id >= 0) leaf_boxes[top_nodes[i].leaf_id] = top_nodes[i].box;

            ByteBuf bufs[64];
            for (int i = 0; i < 64; i++) buf_init(&bufs[i]);

            double t0 = omp_get_wtime();
            EStats tot = {0,0,0,0,0,0,0};
            #pragma omp parallel for schedule(dynamic, 1) num_threads(4)
            for (int i = 0; i < 64; i++) {
                EStats st = {0,0,0,0,0,0,0};
                emit_dfs(mode, pat, &leaf_boxes[i], 6, 80, -1, 1, &bufs[i], &st);
                #pragma omp critical
                {
                    tot.dom+=st.dom; tot.det+=st.det; tot.prim+=st.prim;
                    tot.dual+=st.dual; tot.loc+=st.loc; tot.split+=st.split; tot.fail+=st.fail;
                }
            }
            char path[256];
            snprintf(path, sizeof(path), "certs/m%d_p%d.cert", mode, pat);
            FILE *fp = fopen(path, "wb");
            write_top_dfs(fp, root_id, bufs);
            size_t fbytes = (size_t)ftell(fp);
            fclose(fp);
            for (int i = 0; i < 64; i++) free(bufs[i].data);

            uint64_t leaves = tot.dom + tot.det + tot.prim + tot.dual + tot.loc;
            grand_fail += tot.fail; grand_leaves += leaves; grand_bytes += fbytes;
            printf("EMIT m=%d p=%d: %5.2fs | dom=%7llu det=%5llu prim=%7llu dual=%7llu LOC=%5llu | bytes=%8zu FAIL=%llu\n",
                   mode, pat, omp_get_wtime()-t0,
                   (unsigned long long)tot.dom, (unsigned long long)tot.det,
                   (unsigned long long)tot.prim, (unsigned long long)tot.dual,
                   (unsigned long long)tot.loc, fbytes, (unsigned long long)tot.fail);
            fflush(stdout);
        }
    }
    printf("ALL 10 EXACT CERTIFICATES EMITTED in %.2fs | TOTAL LEAVES=%llu | TOTAL BYTES=%llu | TOTAL FAIL=%llu\n",
           omp_get_wtime()-t_all, (unsigned long long)grand_leaves,
           (unsigned long long)grand_bytes, (unsigned long long)grand_fail);
    return grand_fail ? 1 : 0;
}
