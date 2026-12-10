#ifndef EXACT_Z5_CHECK_H
#define EXACT_Z5_CHECK_H

#include <stdint.h>
#include <stdlib.h>
#include "exact_phi_data.h"

/* 100% ZERO-FLOAT EXACT Z[sqrt(5)] & DYADIC RATIONAL CHECKER (__int128) */

typedef __int128 i128;

static inline i128 i128_abs(i128 x) { return x < 0 ? -x : x; }

/* Exact sign of a + b*sqrt(5) for a, b in Z (strictly > 0? strictly < 0?) */
static inline int z5_gt0(i128 a, i128 b) {
    if (a >= 0 && b >= 0) return (a > 0 || b > 0);
    if (a <= 0 && b <= 0) return 0;
    if (a > 0) return (a * a > (i128)5 * b * b); /* b < 0 */
    return ((i128)5 * b * b > a * a);            /* a < 0, b > 0 */
}

static inline int z5_lt0(i128 a, i128 b) { return z5_gt0(-a, -b); }

/* Lattice tables (pure integers!) */
static int Z_i[250][3];
static int nZ_i = 0;
static int V2_i[250][3]; /* stored as 2*v so mode=1 and mode=2 are both exact integers! */
static int V_mt_i[250];  /* 0 -> >= 1, 1 -> >= lam2, 2 -> >= lam3 */
static int nV_i = 0;

static inline void init_exact_lattices(int mode) {
    nZ_i = 0; nV_i = 0;
    if (mode == 1) {
        for (int L = 1; L <= 4; L++)
        for (int a = -2; a <= 2; a++) for (int b = -2; b <= 2; b++) for (int c = -2; c <= 2; c++) {
            if (abs(a)+abs(b)+abs(c) != L) continue;
            int first = a ? a : (b ? b : c); if (first < 0) continue;
            Z_i[nZ_i][0]=a; Z_i[nZ_i][1]=b; Z_i[nZ_i][2]=c; nZ_i++;
            if (L == 1) continue;
            V2_i[nV_i][0]=2*a; V2_i[nV_i][1]=2*b; V2_i[nV_i][2]=2*c;
            V_mt_i[nV_i] = (c!=0)?2:((b!=0)?1:0); nV_i++;
        }
    } else {
        for (int L = 1; L <= 5; L++)
        for (int a = -3; a <= 3; a++) for (int b = -3; b <= 3; b++) for (int c = -3; c <= 3; c++) {
            if (abs(a)+abs(b)+abs(c) != L) continue;
            int first = a ? a : (b ? b : c); if (first < 0) continue;
            if (((a+b+c)&1)==0 && L<=4) { Z_i[nZ_i][0]=a; Z_i[nZ_i][1]=b; Z_i[nZ_i][2]=c; nZ_i++; }
            if (((a&1)==(b&1))&&((b&1)==(c&1))&&L<=5) {
                if ((a==2&&b==0&&c==0)||(a==0&&b==2&&c==0)||(a==0&&b==0&&c==2)) continue;
                V2_i[nV_i][0]=a; V2_i[nV_i][1]=b; V2_i[nV_i][2]=c;
                V_mt_i[nV_i] = (c!=0)?2:((b!=0)?1:0); nV_i++;
            }
        }
    }
}

typedef struct {
    int64_t lo[8], hi[8];
    int sh[8];
} DyadicBox;

static inline void init_root_box(int pat, DyadicBox *box) {
    /* Root denominator 2^7 = 128: 1 = 128/128, L2max_Q = 153/128, M_Q = 182/128 = 91/64 */
    for (int i = 0; i < 8; i++) box->sh[i] = 7;
    box->lo[0] = 128; box->hi[0] = 153;
    box->lo[1] = 128; box->hi[1] = 182;
    box->lo[2] = (pat >= 1) ? 0 : -128; box->hi[2] = 128;
    box->lo[3] = (pat >= 1) ? 0 : -128; box->hi[3] = 128;
    box->lo[4] = (pat == 0) ? 0 : -153; box->hi[4] = 153;
    box->lo[5] = -153;                  box->hi[5] = 153;
    box->lo[6] = (pat == 0) ? 0 : -182; box->hi[6] = 182;
    box->lo[7] = -182;                  box->hi[7] = 182;
}

static inline void split_dyadic_box(const DyadicBox *b, int d, DyadicBox *left, DyadicBox *right) {
    *left = *b; *right = *b;
    int64_t s = b->lo[d] + b->hi[d];
    if ((s & 1) == 0) {
        int64_t m = s >> 1;
        left->hi[d] = m;
        right->lo[d] = m;
    } else {
        int64_t l2 = b->lo[d] << 1, h2 = b->hi[d] << 1;
        int64_t m = (l2 + h2) >> 1;
        left->lo[d] = l2;  left->hi[d] = m;  left->sh[d] = b->sh[d] + 1;
        right->lo[d] = m;  right->hi[d] = h2; right->sh[d] = b->sh[d] + 1;
    }
}

static inline int box_common_scale(const DyadicBox *b, int64_t L[8], int64_t H[8]) {
    int S = b->sh[0];
    for (int i = 1; i < 8; i++) if (b->sh[i] > S) S = b->sh[i];
    if (S > 18) return -1; /* overflow safety guard */
    for (int i = 0; i < 8; i++) {
        int ds = S - b->sh[i];
        L[i] = b->lo[i] << ds;
        H[i] = b->hi[i] << ds;
    }
    return S;
}

static inline void unpack_B_i64(int pat, const int64_t x[8], int64_t ONE, int64_t B[3][3]) {
    if (pat == 0) {
        B[0][0]=ONE;  B[0][1]=x[4]; B[0][2]=x[6];
        B[1][0]=x[2]; B[1][1]=x[0]; B[1][2]=x[7];
        B[2][0]=x[3]; B[2][1]=x[5]; B[2][2]=x[1];
    } else if (pat == 1) {
        B[0][0]=ONE;  B[0][1]=x[0]; B[0][2]=x[6];
        B[1][0]=x[2]; B[1][1]=x[4]; B[1][2]=x[1];
        B[2][0]=x[3]; B[2][1]=x[5]; B[2][2]=x[7];
    } else if (pat == 2) {
        B[0][0]=ONE;  B[0][1]=x[4]; B[0][2]=x[1];
        B[1][0]=x[2]; B[1][1]=x[0]; B[1][2]=x[6];
        B[2][0]=x[3]; B[2][1]=x[5]; B[2][2]=x[7];
    } else if (pat == 3) {
        B[0][0]=ONE;  B[0][1]=x[4]; B[0][2]=x[6];
        B[1][0]=x[2]; B[1][1]=x[0]; B[1][2]=x[1];
        B[2][0]=x[3]; B[2][1]=x[5]; B[2][2]=x[7];
    } else {
        B[0][0]=ONE;  B[0][1]=x[0]; B[0][2]=x[1];
        B[1][0]=x[2]; B[1][1]=x[4]; B[1][2]=x[6];
        B[2][0]=x[3]; B[2][1]=x[5]; B[2][2]=x[7];
    }
}

static inline i128 det3_i128(const int64_t a[3], const int64_t b[3], const int64_t c[3]) {
    i128 m0 = (i128)b[1]*c[2] - (i128)b[2]*c[1];
    i128 m1 = (i128)b[0]*c[2] - (i128)b[2]*c[0];
    i128 m2 = (i128)b[0]*c[1] - (i128)b[1]*c[0];
    return (i128)a[0]*m0 - (i128)a[1]*m1 + (i128)a[2]*m2;
}

static inline i128 det3_zi(const int z[3], const int64_t b[3], const int64_t c[3]) {
    i128 m0 = (i128)b[1]*c[2] - (i128)b[2]*c[1];
    i128 m1 = (i128)b[0]*c[2] - (i128)b[2]*c[0];
    i128 m2 = (i128)b[0]*c[1] - (i128)b[1]*c[0];
    return (i128)z[0]*m0 - (i128)z[1]*m1 + (i128)z[2]*m2;
}

/* Leaf tags */
enum {
    TAG_SPLIT_BASE = 0, /* 0..7 = split dim 0..7 */
    TAG_DOM        = 16,
    TAG_DET_LO     = 17,
    TAG_DET_HI_POS = 18,
    TAG_DET_HI_NEG = 19,
    TAG_PRIM       = 20, /* followed by 1-byte vi */
    TAG_DUAL_POS   = 21, /* followed by 1-byte zi (sig=+1) */
    TAG_DUAL_NEG   = 22, /* followed by 1-byte zi (sig=-1) */
    TAG_LOC        = 23  /* followed by 1-byte copy index k */
};

/* Exact check: DOM */
static inline int exact_check_dom(int pat, const DyadicBox *b) {
    int64_t L[8] = {0}, H[8] = {0};
    int S = box_common_scale(b, L, H);
    if (S < 0) return 0;
    if (L[0] > H[1]) return 1;
    /* L[0]*L[1] / 2^{2S} > 6/phi^3 = 6*sqrt(5) - 12  <=>  L[0]*L[1] + 12*2^{2S} > 6*sqrt(5)*2^{2S} */
    i128 s2 = (i128)1 << (2 * S);
    i128 lhs = (i128)L[0] * L[1] + (i128)12 * s2;
    if (lhs * lhs > (i128)180 * s2 * s2) return 1;
    if (pat == 4 && H[2] < L[3]) return 1;
    for (int i = 4; i <= 5; i++) {
        int64_t alo = (L[i] >= 0) ? L[i] : ((H[i] <= 0) ? -H[i] : 0);
        if (alo > H[0]) return 1;
    }
    for (int i = 6; i <= 7; i++) {
        int64_t alo = (L[i] >= 0) ? L[i] : ((H[i] <= 0) ? -H[i] : 0);
        if (alo > H[1]) return 1;
    }
    return 0;
}

/* Exact check: PRIM with vector vi */
static inline int exact_check_prim(int pat, const DyadicBox *b, int vi) {
    if (vi < 0 || vi >= nV_i) return 0;
    int64_t L[8] = {0}, H[8] = {0};
    int S = box_common_scale(b, L, H);
    if (S < 0) return 0;
    int64_t ONE = (int64_t)1 << S;
    int64_t Blo[3][3], Bhi[3][3];
    unpack_B_i64(pat, L, ONE, Blo);
    unpack_B_i64(pat, H, ONE, Bhi);
    int mt = V_mt_i[vi];
    i128 tl2 = (i128)2 * ((mt == 0) ? ONE : ((mt == 1) ? L[0] : L[1]));
    const int *v2 = V2_i[vi];
    for (int r = 0; r < 3; r++) {
        i128 rlo = 0, rhi = 0;
        for (int c = 0; c < 3; c++) {
            i128 p1 = (i128)Blo[r][c] * v2[c];
            i128 p2 = (i128)Bhi[r][c] * v2[c];
            rlo += (p1 < p2) ? p1 : p2;
            rhi += (p1 > p2) ? p1 : p2;
        }
        if (rlo <= -tl2 || rhi >= tl2) return 0;
    }
    return 1;
}

/* Exact check: DET (tag = TAG_DET_LO / TAG_DET_HI_POS / TAG_DET_HI_NEG) */
static inline int exact_check_det(int mode, int pat, const DyadicBox *b, int tag) {
    int64_t L[8] = {0}, H[8] = {0};
    int S = box_common_scale(b, L, H);
    if (S < 0) return 0;
    int64_t ONE = (int64_t)1 << S;
    i128 one3 = (i128)ONE * ONE * ONE;
    i128 det_lo_req = (i128)mode * L[0] * L[1] * ONE;
    for (int mask = 0; mask < 256; mask++) {
        int64_t xc[8], Bc[3][3];
        for (int i = 0; i < 8; i++) xc[i] = (mask & (1 << i)) ? H[i] : L[i];
        unpack_B_i64(pat, xc, ONE, Bc);
        i128 d = det3_i128(Bc[0], Bc[1], Bc[2]);
        if (tag == TAG_DET_LO) {
            if (i128_abs(d) >= det_lo_req) return 0;
        } else if (tag == TAG_DET_HI_POS) {
            /* d / ONE^3 > mode * (6*sqrt(5) - 12)  <=>  d + 12*mode*ONE^3 > 6*mode*sqrt(5)*ONE^3 */
            if (d <= 0) return 0;
            i128 lhs = d + (i128)12 * mode * one3;
            i128 rhs_b = (i128)6 * mode * one3;
            if (lhs * lhs <= (i128)5 * rhs_b * rhs_b) return 0;
        } else if (tag == TAG_DET_HI_NEG) {
            if (d >= 0) return 0;
            i128 lhs = -d + (i128)12 * mode * one3;
            i128 rhs_b = (i128)6 * mode * one3;
            if (lhs * lhs <= (i128)5 * rhs_b * rhs_b) return 0;
        } else return 0;
    }
    return 1;
}

/* Exact check: DUAL with vector zi and sign sig in {+1, -1} */
static inline int exact_check_dual(int pat, const DyadicBox *b, int zi, int sig) {
    if (zi < 0 || zi >= nZ_i) return 0;
    int64_t L[8] = {0}, H[8] = {0};
    int S = box_common_scale(b, L, H);
    if (S < 0) return 0;
    int64_t ONE = (int64_t)1 << S;
    const int *z = Z_i[zi];
    for (int mask = 0; mask < 256; mask++) {
        int64_t xc[8], Bc[3][3];
        for (int i = 0; i < 8; i++) xc[i] = (mask & (1 << i)) ? H[i] : L[i];
        unpack_B_i64(pat, xc, ONE, Bc);
        i128 sd = (i128)sig * det3_i128(Bc[0], Bc[1], Bc[2]);
        if (sd <= 0) return 0;
        i128 c0 = det3_zi(z, Bc[1], Bc[2]);
        /* det(Bc[0], z, Bc[2]) = -det(z, Bc[0], Bc[2]) */
        i128 c1 = -det3_zi(z, Bc[0], Bc[2]);
        /* det(Bc[0], Bc[1], z) = det(z, Bc[0], Bc[1]) */
        i128 c2 = det3_zi(z, Bc[0], Bc[1]);
        i128 lhs = (i128_abs(c0) + i128_abs(c1) + i128_abs(c2)) * (i128)ONE;
        /* Need phi * sd > lhs  <=>  sqrt(5)*sd > 2*lhs - sd */
        i128 Lval = (i128)2 * lhs - sd;
        if (Lval < 0) continue;
        if (Lval >= (i128)3 * sd) return 0; /* guarantees Lval < 3*sd => zero __int128 overflow! */
        if ((i128)5 * sd * sd <= Lval * Lval) return 0;
    }
    return 1;
}

/* Exact check: LOC (unscaled 9D r0 = 3/128 ball ||P^{-1} B U^{-1} - A_phi||_inf < 3/128 in Z[sqrt(5)]!) */
static inline int exact_check_loc(int mode, int pat, const DyadicBox *b, int k) {
    if (mode != 1) return 0;
    int nc = 0;
    const int (*Pinv)[3][3] = NULL;
    const int (*Uinv)[3][3] = NULL;
    if (pat == 0) { nc=N_PHI_P0; Pinv=PHI_PINV_P0; Uinv=PHI_UINV_P0; }
    else if (pat == 1) { nc=N_PHI_P1; Pinv=PHI_PINV_P1; Uinv=PHI_UINV_P1; }
    else if (pat == 2) { nc=N_PHI_P2; Pinv=PHI_PINV_P2; Uinv=PHI_UINV_P2; }
    else if (pat == 3) { nc=N_PHI_P3; Pinv=PHI_PINV_P3; Uinv=PHI_UINV_P3; }
    else { nc=N_PHI_P4; Pinv=PHI_PINV_P4; Uinv=PHI_UINV_P4; }
    if (k < 0 || k >= nc) return 0;

    int64_t L[8] = {0}, H[8] = {0};
    int S = box_common_scale(b, L, H);
    if (S < 0) return 0;
    int64_t ONE = (int64_t)1 << S;
    int64_t Blo[3][3], Bhi[3][3];
    unpack_B_i64(pat, L, ONE, Blo);
    unpack_B_i64(pat, H, ONE, Bhi);

    int pr[3] = {0,0,0}, ps[3] = {0,0,0};
    for (int r = 0; r < 3; r++)
        for (int j = 0; j < 3; j++)
            if (Pinv[k][r][j] != 0) { pr[r] = j; ps[r] = Pinv[k][r][j]; }

    /* Certify for ALL 9 entries (r,c) in {0,1,2}^2:
       |M[r][c] - A_phi[r][c]| < 3/128, where M = Pinv * B * Uinv and A_phi = (A_a + A_b*sqrt(5))/2.
       Scaled by 128*ONE:
         128*m_hi - ((64*a + 3) + 64*b*sqrt(5))*ONE < 0   AND
         128*m_lo - ((64*a - 3) + 64*b*sqrt(5))*ONE > 0. */
    for (int r = 0; r < 3; r++) {
        for (int c = 0; c < 3; c++) {
            i128 m_lo = 0, m_hi = 0;
            for (int q = 0; q < 3; q++) {
                int coef = ps[r] * Uinv[k][q][c];
                if (coef > 0) {
                    m_lo += (i128)coef * Blo[pr[r]][q];
                    m_hi += (i128)coef * Bhi[pr[r]][q];
                } else if (coef < 0) {
                    m_lo += (i128)coef * Bhi[pr[r]][q];
                    m_hi += (i128)coef * Blo[pr[r]][q];
                }
            }
            int aa = A_PHI_A[r][c], bb = A_PHI_B[r][c];
            i128 up_a = (i128)128 * m_hi - (i128)(64 * aa + 3) * (i128)ONE;
            i128 up_b = -(i128)(64 * bb) * (i128)ONE;
            if (!z5_lt0(up_a, up_b)) return 0;
            i128 dn_a = (i128)128 * m_lo - (i128)(64 * aa - 3) * (i128)ONE;
            i128 dn_b = -(i128)(64 * bb) * (i128)ONE;
            if (!z5_gt0(dn_a, dn_b)) return 0;
        }
    }
    return 1;
}

#endif
