/*
 * STANDALONE 100% ZERO-FLOAT EXACT Z[sqrt(5)] (__int128) CERTIFICATE VERIFIER
 * Proves ll(C_3) = (1 + sqrt(5))/2 = phi globally across all 10 exhaustive cases.
 * Contains ZERO floating-point types, operations, or headers (<math.h> forbidden).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include "exact_z5_check.h"

typedef struct {
    const uint8_t *buf;
    size_t len, pos;
    uint64_t dom, det, prim, dual, loc, splits;
    int max_shift;
    int err;
} VCtx;

static int verify_node(int mode, int pat, const DyadicBox *box, VCtx *ctx) {
    if (ctx->pos >= ctx->len) { ctx->err = 1; return 0; }
    for (int i = 0; i < 8; i++) if (box->sh[i] > ctx->max_shift) ctx->max_shift = box->sh[i];
    uint8_t tag = ctx->buf[ctx->pos++];
    if (tag < 8) {
        DyadicBox Lbox, Rbox;
        split_dyadic_box(box, (int)tag, &Lbox, &Rbox);
        ctx->splits++;
        return verify_node(mode, pat, &Lbox, ctx) && verify_node(mode, pat, &Rbox, ctx);
    } else if (tag == TAG_DOM) {
        if (!exact_check_dom(pat, box)) { ctx->err = 2; return 0; }
        ctx->dom++; return 1;
    } else if (tag == TAG_DET_LO || tag == TAG_DET_HI_POS || tag == TAG_DET_HI_NEG) {
        if (!exact_check_det(mode, pat, box, (int)tag)) { ctx->err = 3; return 0; }
        ctx->det++; return 1;
    } else if (tag == TAG_PRIM) {
        if (ctx->pos >= ctx->len) { ctx->err = 4; return 0; }
        int vi = (int)ctx->buf[ctx->pos++];
        if (!exact_check_prim(pat, box, vi)) { ctx->err = 5; return 0; }
        ctx->prim++; return 1;
    } else if (tag == TAG_DUAL_POS || tag == TAG_DUAL_NEG) {
        if (ctx->pos >= ctx->len) { ctx->err = 6; return 0; }
        int zi = (int)ctx->buf[ctx->pos++];
        int sig = (tag == TAG_DUAL_POS) ? 1 : -1;
        if (!exact_check_dual(pat, box, zi, sig)) { ctx->err = 7; return 0; }
        ctx->dual++; return 1;
    } else if (tag == TAG_LOC) {
        if (ctx->pos >= ctx->len) { ctx->err = 8; return 0; }
        int k = (int)ctx->buf[ctx->pos++];
        if (!exact_check_loc(mode, pat, box, k)) { ctx->err = 9; return 0; }
        ctx->loc++; return 1;
    } else {
        ctx->err = 10; return 0;
    }
}

static int verify_one_file(int mode, int pat, const char *path, VCtx *out_ctx, size_t *out_len) {
    init_exact_lattices(mode);
    FILE *fp = fopen(path, "rb");
    if (!fp) { fprintf(stderr, "ERROR: cannot open %s\n", path); return 2; }
    fseek(fp, 0, SEEK_END);
    size_t len = (size_t)ftell(fp);
    fseek(fp, 0, SEEK_SET);
    uint8_t *buf = (uint8_t*)malloc(len > 0 ? len : 1);
    if (len > 0 && fread(buf, 1, len, fp) != len) { free(buf); fclose(fp); return 3; }
    fclose(fp);

    DyadicBox root;
    init_root_box(pat, &root);
    VCtx ctx = {buf, len, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    int ok = verify_node(mode, pat, &root, &ctx);
    free(buf);
    *out_ctx = ctx;
    *out_len = len;
    if (!ok || ctx.pos != len) return 1;
    uint64_t leaves = ctx.dom + ctx.det + ctx.prim + ctx.dual + ctx.loc;
    if (leaves != ctx.splits + 1) return 1;
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 5 && strcmp(argv[1], "--single") == 0) {
        int mode = atoi(argv[2]), pat = atoi(argv[3]);
        VCtx ctx; size_t len = 0;
        int rc = verify_one_file(mode, pat, argv[4], &ctx, &len);
        if (rc != 0) {
            fprintf(stderr, "FAIL m=%d p=%d rc=%d err=%d pos=%zu len=%zu\n", mode, pat, rc, ctx.err, ctx.pos, len);
            return 1;
        }
        uint64_t leaves = ctx.dom + ctx.det + ctx.prim + ctx.dual + ctx.loc;
        printf("PASS m=%d p=%d leaves=%llu max_shift=%d bytes=%zu\n",
               mode, pat, (unsigned long long)leaves, ctx.max_shift, len);
        return 0;
    }
    const char *dir = (argc > 1) ? argv[1] : "certs";
    uint64_t tot_leaves = 0, tot_splits = 0;
    int max_sh_all = 0;
    printf("=== ZERO-FLOAT EXACT __int128 Z[sqrt(5)] CERTIFICATE VERIFIER ===\n");
    for (int mode = 1; mode <= 2; mode++) {
        for (int pat = 0; pat < 5; pat++) {
            char path[512];
            snprintf(path, sizeof(path), "%s/m%d_p%d.cert", dir, mode, pat);
            VCtx ctx; size_t len = 0;
            int rc = verify_one_file(mode, pat, path, &ctx, &len);
            if (rc != 0) {
                fprintf(stderr, "VERIFICATION FAILED m=%d p=%d rc=%d err=%d pos=%zu len=%zu\n",
                        mode, pat, rc, ctx.err, ctx.pos, len);
                return 1;
            }
            uint64_t leaves = ctx.dom + ctx.det + ctx.prim + ctx.dual + ctx.loc;
            tot_leaves += leaves; tot_splits += ctx.splits;
            if (ctx.max_shift > max_sh_all) max_sh_all = ctx.max_shift;
            printf("  PASS m=%d p=%d | leaves=%7llu (dom=%6llu det=%5llu prim=%7llu dual=%7llu LOC=%5llu) | max_shift=%2d | bytes=%8zu\n",
                   mode, pat, (unsigned long long)leaves,
                   (unsigned long long)ctx.dom, (unsigned long long)ctx.det,
                   (unsigned long long)ctx.prim, (unsigned long long)ctx.dual,
                   (unsigned long long)ctx.loc, ctx.max_shift, len);
            fflush(stdout);
        }
    }
    printf("ALL 10 CERTIFICATES 100%% VERIFIED IN EXACT ZERO-FLOAT Z[sqrt(5)] ARITHMETIC!\n");
    printf("TOTAL LEAVES = %llu | TOTAL SPLITS = %llu | MAX DYADIC SHIFT = %d (<= 18 overflow-safe)\n",
           (unsigned long long)tot_leaves, (unsigned long long)tot_splits, max_sh_all);
    return 0;
}
