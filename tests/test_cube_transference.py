import hashlib
import json
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))
import verify_zero_float as vzf  # noqa: E402


def test_ast_and_c11_zero_float():
    vzf.verify_ast_zero_float(ROOT)


def test_2d_silver_ratio_exact():
    vzf.verify_2d_silver_witness()


def test_3d_golden_ratio_lower_bound_exact():
    vzf.verify_3d_golden_witness()


def test_18_farkas_9d_local_exactness_faces_exact():
    vzf.verify_local_exactness_farkas(ROOT)


def test_48_canonical_copies_and_root_bounds():
    vzf.verify_canonical_copies_and_root_bounds(ROOT)


def test_manifest_sha256_integrity():
    manifest = json.loads((ROOT / "certs" / "MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["total_leaves"] == 9785529
    assert manifest["total_splits"] == 9785519
    assert manifest["max_dyadic_shift"] == 16
    assert manifest["farkas_faces"] == 18
    assert manifest["canonical_copies"] == 48
    for name, info in manifest["files"].items():
        p = ROOT / "certs" / name
        assert p.exists(), f"Missing {name}"
        assert p.stat().st_size == info["bytes"]
        assert hashlib.sha256(p.read_bytes()).hexdigest() == info["sha256"]
    arch = manifest["archive"]
    ap = ROOT / "certs" / arch["name"]
    assert ap.exists()
    assert ap.stat().st_size == arch["bytes"]
    assert hashlib.sha256(ap.read_bytes()).hexdigest() == arch["sha256"]


def test_adversarial_aphi_survives_non_loc_pruners():
    """
    Adversarial soundness check: a tight dyadic box around an exact canonical copy B = P A_phi U
    (copy k=0 in pat=0) MUST NOT be pruned by DOM, DET, PRIM, or DUAL -- ONLY LOC may accept it!
    """
    cdata = json.loads((ROOT / "certs" / "canonical_copies.json").read_text(encoding="utf-8"))
    entry = cdata["copies"]["0"][0]
    Pinv = entry["Pinv"]
    Uinv = entry["Uinv"]
    # Compute P = Pinv^T and U = Uinv^{-1} (exact integer matrices!)
    P = [[Pinv[c][r] for c in range(3)] for r in range(3)]
    detUinv = (Uinv[0][0]*(Uinv[1][1]*Uinv[2][2]-Uinv[1][2]*Uinv[2][1])
             - Uinv[0][1]*(Uinv[1][0]*Uinv[2][2]-Uinv[1][2]*Uinv[2][0])
             + Uinv[0][2]*(Uinv[1][0]*Uinv[2][1]-Uinv[1][1]*Uinv[2][0]))
    U = [[0]*3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            rs = [r for r in range(3) if r != j]
            cs = [c for c in range(3) if c != i]
            minor = Uinv[rs[0]][cs[0]]*Uinv[rs[1]][cs[1]] - Uinv[rs[0]][cs[1]]*Uinv[rs[1]][cs[0]]
            cof = minor if (i + j) % 2 == 0 else -minor
            U[i][j] = cof // detUinv
    A = vzf.build_A_phi()
    # B = P * A * U in exact Q(sqrt(5))
    PA = [[sum((A[k][c] * P[r][k] for k in range(3)), vzf.Q5(0)) for c in range(3)] for r in range(3)]
    B = [[sum((PA[r][k] * U[k][c] for k in range(3)), vzf.Q5(0)) for c in range(3)] for r in range(3)]
    # Pack pat=0 coordinates: x = [B11, B22, B10, B20, B01, B21, B02, B12]
    xs = [B[1][1], B[2][2], B[1][0], B[2][0], B[0][1], B[2][1], B[0][2], B[1][2]]
    # Bracket each x_i tightly with denominator 2^12 = 4096 in exact Q(sqrt(5))!
    lo, hi = [], []
    for x in xs:
        # Exact floor(4096 * x) via binary search in Q(sqrt(5))
        a, b = -8192, 8192
        while a + 1 < b:
            m = (a + b) // 2
            if x >= vzf.Q5(Fraction(m, 4096)):
                a = m
            else:
                b = m
        lo.append(a)
        hi.append(a if x == vzf.Q5(Fraction(a, 4096)) else a + 1)

    c_test = f"""
#include <stdio.h>
#include "exact_z5_check.h"
int main(void) {{
    init_exact_lattices(1);
    DyadicBox box;
    int64_t l[8] = {{{",".join(str(v) for v in lo)}}};
    int64_t h[8] = {{{",".join(str(v) for v in hi)}}};
    for (int i = 0; i < 8; i++) {{ box.lo[i] = l[i]; box.hi[i] = h[i]; box.sh[i] = 12; }}
    if (exact_check_dom(0, &box)) return 10;
    if (exact_check_det(1, 0, &box, TAG_DET_LO)) return 11;
    if (exact_check_det(1, 0, &box, TAG_DET_HI_POS)) return 12;
    if (exact_check_det(1, 0, &box, TAG_DET_HI_NEG)) return 13;
    for (int vi = 0; vi < nV_i; vi++)
        if (exact_check_prim(0, &box, vi)) return 20;
    for (int zi = 0; zi < nZ_i; zi++) {{
        if (exact_check_dual(0, &box, zi, 1)) return 30;
        if (exact_check_dual(0, &box, zi, -1)) return 31;
    }}
    if (!exact_check_loc(1, 0, &box, 0)) return 40;
    return 0;
}}
"""
    with tempfile.TemporaryDirectory() as td:
        src = Path(td) / "adv.c"
        exe = Path(td) / "adv"
        src.write_text(c_test, encoding="utf-8")
        subprocess.run(
            ["gcc", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror",
             f"-I{ROOT / 'src'}", str(src), "-o", str(exe)],
            check=True,
        )
        res = subprocess.run([str(exe)], capture_output=True, text=True)
        assert res.returncode == 0, f"Adversarial A_phi test failed with code {res.returncode}"


def test_adversarial_certificate_mutation_rejected():
    """Mutating any certificate (truncation, trailing byte, corrupted witness) MUST fail C11 verifier."""
    exe = ROOT / "src" / "verify_exact_c99"
    assert exe.exists()
    orig = (ROOT / "certs" / "m2_p4.cert").read_bytes()
    # First confirm clean m2_p4.cert passes in < 0.1s
    r0 = subprocess.run([str(exe), "--single", "2", "4", str(ROOT / "certs" / "m2_p4.cert")],
                        capture_output=True, text=True)
    assert r0.returncode == 0 and "leaves=9733" in r0.stdout

    with tempfile.TemporaryDirectory() as td:
        tdir = Path(td)
        # 1. Truncated by 1 byte -> MUST fail
        f1 = tdir / "trunc.cert"; f1.write_bytes(orig[:-1])
        assert subprocess.run([str(exe), "--single", "2", "4", str(f1)], capture_output=True).returncode != 0
        # 2. Trailing byte appended -> MUST fail
        f2 = tdir / "trail.cert"; f2.write_bytes(orig + b"\x10")
        assert subprocess.run([str(exe), "--single", "2", "4", str(f2)], capture_output=True).returncode != 0
        # 3. Corrupted PRIM tag -> DOM -> MUST fail
        mut = bytearray(orig)
        idx = mut.find(b"\x14")
        assert idx > 0
        mut[idx] = 16
        f3 = tdir / "mut.cert"; f3.write_bytes(bytes(mut))
        assert subprocess.run([str(exe), "--single", "2", "4", str(f3)], capture_output=True).returncode != 0
        # 4. Corrupted DUAL sign flip -> MUST fail
        mut2 = bytearray(orig)
        idx2 = mut2.find(b"\x15")
        assert idx2 > 0
        mut2[idx2] = 22
        f4 = tdir / "mut2.cert"; f4.write_bytes(bytes(mut2))
        assert subprocess.run([str(exe), "--single", "2", "4", str(f4)], capture_output=True).returncode != 0


def test_pure_python_exact_replay_m2_p4():
    """Replay 100% of m2_p4.cert (9,733 leaves) in pure Python int Z[sqrt(5)] arithmetic."""
    Z_i, V2_i, V_mt = vzf.init_py_lattices(2)
    raw = (ROOT / "certs" / "m2_p4.cert").read_bytes()
    pos = 0
    lo0 = [128, 128, 0, 0, -153, -153, -182, -182]
    hi0 = [153, 182, 128, 128, 153, 153, 182, 182]
    stack = [(lo0, hi0, [7] * 8)]
    leaves = 0
    while stack:
        lo, hi, sh = stack.pop()
        tag = raw[pos]; pos += 1
        if tag < 8:
            d = tag; s = lo[d] + hi[d]
            l1, h1, s1 = list(lo), list(hi), list(sh)
            l2, h2, s2 = list(lo), list(hi), list(sh)
            if (s & 1) == 0:
                m = s >> 1; h1[d] = m; l2[d] = m
            else:
                l2v, h2v = lo[d] << 1, hi[d] << 1; m = (l2v + h2v) >> 1
                l1[d], h1[d], s1[d] = l2v, m, sh[d] + 1
                l2[d], h2[d], s2[d] = m, h2v, sh[d] + 1
            stack.append((l2, h2, s2)); stack.append((l1, h1, s1))
            continue
        leaves += 1
        S = max(sh)
        L = [lo[i] << (S - sh[i]) for i in range(8)]
        H = [hi[i] << (S - sh[i]) for i in range(8)]
        ONE = 1 << S
        if tag == 16:
            s2 = 1 << (2 * S)
            assert (L[0] > H[1] or (L[0]*L[1] + 12*s2)**2 > 180*s2*s2 or H[2] < L[3]
                    or any((L[i] if L[i]>=0 else (-H[i] if H[i]<=0 else 0)) > H[0] for i in (4, 5))
                    or any((L[i] if L[i]>=0 else (-H[i] if H[i]<=0 else 0)) > H[1] for i in (6, 7)))
        elif tag in (17, 18, 19):
            one3 = ONE ** 3; det_lo_req = 2 * L[0] * L[1] * ONE
            for mask in range(256):
                xc = [H[i] if (mask & (1 << i)) else L[i] for i in range(8)]
                Bc = vzf.unpack_B_int(4, xc, ONE)
                d = vzf.det3_int(Bc[0], Bc[1], Bc[2])
                if tag == 17: assert abs(d) < det_lo_req
                elif tag == 18: assert d > 0 and (d + 24*one3)**2 > 5*(12*one3)**2
                else: assert d < 0 and (-d + 24*one3)**2 > 5*(12*one3)**2
        elif tag == 20:
            vi = raw[pos]; pos += 1
            Blo = vzf.unpack_B_int(4, L, ONE); Bhi = vzf.unpack_B_int(4, H, ONE)
            mt = V_mt[vi]; tl2 = 2 * (ONE if mt == 0 else (L[0] if mt == 1 else L[1]))
            v2 = V2_i[vi]
            for r in range(3):
                rlo = 0; rhi = 0
                for c in range(3):
                    p1 = Blo[r][c]*v2[c]; p2 = Bhi[r][c]*v2[c]
                    rlo += p1 if p1 < p2 else p2; rhi += p1 if p1 > p2 else p2
                assert -tl2 < rlo and rhi < tl2
        elif tag in (21, 22):
            zi = raw[pos]; pos += 1; sig = 1 if tag == 21 else -1; z = Z_i[zi]
            for mask in range(256):
                xc = [H[i] if (mask & (1 << i)) else L[i] for i in range(8)]
                Bc = vzf.unpack_B_int(4, xc, ONE)
                sd = sig * vzf.det3_int(Bc[0], Bc[1], Bc[2]); assert sd > 0
                c0 = vzf.det3_int(z, Bc[1], Bc[2])
                c1 = -vzf.det3_int(z, Bc[0], Bc[2])
                c2 = vzf.det3_int(z, Bc[0], Bc[1])
                lhs = (abs(c0) + abs(c1) + abs(c2)) * ONE
                Lval = 2 * lhs - sd
                assert Lval < 0 or 5 * sd * sd > Lval * Lval
        else:
            raise AssertionError(f"Unexpected tag {tag}")
    assert pos == len(raw) and leaves == 9733
