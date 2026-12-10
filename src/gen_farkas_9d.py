#!/usr/bin/env python3
"""Generate and exact-Q(sqrt(5))-verify 18-face 9D unscaled Farkas certificates at r_0 = 3/128."""
import json
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_zero_float as vzf

Q5 = vzf.Q5


def main():
    root = Path(__file__).resolve().parent.parent
    old = json.loads((root / "certs" / "farkas_16_faces.json").read_text(encoding="utf-8"))
    primal_constraints = old["primal_constraints"]
    dual_constraints = old["dual_constraints"]

    phi_f = (1.0 + 5.0 ** 0.5) / 2.0
    A_f = np.array([
        [1.0, -1.0 / phi_f, -1.0],
        [1.0 / phi_f, 1.0, 1.0 / (phi_f ** 2)],
        [0.0, -1.0 / (phi_f ** 2), 1.0 / phi_f],
    ])

    def pmul(p1, p2):
        out = {}
        for m1, c1 in p1.items():
            for m2, c2 in p2.items():
                if (m1 & m2) == 0:
                    out[m1 | m2] = out.get(m1 | m2, 0.0) + c1 * c2
        return out

    def padd(p1, p2, sc=1.0):
        out = dict(p1)
        for m, c in p2.items():
            out[m] = out.get(m, 0.0) + c * sc
        return out

    def pdet3(M):
        m0 = padd(pmul(M[1][1], M[2][2]), pmul(M[1][2], M[2][1]), -1.0)
        m1 = padd(pmul(M[1][0], M[2][2]), pmul(M[1][2], M[2][0]), -1.0)
        m2 = padd(pmul(M[1][0], M[2][1]), pmul(M[1][1], M[2][0]), -1.0)
        return padd(padd(pmul(M[0][0], m0), pmul(M[0][1], m1), -1.0), pmul(M[0][2], m2), 1.0)

    B_f = [[{0: A_f[r, c], 1 << (3 * r + c): 1.0} for c in range(3)] for r in range(3)]
    pdet_f = pdet3(B_f)

    Gp = np.zeros((6, 9))
    for i, pc in enumerate(primal_constraints):
        z, arow, asgn = pc["z"], pc["row"], pc["sign"]
        for c in range(3):
            Gp[i, 3 * arow + c] = asgn * z[c]

    dual_pf = []
    Gd = np.zeros((6, 9))
    for j, dc in enumerate(dual_constraints):
        w, sgns = dc["w"], dc["signs"]
        p = padd({}, pdet_f, -phi_f)
        for k in range(3):
            Bk = [list(row) for row in B_f]
            Bk[k] = [{0: float(w[c])} for c in range(3)]
            p = padd(p, pdet3(Bk), float(sgns[k]))
        dual_pf.append(p)
        for m in range(9):
            Gd[j, m] = p.get(1 << m, 0.0)

    G = np.vstack([Gp, Gd])
    m2_masks = sorted({m for p in dual_pf for m in p if bin(m).count("1") == 2})
    m3_masks = sorted({m for p in dual_pf for m in p if bin(m).count("1") == 3})
    n2, n3 = len(m2_masks), len(m3_masks)
    r0_f = 3.0 / 128.0
    nvars = 12 + 9 + n2 + n3
    c_obj = np.zeros(nvars)
    c_obj[21:21 + n2] = r0_f
    c_obj[21 + n2:] = r0_f * r0_f

    DEN = 1024
    faces = []
    for k in range(9):
        for sgn in (1, -1):
            A_ub, b_ub = [], []
            row = np.zeros(nvars)
            row[:12] = sgn * G[:, k]
            for m in range(9):
                if m != k:
                    row[12 + m] = 1.0
            A_ub.append(row)
            b_ub.append(-1.0)
            for m in range(9):
                if m == k:
                    continue
                r1 = np.zeros(nvars); r1[:12] = G[:, m]; r1[12 + m] = -1.0
                r2 = np.zeros(nvars); r2[:12] = -G[:, m]; r2[12 + m] = -1.0
                A_ub.extend([r1, r2]); b_ub.extend([0.0, 0.0])
            for idx, mask in enumerate(m2_masks):
                coeffs = [dual_pf[j].get(mask, 0.0) for j in range(6)]
                r1 = np.zeros(nvars); r1[6:12] = coeffs; r1[21 + idx] = -1.0
                r2 = np.zeros(nvars); r2[6:12] = [-c for c in coeffs]; r2[21 + idx] = -1.0
                A_ub.extend([r1, r2]); b_ub.extend([0.0, 0.0])
            for idx, mask in enumerate(m3_masks):
                coeffs = [dual_pf[j].get(mask, 0.0) for j in range(6)]
                r1 = np.zeros(nvars); r1[6:12] = coeffs; r1[21 + n2 + idx] = -1.0
                r2 = np.zeros(nvars); r2[6:12] = [-c for c in coeffs]; r2[21 + n2 + idx] = -1.0
                A_ub.extend([r1, r2]); b_ub.extend([0.0, 0.0])
            res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=(0, None), method="highs")
            assert res.success, f"LP failed on ({k},{sgn})"
            w = res.x[:12]
            lam_num = [max(0, int(round(w[i] * DEN))) for i in range(6)]
            mu_num = [max(0, int(round(w[6 + j] * DEN))) for j in range(6)]
            faces.append({
                "coord": k,
                "sign": sgn,
                "denom": DEN,
                "lam_num": lam_num,
                "mu_num": mu_num,
            })

    # Exact Q(sqrt(5)) verification of ALL 18 faces at r0 = 3/128!
    r0 = Fraction(3, 128)
    phi = Q5(Fraction(1, 2), Fraction(1, 2))
    A = vzf.build_A_phi()

    def qmul(p1, p2):
        out = {}
        for m1, c1 in p1.items():
            for m2, c2 in p2.items():
                if (m1 & m2) == 0:
                    m = m1 | m2
                    val = c1 * c2
                    out[m] = out[m] + val if m in out else val
        return {m: c for m, c in out.items() if c != 0}

    def qadd(p1, p2, sc=1):
        out = dict(p1)
        for m, c in p2.items():
            val = c * sc
            if val == 0: continue
            out[m] = out[m] + val if m in out else val
        return {m: c for m, c in out.items() if c != 0}

    def qdet3(M):
        m0 = qadd(qmul(M[1][1], M[2][2]), qmul(M[1][2], M[2][1]), -1)
        m1 = qadd(qmul(M[1][0], M[2][2]), qmul(M[1][2], M[2][0]), -1)
        m2 = qadd(qmul(M[1][0], M[2][1]), qmul(M[1][1], M[2][0]), -1)
        return qadd(qadd(qmul(M[0][0], m0), qmul(M[0][1], m1), -1), qmul(M[0][2], m2), 1)

    B_q = [[{0: A[r][c], 1 << (3 * r + c): Q5(1)} for c in range(3)] for r in range(3)]
    pdet_q = qdet3(B_q)
    det_err_q = sum((c.abs() * (r0 ** bin(m).count("1")) for m, c in pdet_q.items() if m > 0), Q5(0))
    assert pdet_q[0] - det_err_q > Q5(0)

    primal_q = []
    for pc in primal_constraints:
        z, arow, asgn = pc["z"], pc["row"], pc["sign"]
        az = [A[r][0]*z[0] + A[r][1]*z[1] + A[r][2]*z[2] for r in range(3)]
        assert az[arow] * asgn == Q5(1)
        l1z = abs(z[0]) + abs(z[1]) + abs(z[2])
        for r in range(3):
            if r != arow:
                assert az[r].abs() + Q5(2 * l1z * r0) < Q5(1)
        primal_q.append({1 << (3 * arow + c): Q5(asgn * z[c]) for c in range(3) if z[c] != 0})

    dual_q = []
    for dc in dual_constraints:
        w, sgns = dc["w"], dc["signs"]
        expr = qadd({}, pdet_q, -phi)
        for k in range(3):
            Bk = [list(row) for row in B_q]
            Bk[k] = [{0: Q5(w[c])} if w[c] != 0 else {} for c in range(3)]
            pk = qdet3(Bk)
            c0 = pk.get(0, Q5(0)) * sgns[k]
            err = sum((c.abs() * (r0 ** bin(m).count("1")) for m, c in pk.items() if m > 0), Q5(0))
            assert c0 - err > Q5(0)
            expr = qadd(expr, pk, sgns[k])
        assert expr.get(0, Q5(0)) == Q5(0)
        dual_q.append(expr)

    min_gap_f = 1e9
    for fc in faces:
        k, sgn, den = fc["coord"], fc["sign"], fc["denom"]
        H = {}
        for i in range(6):
            if fc["lam_num"][i]:
                H = qadd(H, primal_q[i], Fraction(fc["lam_num"][i], den))
        for j in range(6):
            if fc["mu_num"][j]:
                H = qadd(H, dual_q[j], Fraction(fc["mu_num"][j], den))
        assert H.get(0, Q5(0)) == Q5(0)
        v = [H.get(1 << m, Q5(0)) for m in range(9)]
        c_lin = -(v[k] * sgn + sum((v[m].abs() for m in range(9) if m != k), Q5(0)))
        M2 = sum((c.abs() for m, c in H.items() if bin(m).count("1") == 2), Q5(0))
        M3 = sum((c.abs() for m, c in H.items() if bin(m).count("1") == 3), Q5(0))
        gap = c_lin - M2 * r0 - M3 * (r0 * r0)
        assert gap > Q5(0), f"Exact Q(sqrt(5)) check failed on ({k},{sgn})"
        gf = float(gap.a) + float(gap.b) * (5.0 ** 0.5)
        min_gap_f = min(min_gap_f, gf)

    out_obj = {
        "dimension": 9,
        "radius_num": 3,
        "radius_den": 128,
        "primal_constraints": primal_constraints,
        "dual_constraints": dual_constraints,
        "faces": faces,
    }
    (root / "certs" / "farkas_18_faces_9d.json").write_text(json.dumps(out_obj, indent=2) + "\n", encoding="utf-8")
    print(f"SUCCESS: All 18 9D Farkas faces exact-verified in Q(sqrt(5)) at r_0 = 3/128! min_gap = {min_gap_f:.6f}")


if __name__ == "__main__":
    main()
