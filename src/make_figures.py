#!/usr/bin/env python3
"""Generate 3 publication-grade 300-DPI figures (PNG + PDF) and print exact LaTeX tables."""
import json
import math
from fractions import Fraction
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d.art3d import Poly3DCollection

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.5,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

PHI = (1.0 + math.sqrt(5.0)) / 2.0
A_PHI = np.array([
    [1.0, -1.0 / PHI, -1.0],
    [1.0 / PHI, 1.0, 1.0 / (PHI ** 2)],
    [0.0, -1.0 / (PHI ** 2), 1.0 / PHI],
], dtype=float)
A_PHI_INV_T = np.linalg.inv(A_PHI).T


def make_fig1(out_dir: Path) -> None:
    fig = plt.figure(figsize=(13.2, 4.3))
    gs = fig.add_gridspec(1, 3, width_ratios=[1.12, 1.12, 1.0], wspace=0.22)

    # Panel (a): Cube C_3 and 12 primal contacts
    ax1 = fig.add_subplot(gs[0, 0], projection="3d")
    verts_cube = np.array([[x, y, z] for x in (-1, 1) for y in (-1, 1) for z in (-1, 1)])
    faces_cube = [
        [0, 1, 3, 2], [4, 5, 7, 6], [0, 1, 5, 4],
        [2, 3, 7, 6], [0, 2, 6, 4], [1, 3, 7, 5],
    ]
    poly_c = Poly3DCollection([[verts_cube[i] for i in f] for f in faces_cube],
                              alpha=0.10, facecolor="#3b82f6", edgecolor="#1e3a8a", linewidth=0.8)
    ax1.add_collection3d(poly_c)
    primal_z = [(1,0,0), (0,1,0), (0,0,1), (1,0,1), (0,1,-1), (1,-1,1)]
    pts_p = []
    for z in primal_z:
        v = A_PHI @ np.array(z, dtype=float)
        pts_p.append(v)
        pts_p.append(-v)
    pts_p = np.array(pts_p)
    ax1.scatter(pts_p[:, 0], pts_p[:, 1], pts_p[:, 2], color="#dc2626", s=42, depthshade=False,
                edgecolors="white", linewidths=0.6, label="12 primal contacts ($\\|v\\|_\\infty = 1$)")
    colors_b = ["#0f766e", "#b45309", "#6d28d9"]
    for idx in range(3):
        v = A_PHI[:, idx]
        ax1.plot([0, v[0]], [0, v[1]], [0, v[2]], color=colors_b[idx], linewidth=2.2)
        ax1.text(v[0]*1.14, v[1]*1.14, v[2]*1.14, f"$a_{idx+1}$", color=colors_b[idx],
                 fontsize=9.5, fontweight="bold")
    ax1.set_xlim(-1.25, 1.25); ax1.set_ylim(-1.25, 1.25); ax1.set_zlim(-1.25, 1.25)
    ax1.set_xlabel("$x_1$", labelpad=4); ax1.set_ylabel("$x_2$", labelpad=4); ax1.set_zlabel("$x_3$", labelpad=4)
    ax1.set_xticks([-1, 0, 1]); ax1.set_yticks([-1, 0, 1]); ax1.set_zticks([-1, 0, 1])
    ax1.view_init(elev=22, azim=35)
    ax1.set_title("(a) Primal $\\Lambda_\\varphi$ on $\\partial C_3$ (12 contacts)", pad=6)
    ax1.legend(loc="lower center", bbox_to_anchor=(0.5, -0.13), frameon=False)

    # Panel (b): Scaled octahedron phi * O_3 and 12 dual contacts
    ax2 = fig.add_subplot(gs[0, 1], projection="3d")
    verts_oct = PHI * np.array([[1,0,0], [-1,0,0], [0,1,0], [0,-1,0], [0,0,1], [0,0,-1]])
    faces_oct = [
        [0,2,4], [0,4,3], [0,3,5], [0,5,2],
        [1,2,4], [1,4,3], [1,3,5], [1,5,2],
    ]
    poly_o = Poly3DCollection([[verts_oct[i] for i in f] for f in faces_oct],
                              alpha=0.14, facecolor="#f59e0b", edgecolor="#92400e", linewidth=0.8)
    ax2.add_collection3d(poly_o)
    dual_w = [(0,0,1), (0,1,0), (0,1,1), (1,-1,-1), (1,0,-1), (1,1,0)]
    pts_d = []
    for w in dual_w:
        u = A_PHI_INV_T @ np.array(w, dtype=float)
        pts_d.append(u)
        pts_d.append(-u)
    pts_d = np.array(pts_d)
    ax2.scatter(pts_d[:, 0], pts_d[:, 1], pts_d[:, 2], color="#1d4ed8", s=42, depthshade=False,
                edgecolors="white", linewidths=0.6, label="12 dual contacts ($\\|u\\|_1 = \\varphi$)")
    for idx in range(3):
        u = A_PHI_INV_T[:, idx]
        ax2.plot([0, u[0]], [0, u[1]], [0, u[2]], color=colors_b[idx], linewidth=1.8, linestyle="--")
    lim = 1.75
    ax2.set_xlim(-lim, lim); ax2.set_ylim(-lim, lim); ax2.set_zlim(-lim, lim)
    ax2.set_xlabel("$y_1$", labelpad=4); ax2.set_ylabel("$y_2$", labelpad=4); ax2.set_zlabel("$y_3$", labelpad=4)
    ax2.set_xticks([-1, 0, 1]); ax2.set_yticks([-1, 0, 1]); ax2.set_zticks([-1, 0, 1])
    ax2.view_init(elev=22, azim=35)
    ax2.set_title("(b) Dual $\\Lambda_\\varphi^*$ on $\\partial(\\varphi O_3)$ (12 contacts)", pad=6)
    ax2.legend(loc="lower center", bbox_to_anchor=(0.5, -0.13), frameon=False)

    # Panel (c): Dimension progression d = 1, 2, 3
    ax3 = fig.add_subplot(gs[0, 2])
    dims = np.array([1, 2, 3])
    cube_vals = [1.0, (1.0 + math.sqrt(2.0)) / 2.0, PHI]
    ball_vals = [1.0, math.sqrt(4.0 / 3.0), math.sqrt(3.0 / 2.0)]
    ax3.plot(dims, cube_vals, "-o", color="#dc2626", linewidth=2.3, markersize=7.5,
             label="Cube $\\mathrm{ll}(C_d)$ (exact)")
    ax3.plot(dims, ball_vals, "--s", color="#2563eb", linewidth=1.8, markersize=6.5,
             label="Euclidean ball $\\mathrm{ll}(B_2^d)$")
    ax3.scatter([3], [1.5], marker="D", color="#0f766e", s=55, zorder=5,
                label="$A_3/A_3^*$ rhombic dodecahedron ($1.5$)")
    annots = [
        (1, 1.0, "$1$", (8, 4)),
        (2, cube_vals[1], "$\\frac{1+\\sqrt{2}}{2}\\approx 1.2071$", (-42, 16)),
        (3, PHI, "$\\varphi=\\frac{1+\\sqrt{5}}{2}\\approx 1.6180$", (-106, -3)),
    ]
    for x, y, txt, off in annots:
        ax3.annotate(txt, (x, y), xytext=off, textcoords="offset points",
                     fontsize=8.5, fontweight="bold", color="#991b1b")
    ax3.annotate("$\\sqrt{3/2}\\approx 1.2247$", (3, ball_vals[2]), xytext=(-76, -18),
                 textcoords="offset points", fontsize=8.5, color="#1d4ed8")
    ax3.annotate("$1.5$", (3, 1.5), xytext=(-24, -4),
                 textcoords="offset points", fontsize=8.5, fontweight="bold", color="#0f766e")
    ax3.set_xlim(0.75, 3.25)
    ax3.set_ylim(0.92, 1.92)
    ax3.set_xticks([1, 2, 3])
    ax3.set_xticklabels(["$d=1$", "$d=2$", "$d=3$"])
    ax3.set_ylabel("Exact polar transference constant $\\mathrm{ll}(K)$")
    ax3.set_title("(c) Exact $\\mathrm{ll}(C_d)$ progression", pad=6)
    ax3.grid(axis="y", linestyle=":", alpha=0.5)
    ax3.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#e5e7eb")

    fig.subplots_adjust(left=0.03, right=0.98, top=0.90, bottom=0.14)
    fig.savefig(out_dir / "fig1_golden_lattice_geometry.png", bbox_inches="tight")
    fig.savefig(out_dir / "fig1_golden_lattice_geometry.pdf", bbox_inches="tight")
    plt.close(fig)


def eval_farkas_stats(repo_root: Path):
    farkas = json.loads((repo_root / "certs" / "farkas_18_faces_9d.json").read_text(encoding="utf-8"))
    r0 = 3.0 / 128.0

    def poly_mul(p1, p2):
        out = {}
        for m1, c1 in p1.items():
            for m2, c2 in p2.items():
                if (m1 & m2) == 0:
                    m = m1 | m2
                    out[m] = out.get(m, 0.0) + c1 * c2
        return out

    def poly_add(p1, p2, sc=1.0):
        out = dict(p1)
        for m, c in p2.items():
            out[m] = out.get(m, 0.0) + c * sc
        return out

    def det3p(M):
        m0 = poly_add(poly_mul(M[1][1], M[2][2]), poly_mul(M[1][2], M[2][1]), -1.0)
        m1 = poly_add(poly_mul(M[1][0], M[2][2]), poly_mul(M[1][2], M[2][0]), -1.0)
        m2 = poly_add(poly_mul(M[1][0], M[2][1]), poly_mul(M[1][1], M[2][0]), -1.0)
        return poly_add(poly_add(poly_mul(M[0][0], m0), poly_mul(M[0][1], m1), -1.0), poly_mul(M[0][2], m2), 1.0)

    B = [[{0: A_PHI[r, c], 1 << (3 * r + c): 1.0} for c in range(3)] for r in range(3)]
    pdet = det3p(B)

    primal_p = []
    for pc in farkas["primal_constraints"]:
        z, arow, asgn = pc["z"], pc["row"], pc["sign"]
        p = {}
        for c in range(3):
            idx = 3 * arow + c
            if z[c] != 0:
                p[1 << idx] = float(asgn * z[c])
        primal_p.append(p)

    dual_p = []
    for dc in farkas["dual_constraints"]:
        w, sgns = dc["w"], dc["signs"]
        p = poly_add({}, pdet, -PHI)
        for k in range(3):
            Bk = [list(row) for row in B]
            Bk[k] = [{0: float(w[c])} for c in range(3)]
            p = poly_add(p, det3p(Bk), float(sgns[k]))
        dual_p.append(p)

    rows = []
    coord_names = ["(0,0)", "(0,1)", "(0,2)", "(1,0)", "(1,1)", "(1,2)", "(2,0)", "(2,1)", "(2,2)"]
    for fc in farkas["faces"]:
        k, sgn, den = fc["coord"], fc["sign"], fc["denom"]
        H = {}
        for i in range(6):
            if fc["lam_num"][i]:
                H = poly_add(H, primal_p[i], fc["lam_num"][i] / den)
        for j in range(6):
            if fc["mu_num"][j]:
                H = poly_add(H, dual_p[j], fc["mu_num"][j] / den)
        v = [H.get(1 << m, 0.0) for m in range(9)]
        c_lin = -(v[k] * sgn + sum(abs(v[m]) for m in range(9) if m != k))
        m2 = sum(abs(c) for m, c in H.items() if bin(m).count("1") == 2)
        m3 = sum(abs(c) for m, c in H.items() if bin(m).count("1") == 3)
        gap = c_lin - m2 * r0 - m3 * r0 * r0
        if m3 > 1e-12:
            rmax = (-m2 + math.sqrt(m2 * m2 + 4 * m3 * c_lin)) / (2 * m3)
        elif m2 > 1e-12:
            rmax = c_lin / m2
        else:
            rmax = float("inf")
        rows.append({
            "label": f"$\\delta_{{{coord_names[k][1]},{coord_names[k][3]}}}{'+' if sgn>0 else '-'}$",
            "coord": coord_names[k],
            "k": k, "sgn": sgn,
            "c_lin": c_lin, "m2": m2, "m3": m3, "gap": gap, "rmax": rmax,
        })
    rows.sort(key=lambda d: (d["k"], -d["sgn"]))
    return rows


def make_fig2(repo_root: Path, out_dir: Path) -> None:
    rows = eval_farkas_stats(repo_root)
    print("FARKAS_TABLE_JSON:", json.dumps(rows))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 4.5), gridspec_kw={"width_ratios": [1.35, 1.0]})

    r0 = 3.0 / 128.0
    x = np.arange(len(rows))
    c_lin = np.array([r["c_lin"] for r in rows])
    rem = np.array([r["m2"] * r0 + r["m3"] * r0 * r0 for r in rows])
    gap = np.array([r["gap"] for r in rows])
    labels = [r["label"] for r in rows]

    w = 0.65
    ax1.bar(x, gap, width=w, color="#059669", label="Certified margin $c_{\\mathrm{lin}} - M_2 r_0 - M_3 r_0^2 > 0$")
    ax1.bar(x, rem, width=w, bottom=gap, color="#f59e0b", alpha=0.85,
            label="Taylor remainder envelope $M_2 r_0 + M_3 r_0^2$ ($r_0 = 3/128$)")
    ax1.axhline(0.0, color="#111827", linewidth=0.8)
    min_gap = gap.min()
    min_idx = int(np.argmin(gap))
    ax1.annotate(f"Min margin = {min_gap:.4f}\n($r_{{\\max}} = {min(r['rmax'] for r in rows):.5f} > 0.02344$)",
                 xy=(min_idx, min_gap), xytext=(min_idx - 3.6, min_gap + 0.50),
                 arrowprops=dict(arrowstyle="->", color="#991b1b", lw=1.1),
                 fontsize=8.3, fontweight="bold", color="#991b1b",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#fef2f2", ec="#fca5a5"))
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels, rotation=45, ha="right", fontsize=7.6)
    ax1.set_ylim(0.0, 1.24)
    ax1.set_ylabel("Farkas descent budget (exact in $\\mathbb{Q}(\\sqrt{5})$)")
    ax1.set_title("(a) Exact 9D Farkas local-exactness margins across all 18 faces")
    ax1.legend(loc="upper center", frameon=True, framealpha=0.95, edgecolor="#e5e7eb", fontsize=8.2)
    ax1.grid(axis="y", linestyle=":", alpha=0.45)

    # Panel (b): 2D slice of ll(A_phi + delta) - phi over (delta_01, delta_10)
    grid = np.linspace(-0.04, 0.04, 121)
    D01, D10 = np.meshgrid(grid, grid)
    Z = np.zeros_like(D01)
    vecs = np.array([[a, b, c] for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (-1, 0, 1)
                     if (a, b, c) > (-a, -b, -c)], dtype=float)
    for i in range(D01.shape[0]):
        for j in range(D01.shape[1]):
            B = A_PHI.copy()
            B[0, 1] += D01[i, j]
            B[1, 0] += D10[i, j]
            l1p = np.min(np.max(np.abs(vecs @ B.T), axis=1))
            BiT = np.linalg.inv(B).T
            l1d = np.min(np.sum(np.abs(vecs @ BiT.T), axis=1))
            Z[i, j] = l1p * l1d - PHI

    levels = np.linspace(-0.08, 0.0, 17)
    cs = ax2.contourf(D01, D10, np.clip(Z, -0.08, 0.0), levels=levels, cmap="viridis")
    ax2.contour(D01, D10, Z, levels=[-0.06, -0.04, -0.02, -0.01, -0.003], colors="white", linewidths=0.7, alpha=0.8)
    rect = plt.Rectangle((-r0, -r0), 2 * r0, 2 * r0, fill=False, edgecolor="#ef4444",
                         linewidth=2.0, linestyle="--", label="Certified box $\\|\\delta\\|_\\infty \\leq 3/128$")
    ax2.add_patch(rect)
    ax2.scatter([0], [0], color="#ef4444", s=45, marker="*", zorder=6, label="Unique maximum $A_\\varphi$ ($\\mathrm{ll}=\\varphi$)")
    cbar = fig.colorbar(cs, ax=ax2, pad=0.02)
    cbar.set_label("$\\mathrm{ll}(A_\\varphi + \\delta) - \\varphi$")
    ax2.set_xlabel("$\\delta_{0,1}$")
    ax2.set_ylabel("$\\delta_{1,0}$")
    ax2.set_title("(b) Sharp polyhedral cusp around $A_\\varphi$ ($\\delta_{0,1}, \\delta_{1,0}$ slice)")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=8)

    fig.tight_layout()
    fig.savefig(out_dir / "fig2_farkas_local_stability.png", bbox_inches="tight")
    fig.savefig(out_dir / "fig2_farkas_local_stability.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3(out_dir: Path, case_stats: list[dict]) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.6, 4.4), gridspec_kw={"width_ratios": [1.45, 1.0]})

    labels = [c["label"] for c in case_stats]
    y = np.arange(len(labels))
    dom = np.array([c["dom"] for c in case_stats], dtype=float)
    prim = np.array([c["prim"] for c in case_stats], dtype=float)
    det = np.array([c["det"] for c in case_stats], dtype=float)
    dual = np.array([c["dual"] for c in case_stats], dtype=float)
    loc = np.array([c["loc"] for c in case_stats], dtype=float)
    tot = dom + prim + det + dual + loc

    # Plot fractional composition per case, annotated with exact leaf totals
    f_dom = dom / tot * 100.0
    f_prim = prim / tot * 100.0
    f_det = det / tot * 100.0
    f_dual = dual / tot * 100.0
    f_loc = loc / tot * 100.0

    ax1.barh(y, f_dom, color="#94a3b8", label="DOM (domain order)")
    ax1.barh(y, f_prim, left=f_dom, color="#3b82f6", label="PRIM (primal witness)")
    ax1.barh(y, f_det, left=f_dom + f_prim, color="#f59e0b", label="DET (Minkowski det)")
    ax1.barh(y, f_dual, left=f_dom + f_prim + f_det, color="#10b981", label="DUAL (dual witness)")
    ax1.barh(y, f_loc, left=f_dom + f_prim + f_det + f_dual, color="#dc2626", label="LOC ($A_\\varphi$ Farkas ball)")

    for i, c in enumerate(case_stats):
        t_str = f"{int(tot[i]):,}"
        if c["loc"] > 0:
            t_str += f"  (LOC: {c['loc']:,})"
        ax1.text(101.2, i, t_str, va="center", ha="left", fontsize=7.8, color="#111827")

    ax1.set_yticks(y)
    ax1.set_yticklabels(labels, fontsize=8.5)
    ax1.invert_yaxis()
    ax1.set_xlim(0, 145)
    ax1.set_xticks([0, 25, 50, 75, 100])
    ax1.set_xlabel("Share of certified leaves (%)")
    ax1.set_title("(a) Exact $\\mathbb{Z}[\\sqrt{5}]$ pruning composition (9,785,529 total leaves)", pad=28)
    ax1.legend(loc="upper center", bbox_to_anchor=(0.50, 1.13), frameon=True,
               framealpha=0.95, fontsize=7.6, ncol=3)

    # Panel (b): Total leaves on log scale + 48 orbit copies callout
    colors = ["#1d4ed8"] * 5 + ["#0f766e"] * 5
    bars = ax2.barh(y, tot, color=colors, alpha=0.88)
    ax2.set_xscale("log")
    ax2.set_yticks(y)
    ax2.set_yticklabels(labels, fontsize=8.5)
    ax2.invert_yaxis()
    ax2.set_xlim(5e3, 2.5e7)
    ax2.set_xlabel("Certified leaves per case (log scale)")
    ax2.set_title("(b) Mode 1 ($I_V=1$: 9.68M) vs. Mode 2 ($I_V=2$: 110k)")
    ax2.grid(axis="x", linestyle=":", alpha=0.45)

    orbit_counts = [22, 9, 9, 8, 0, 0, 0, 0, 0, 0]
    for i, (t, oc) in enumerate(zip(tot, orbit_counts)):
        tag = f" {oc} copies" if oc > 0 else " 0 copies"
        ax2.text(t * 1.15, i, tag, va="center", ha="left", fontsize=8,
                 color="#991b1b" if oc > 0 else "#475569", fontweight="bold" if oc > 0 else "normal")

    fig.tight_layout()
    fig.savefig(out_dir / "fig3_bnb_pruning_breakdown.png", bbox_inches="tight")
    fig.savefig(out_dir / "fig3_bnb_pruning_breakdown.pdf", bbox_inches="tight")
    plt.close(fig)


def main():
    repo_root = Path(__file__).resolve().parent.parent
    out_dir = repo_root / "figures"
    out_dir.mkdir(exist_ok=True)
    stats_path = repo_root / "certs" / "case_stats.json"
    case_stats = json.loads(stats_path.read_text(encoding="utf-8"))
    make_fig1(out_dir)
    make_fig2(repo_root, out_dir)
    make_fig3(out_dir, case_stats)
    print("Generated all 3 publication figures in figures/")


if __name__ == "__main__":
    main()
