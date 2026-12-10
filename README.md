# Exact 3D Cube–Octahedron Polar Transference Constant (`ll(C_3) = φ`)

[![CI](https://github.com/lluiseriksson/cube-octahedron-exact-transference/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/cube-octahedron-exact-transference/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete elementary proof, global uniqueness, zero-float $\mathbb{Z}[\sqrt{5}]$ certificate archive, and standalone `Init`-only Lean 4.36.0 formalization of the exact 3D $\ell_\infty / \ell_1$ polar transference (Bergé–Martinet) constant:

$$\mathrm{ll}(C_3) \;=\; \mathrm{ll}(O_3) \;=\; \sup_{\Lambda \subset \mathbb{R}^3} \lambda_1(C_3, \Lambda)\,\lambda_1(O_3, \Lambda^*) \;=\; \varphi \;=\; \frac{1 + \sqrt{5}}{2} \;\approx\; 1.618033988749895,$$

attained **uniquely** (up to positive scaling and signed coordinate permutations in $O_h$) by the **Golden-Ratio Lattice** $\Lambda_\varphi = A_\varphi \mathbb{Z}^3$:

$$A_\varphi \;=\; \begin{pmatrix} 1 & -\varphi^{-1} & -1 \\ \varphi^{-1} & 1 & \varphi^{-2} \\ 0 & -\varphi^{-2} & \varphi^{-1} \end{pmatrix}, \qquad \det(A_\varphi) \;=\; \sqrt{5} - 1 \;=\; 2\varphi^{-1},$$

with 12 primal contacts on $\partial C_3$ and 12 dual contacts on $\partial(\varphi O_3)$, together with the 2D Silver-Ratio companion $\mathrm{ll}(C_2) = (1+\sqrt{2})/2$ and the sharpest known lower bound $\mathrm{ll}(3) \ge \varphi$ for general 3D polar transference.

## Verification Architecture (4 Independent Layers)

| Layer | File | What It Certifies | Runtime |
|---|---|---|---|
| **1. Lean 4.36.0 (`Init`-only)** | [`lean/CubeTransferenceExact.lean`](lean/CubeTransferenceExact.lean), [`lean/AuditAxioms.lean`](lean/AuditAxioms.lean) | 24 core theorems (48 total with 6 symbolic dual polys + 18 individual 9D Farkas faces): 2D/3D witnesses + infinite-domain box reductions, Minkowski 3D index dichotomy, Bell-5 exhaustiveness, all 5 residual sign normalizations, `PRIM` linear independence, general $n$D multilinear & separately-concave corner soundness, all 48 $O_h \times \mathrm{GL}_3(\mathbb{Z})$ orbit maps, and all 18 unscaled 9D Farkas certificates on $\|\delta\|_\infty \le 3/128$. **0 `sorryAx`, 0 `native_decide`, 0 warnings.** | ~125 s |
| **2. Zero-Float C11 Verifier** | [`src/verify_exact_c99.c`](src/verify_exact_c99.c) + [`src/exact_z5_check.h`](src/exact_z5_check.h) | Replays 100% of all **9,785,529 leaves** across all 10 exhaustive dyadic trees (`Mode 1` $I_V=1$ and `Mode 2` $I_V=2$ × Bell-5 patterns `pat = 0..4`, `max_shift = 16 <= 18`) in exact `__int128` $\mathbb{Z}[\sqrt{5}]$ arithmetic (`-std=c11 -Wall -Wextra -Werror`, zero `float`/`double`/`math.h`). | ~18 s |
| **3. Arbitrary-Precision Lean 4 Verifier** | [`lean/VerifyCerts.lean`](lean/VerifyCerts.lean) | Completely independent Lean 4 executable (zero shared code with C11, arbitrary-precision `Int` with zero 128-bit overflow assumption) independently replaying 100% of all **9,785,529 leaves** across all 10 trees. | ~12 min (4 cores) |
| **4. Pure-Python Zero-Float Verifier** | [`src/verify_zero_float.py`](src/verify_zero_float.py) | Runs under `python3 -W error`: AST & C11 zero-float self-audit, exact $\mathbb{Q}(\sqrt{2})$ / $\mathbb{Q}(\sqrt{5})$ witness proofs, exact 18-face 9D Farkas polynomial check, 48 orbit maps, and arbitrary-precision `int` replay of all 5 Mode-2 trees (109,586 leaves). | ~25 s |
| **5. Adversarial `pytest` Suite** | [`tests/test_cube_transference.py`](tests/test_cube_transference.py) | 9/9 tests under `pytest -v -W error`: proves $A_\varphi$ survives all non-`LOC` pruners (`DOM`/`DET`/`PRIM`/`DUAL`), strictly rejects 4 adversarial certificate mutations, checks SHA-256 manifest integrity, and replays `m2_p4.cert` in pure Python. | ~4.7 s |

## Quick Reproduction

```bash
# 1. Unpack the 3.49 MB exact dyadic certificate archive (SHA-256 in certs/MANIFEST.json)
make unpack

# 2. Build and run the zero-float C11 __int128 verifier on all 9,785,529 leaves
make verify-c11

# 3. Run the adversarial zero-float pytest suite (9/9 tests)
make test

# 4. Build and audit the standalone Init-only Lean 4.36.0 formalization
make verify-lean
```

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`: Full 14-page manuscript (zero warnings, zero overfull boxes).
- `figures/`: 300-DPI publication figures (`fig1_golden_lattice_geometry`, `fig2_farkas_local_stability`, `fig3_bnb_pruning_breakdown`).
- `certs/all_10_exact_certs.tar.xz`: Compressed 3.49 MB archive of all 10 exact dyadic proof trees (`m1_p0.cert`..`m2_p4.cert`, 9,785,529 leaves total).
- `certs/farkas_18_faces_9d.json`: Exact rational (denominator 1024) 18-face 9D Farkas local-uniqueness certificates on $\|\delta\|_\infty \le 3/128$.
- `certs/canonical_copies.json`, `certs/MANIFEST.json`: All 48 $O_h \times \mathrm{GL}_3(\mathbb{Z})$ orbit maps and SHA-256 digests.
- `src/`: Standalone zero-float C11 verifier, certificate emitter, exact $\mathbb{Z}[\sqrt{5}]$ headers, pure-Python verifier, Lean exporter, and figure generator.
- `lean/`: Standalone `Init`-only Lean 4.36.0 formalization and axiom audit.
- `tests/`: Adversarial `pytest` suite.

## License

Released under the [MIT License](LICENSE). Author: Lluís Eriksson (ORCID: [0009-0006-7452-2409](https://orcid.org/0009-0006-7452-2409)).
