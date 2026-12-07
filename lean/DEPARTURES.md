# Paper-to-Lean Representation Notes (`DEPARTURES.md`)

**Zero mathematical gaps.** Every numbered theorem, proposition, and lemma in [`paper/matrix-multinomial-majorization-ncsos.pdf`](../paper/matrix-multinomial-majorization-ncsos.pdf) — including all POVM conditions for every $`m \ge 3`$, standalone Lemma 6, all Hermiticity conclusions (`∃ hH hR, ...` with zero redundant hypotheses), exact zero-slack shifted-quartic LHS/RHS saturation, the formal weak-duality impossibility `c ≤ 23/48` for unsplit degree 6 NC-SOS, the completely unconstrained $`2 \times 2`$ octic lower bound (`octic_2x2_lower_bound`, zero trace-orthogonality assumptions), and the exact rational trace `1641/64` of $`U_4`$ — is formally verified in Lean 4 across all **50 comparator-checked theorems** and **five independent kernels in three languages**.

This log records only the standard Lean 4 / Mathlib representational conventions and prose decimal illustrations:

1. **Zero-indexed `Fin d` vs. one-indexed $`1, \dots, d`$.**
   - *Manuscript:* Indexes sorted eigenvalues and singular values from $`1`$ to $`d`$ ($`\lambda_1 \ge \dots \ge \lambda_d`$).
   - *Lean 4:* Indexes Mathlib `IsHermitian.eigenvalues₀` and `matrixSingularValue` from `0` to `d - 1` via `Fin d` (e.g., top eigenvalue is `eigenvalues₀ 0`, operator norm is `matrixSingularValue M 0`).

2. **Finite-dimensional Schatten $`S_p`$ and Ky Fan norms via `EuclideanSpace` continuous linear maps.**
   - *Manuscript:* Defines $`\lVert M \rVert_{(k)} = \sum_{j=1}^k s_j(M)`$ and $`\lVert M \rVert_{S_p} = (\sum_{j=1}^n s_j(M)^p)^{1/p}`$ directly on `Matrix n n ℂ`.
   - *Lean 4 (`LibF/MatrixSchatten.lean`, `LibF/KyFanDominance.lean`):* Defines `matrixSingularValue M k` via the compact-operator singular value of `matToCLM M : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n`, and proves exact equivalence `matrixSingularValue_eq_eigenvalues₀_of_posSemidef` for PSD matrices and `matrixSchattenNorm_rpow_diagonal` for diagonal matrices.

3. **Matrix exponential via Mathlib `NormedSpace.exp` (`matrixExp`).**
   - *Lean 4 (`LibF/MatrixExpLieTrotter.lean`):* Defines `matrixExp A := clmToMat (NormedSpace.exp (matToCLM A))` using Mathlib's Banach-algebra exponential series on `EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)`, proved Hermitian (`matrixExp_isHermitian`), PSD (`matrixExp_posSemidef`), and satisfying the Lie–Trotter product limit (`tendsto_lie_trotter`).

4. **Symmetry-adapted real basis in `sextic_unsplit_23_48_sos_impossibility`.**
   - *Manuscript:* States that no unsplit degree-6 NC-SOS in `(A, B)` (with $`A = R^2 \succeq 0`$ and unconstrained Hermitian $`B`$) over the four symmetry-adapted monomial bases `(A^3, AB^2, BAB, B^2A)`, `(A^2B, ABA, BA^2, B^3)`, `(RA^2R, RB^2R)`, `(RABR, RBAR)` can certify $`c > 23/48`$.
   - *Lean 4 (`StatementNCSOS.lean`):* Formalizes weak duality directly over arbitrary finite lists `(vs, us, ws, zs)` of real coefficient tuples matching the 8 cyclic degree-6 word equations in those four symmetry-adapted real bases. The standard reduction of an arbitrary complex-coefficient tracial degree-6 NC-SOS in `(R, B)` to these four real symmetry-adapted blocks (via real-part projection and $`B \mapsto -B`$/reversal parity) is explained in prose rather than formalized inside the free $*$-algebra.

5. **Contextual decimal approximations in prose.**
   - All 50 comparator-checked theorems (Theorems 1–4, Propositions 5, 8, and 9, Lemmas 6, 7, and 10) and 5 raw-Mathlib headline corollaries (`Headline.lean`) are 100% formally verified in Lean 4 with exact rational/algebraic bounds.
   - Contextual floating-point and empirical illustrations in prose (`1 - 3/π^2 ≈ 0.696036449`, `c_3^* ≈ 0.4838487670`, `0.968%` unsplit gap, `c_4^*(2) ≈ 0.0877426888`, `0.0985%` octic gap vs. the explicit `3 × 3` witness, `0.007538` / `8.5%` decic `3 × 3` upper witness gap, decimal eigenvalues `8.565281 < 11.353708` in Theorem 3(ii), the `k = 5, 6, 7` positive weak-majorization partial-sum margins on the `3 × 3` SPD pair of Theorem 3(iii), and the `~18–19%` random `3 × 3` empirical failure rate alongside the exact `3 × 3` positive-trace counterexample) are independently cross-checked to 60 digits (and exact SymPy arithmetic) in [`scripts/verify_flint.py`](../scripts/verify_flint.py).
