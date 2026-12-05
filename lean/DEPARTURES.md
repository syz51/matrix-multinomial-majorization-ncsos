# Paper-to-Lean Departures Log (`DEPARTURES.md`)

This document records every difference in definitions, quantifiers, hypotheses, or scope between the prose manuscript [`paper/matrix-multinomial-majorization-ncsos.pdf`](../paper/matrix-multinomial-majorization-ncsos.pdf) and the Lean 4 formalization in [`lean/MatrixInequalities/`](MatrixInequalities/). None of these hide unproved claims; every difference is documented transparently for independent auditors.

1. **Trace-orthogonal slice in the $`2 \times 2`$ octic lower bound (`octic_2x2_trace_orth_lower_bound`).**
   - *Lean 4 (`NCSOSWitnesses.lean`):* Certifies `(877/10000) Re tr(A^8) < ‖(A + iB)^4‖_F^2` for all nonzero PSD `A` and Hermitian `B` in `Matrix (Fin 2) (Fin 2) ℂ` satisfying the trace-orthogonality hypotheses `B.trace = 0` and `(A * B).trace = 0` (the exact class containing both the $`2 \times 2`$ rank 1 extremizer and the $`3 \times 3`$ rank 1 tridiagonal witness `octic_3x3_matrix_upper_witness`, which explicitly certifies `B.trace = 0 ∧ (A * B).trace = 0`).
   - *Manuscript:* Theorem 4(iv) explicitly states the Lean-certified $`n = 3 < n = 2`$ separation on the trace-orthogonal class $`\operatorname{tr}(B) = \operatorname{tr}(AB) = 0`$, and Section 5 separately notes our 60-digit FLINT/SymPy cross-check confirming that the unconstrained $`2 \times 2`$ stationary point (`c_4*(2) ≈ 0.0877426888 > 877/10000`) has strictly positive-definite Hessian in the diagonal entries of $`B`$.

2. **Explicit Hermiticity proof arguments for Mathlib `IsHermitian.eigenvalues₀`.**
   - *Manuscript:* Writes $`\lambda_j(e^{A+B})`$, $`\lambda_j(R_k(A, B))`$, and $`\lambda_j(S^2 - 2P)`$ implicitly using the fact that these matrices are Hermitian.
   - *Lean 4 (`ExpMajorizationChain.lean`, `ZhangConj55.lean`, `SchattenParallelogram.lean`):* Mathlib's sorted eigenvalue function `Matrix.IsHermitian.eigenvalues₀` takes an explicit `IsHermitian` proof argument (`hAB`, `hMid`, `hRe`, `hH`, `hR`, `hSub`, `hMir`, `hS2`). The formalization also proves all corresponding Hermiticity lemmas (`matrixExp_isHermitian`, `symmBinomialOpC_isHermitian`, etc.) and exercises them in concrete non-vacuity `example` witnesses.

3. **Zero-indexed `Fin d` vs. one-indexed $`1, \dots, d`$.**
   - *Manuscript:* Indexes sorted eigenvalues and singular values from $`1`$ to $`d`$ ($`\lambda_1 \ge \dots \ge \lambda_d`$).
   - *Lean 4:* Indexes `eigenvalues₀` and `matrixSingularValue` from `0` to `d - 1` via `Fin d` (e.g., top eigenvalue is `eigenvalues₀ 0`, operator norm is `matrixSingularValue M 0`).

4. **Finite-dimensional Schatten $`S_p`$ bridge via `LibOp`.**
   - *Manuscript:* Defines $`\lVert M \rVert_{S_p} = (\sum_{j=1}^n s_j(M)^p)^{1/p}`$ directly on `Matrix n n ℂ`.
   - *Lean 4 (`LibF/MatrixSchatten.lean`):* Defines `matrixSingularValue M k` via the compact-operator singular value of the induced continuous linear map `matToCLM M : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n` and proves exact identification `matrixSingularValue_eq_eigenvalues₀_of_posSemidef` for PSD matrices and `matrixSchattenNorm_rpow_diagonal` for diagonal matrices.

5. **Matrix exponential via `NormedSpace.exp` (`matrixExp`).**
   - *Lean 4 (`LibF/MatrixExpLieTrotter.lean`):* Defines `matrixExp A := clmToMat (NormedSpace.exp (matToCLM A))` using Mathlib's Banach-algebra exponential series on `EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)`, proved Hermitian (`matrixExp_isHermitian`) and positive semidefinite (`matrixExp_posSemidef`) for Hermitian `A`, and satisfying the Lie–Trotter product limit (`tendsto_lie_trotter`).

6. **Indefinite $`U_4`$ trace positivity vs. exact rational value.**
   - *Lean 4 (`NCSOSWitnesses.lean`):* `octic_indefinite_U4_witness` certifies `0 < ((A4 * A4).trace).re` (proved via `(A^4)_{0,0} = 21/16`), which suffices to refute any positive constant $`c_4 > 0`$ without $`A \succeq 0`$.
   - *Manuscript & `scripts/verify_flint.py`:* Theorem 4(iv) and Section 5 state the Lean-certified positivity $`\operatorname{Re}\operatorname{tr}(A^8) > 0`$ and additionally report the exact rational value $`\operatorname{Re}\operatorname{tr}(A^8) = 1641/64`$ verified symbolically in `scripts/verify_flint.py`.

7. **Inline proof-level lemmas vs. standalone comparator declarations.**
   - Lemma 6 (block-cancellation and spectral-mirror projection bound) is proved inside `LibF/HermitianSandwich.lean` (`block_trace_cancel_step2` + `hermitian_sandwich_kyFan_le`) and transitively verified by all five kernels via `hermitian_sandwich_kyFan_le`. Similarly, the POVM properties `mgonMatrix_posSemidef` and `sum_mgonMatrix_eq_one` live in `PlanarMgonTrig.lean` and are transitively verified inside `SolutionMultinomial`.

8. **Background remarks and numerical benchmarks not formalized in Lean 4.**
   - All 48 comparator-checked declarations covering Theorems 1–4, Propositions 5 and 7, and Lemmas 6 and 8 are 100% formalized and 5-kernel verified in Lean 4.
   - Only contextual decimal approximations (`1 - 3/π^2 ≈ 0.696036449`, `c_3^* ≈ 0.4838487670`, `0.968%` unsplit gap, `c_4^*(2) ≈ 0.0877426888`, `0.0985%` octic gap vs. the explicit `3 × 3` witness), the exact $`U_4`$ trace `1641/64`, and the unconstrained $`2 \times 2`$ Hessian check in Section 5 come from `scripts/verify_flint.py` (60-digit FLINT/Arb + exact SymPy) rather than Lean 4.
