/-
Unified barrel for `LibF` (`matrix-inequalities`):
Finite-Dimensional Schatten `S_p`, Ky Fan Weak Log-Majorization, Horn/Weyl Multiplicative
Majorization, McCarthy–Clarkson Inequalities, Lie–Trotter & Golden–Thompson Bounds,

Module architecture (all `<= 700` lines, zero `sorry`/axioms, targeted Mathlib imports):
1. `MatrixOperatorBridge` — `Matrix m n ℂ ↔ EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m`,
   unitary/adjoint/trace/HS bridge & finite-dim eigenbasis singular-value correspondence.
2. `MatrixSchatten` — exact finite-sum `matrixSchattenNorm`, unitary/adjoint invariance,
   even-power identity, block-diagonal additivity, triangle, Hölder, Rotfel'd.
3. `KyFanDominance` — Karamata convex-increasing majorization, Fan Dominance Principle,
   and Hermitian Ky Fan trace maximum principle.
4. `HornLogMajorization` — compound matrix operator norm `‖C_k(A)‖_op = ∏_{j<k} σ_j(A)`,
   Horn multiplicative weak log-majorization, and Weyl–Horn `S_p` multiplicative bounds.
5. `ClarksonInterpolation` — Hilbert–Schmidt parallelogram, sharp `S_q` dual witness,
   and Boas/Riesz–Thorin holomorphic interpolation pairing bound (`1 < p < 2`).
6. `McCarthyClarkson` — all strong & weak McCarthy–Clarkson `S_p` inequalities for
   both `1 < p ≤ 2` and `2 ≤ p < ∞`, including the midpoint form.
7. `MatrixExpLieTrotter` — matrix exponential, spectral decomposition, and operator-norm/trace
   Lie–Trotter product formula.
8. `GoldenThompson` — dyadic Schatten-Hölder trace power bound, Golden–Thompson inequality
   `Re tr(e^{A+B}) ≤ Re tr(e^A e^B)`, and trace-exponential Loewner monotonicity.
9. `CourantFischerMirror` — finite-dim Courant–Fischer min-max & Theorem 1 entrywise
   spectral mirror bound `λ_j(2 P - S²) ≤ λ_j(S²)`.
10. `DouglasFactorization` — singular-kernel Douglas factorization (`R² = S`, `R T R = H`)
    and orthogonal-projection block trace cancellation .
11. `HermitianSandwich` — Theorem 2 universal Ky Fan weak majorization
    `F_k(S² - 2 H²) ≤ F_k(S²)` and all-`S_p` (`p ≥ 1`) sandwich bound.
12. `SchattenP6Discharge` — Theorem 3 all-`S_p` contraction parallelogram laws
    (`2 ≤ p < ∞` & `1 < p ≤ 2`) and unconditional pure-Mathlib constructor
    for every `d : ℕ`.
-/
import MatrixInequalities.LibF.ClarksonInterpolation
import MatrixInequalities.LibF.CourantFischerMirror
import MatrixInequalities.LibF.DouglasFactorization
import MatrixInequalities.LibF.GoldenThompson
import MatrixInequalities.LibF.HermitianSandwich
import MatrixInequalities.LibF.HornLogMajorization
import MatrixInequalities.LibF.KyFanDominance
import MatrixInequalities.LibF.MatrixExpLieTrotter
import MatrixInequalities.LibF.MatrixOperatorBridge
import MatrixInequalities.LibF.MatrixSchatten
import MatrixInequalities.LibF.McCarthyClarkson
import MatrixInequalities.LibF.SchattenParallelogramBridge

set_option autoImplicit false

namespace MatrixInequalities.LibF

open Matrix
open scoped Matrix ComplexOrder

/-- Master barrel non-vacuity witness: exercises non-commuting `2×2` Horn weak log-majorization,
McCarthy–Clarkson (`p = 3` and `p = 3/2`), Golden–Thompson, and full  discharge of
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    A * B ≠ B * A ∧
      (∏ j : Fin 2, matrixSingularValue (A * B) j.1) ≤
        (∏ j : Fin 2, matrixSingularValue A j.1) * (∏ j : Fin 2, matrixSingularValue B j.1) ∧
      matrixSchattenNorm 3 (A + B) ^ (3 : ℝ) + matrixSchattenNorm 3 (A - B) ^ (3 : ℝ) ≤
        4 * (matrixSchattenNorm 3 A ^ (3 : ℝ) + matrixSchattenNorm 3 B ^ (3 : ℝ)) ∧
      matrixSchattenNorm (3 / 2) (A + B) ^ (3 : ℝ) + matrixSchattenNorm (3 / 2) (A - B) ^ (3 : ℝ) ≤
        2 * (matrixSchattenNorm (3 / 2) A ^ (3 / 2 : ℝ) +
          matrixSchattenNorm (3 / 2) B ^ (3 / 2 : ℝ)) ^ (2 : ℝ) ∧
      ((matrixExp (A + B)).trace).re ≤ ((matrixExp A * matrixExp B).trace).re := by
  intro A B
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply]
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.conjTranspose_apply]
  have hAB_ne : A * B ≠ B * A := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hhorn := horn_prod_singularValue_mul_le (k := 2) (by decide : 2 ≤ 2) A B
  have hmc3 := mccarthy_clarkson_weak_upper_ge_two (p := 3) (by norm_num) A B
  have hpow3 : (2 : ℝ) ^ ((3 : ℝ) - 1) = 4 := by norm_num
  rw [hpow3] at hmc3
  have hmc32 := mccarthy_clarkson_strong_le_two (p := 3 / 2) (q := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) A B
  have hpow32 : (3 : ℝ) / (3 / 2 : ℝ) = 2 := by norm_num
  rw [hpow32] at hmc32
  exact ⟨hAB_ne, hhorn, hmc3, hmc32, golden_thompson_trace_exp_le hA hB⟩

end MatrixInequalities.LibF
