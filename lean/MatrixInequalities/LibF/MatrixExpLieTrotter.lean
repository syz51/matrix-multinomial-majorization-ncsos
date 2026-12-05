/-
Foundations of `LibF` (`matrix-inequalities`):
Matrix Exponential, Spectral Decomposition & Lie–Trotter Product Formula.

Builds directly atop `MatrixSchatten` and Mathlib's Banach-algebra exponential `NormedSpace.exp`:
1. `matrixExp A := clmToMat (NormedSpace.exp (matToCLM A))` with `matrixExp_zero`,
   `matrixExp_add_of_commute`, `matrixExp_nsmul`, `matrixExp_unitary_conj`,
   `matrixExp_diagonal`, `matrixExp_spectral_theorem`, `matrixExp_isHermitian`,
   `matrixExp_posSemidef`, and exact spectral trace
   `(matrixExp A).trace = ∑ i, exp (λ_i(A))`.
2. **Lie–Trotter Product Formula (`tendsto_lie_trotter`, `tendsto_trace_lie_trotter`):**
   `(e^{A/m} e^{B/m})^m → e^{A+B}` in operator norm and trace for ALL `A, B : Matrix n n ℂ`.
-/
import MatrixInequalities.LibF.MatrixSchatten
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential

set_option autoImplicit false

namespace MatrixInequalities.LibF

open ContinuousLinearMap InnerProductSpace Matrix Filter Topology
open MatrixInequalities.LibOp
open scoped Matrix BigOperators InnerProduct ComplexOrder

section MatrixExpCore

variable {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable local instance normedAlgebraRatCLM :
    NormedAlgebra ℚ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  NormedAlgebra.restrictScalars ℚ ℂ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)

/-- Matrix exponential `e^A` on `Matrix n n ℂ`, defined via the Banach-algebra exponential
`NormedSpace.exp` on `EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n`. -/
noncomputable def matrixExp (A : Matrix n n ℂ) : Matrix n n ℂ :=
  clmToMat (NormedSpace.exp (matToCLM A))

@[simp]
theorem matToCLM_matrixExp (A : Matrix n n ℂ) :
    matToCLM (matrixExp A) = NormedSpace.exp (matToCLM A) :=
  matToCLM_clmToMat _

@[simp]
theorem matrixExp_zero : matrixExp (0 : Matrix n n ℂ) = 1 := by
  apply matToCLM_injective
  rw [matToCLM_matrixExp, matToCLM_zero, NormedSpace.exp_zero, matToCLM_one]
  rfl

theorem matrixExp_add_of_commute {A B : Matrix n n ℂ} (h : Commute A B) :
    matrixExp (A + B) = matrixExp A * matrixExp B := by
  apply matToCLM_injective
  have hclm : Commute (matToCLM A) (matToCLM B) := by
    change matToCLM A ∘L matToCLM B = matToCLM B ∘L matToCLM A
    rw [← matToCLM_mul, ← matToCLM_mul, h.eq]
  rw [matToCLM_matrixExp, matToCLM_add, NormedSpace.exp_add_of_commute hclm, matToCLM_mul,
    matToCLM_matrixExp, matToCLM_matrixExp]
  rfl

theorem matrixExp_nsmul (k : ℕ) (A : Matrix n n ℂ) :
    matrixExp ((k : ℂ) • A) = (matrixExp A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : (((k + 1 : ℕ) : ℂ) • A) = (k : ℂ) • A + A := by
      push_cast; rw [add_smul, one_smul]
    have hcomm : Commute ((k : ℂ) • A) A := by
      show ((k : ℂ) • A) * A = A * ((k : ℂ) • A)
      rw [Matrix.smul_mul, Matrix.mul_smul]
    rw [hadd, matrixExp_add_of_commute hcomm, ih, pow_succ]

/-- Unitary conjugation commutes with `matrixExp`: `e^{U A Uᴴ} = U e^A Uᴴ`. -/
theorem matrixExp_unitary_conj (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    matrixExp ((U : Matrix n n ℂ) * A * star (U : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * matrixExp A * star (U : Matrix n n ℂ) := by
  apply matToCLM_injective
  let Uc : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := matToCLM (U : Matrix n n ℂ)
  let Usc : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := matToCLM (star (U : Matrix n n ℂ))
  have hU_mul : Uc * Usc = 1 := by
    change matToCLM (U : Matrix n n ℂ) ∘L matToCLM (star (U : Matrix n n ℂ)) =
      ContinuousLinearMap.id ℂ _
    rw [← matToCLM_mul, Unitary.mul_star_self_of_mem U.2, matToCLM_one]
  have hU_mul' : Usc * Uc = 1 := by
    change matToCLM (star (U : Matrix n n ℂ)) ∘L matToCLM (U : Matrix n n ℂ) =
      ContinuousLinearMap.id ℂ _
    rw [← matToCLM_mul, Unitary.star_mul_self_of_mem U.2, matToCLM_one]
  let u : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)ˣ := ⟨Uc, Usc, hU_mul, hU_mul'⟩
  have hconj : matToCLM ((U : Matrix n n ℂ) * A * star (U : Matrix n n ℂ)) =
      (u : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) * matToCLM A * ↑u⁻¹ := by
    rw [matToCLM_mul, matToCLM_mul]; rfl
  rw [matToCLM_matrixExp, hconj, NormedSpace.exp_units_conj, matToCLM_mul, matToCLM_mul,
    matToCLM_matrixExp]
  rfl

/-- Matrix exponential of a diagonal matrix is entrywise `Complex.exp`. -/
theorem matrixExp_diagonal (d : n → ℂ) :
    matrixExp (Matrix.diagonal d) = Matrix.diagonal (fun i => Complex.exp (d i)) := by
  apply matToCLM_injective
  rw [matToCLM_matrixExp]
  ext x i
  have hpow : ∀ k : ℕ, ((matToCLM (Matrix.diagonal d) ^ k) x).ofLp i = d i ^ k * x.ofLp i := by
    intro k
    rw [← matToCLM_pow, Matrix.diagonal_pow, matToCLM_apply, Matrix.mulVec_diagonal]
    simp
  have hsum : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • (matToCLM (Matrix.diagonal d) ^ k)))
      (NormedSpace.exp (matToCLM (Matrix.diagonal d))) :=
    NormedSpace.exp_series_hasSum_exp' (matToCLM (Matrix.diagonal d))
  let L : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →L[ℂ] ℂ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℂ _ x)
  have hcoord : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * (d i ^ k * x.ofLp i))
      ((NormedSpace.exp (matToCLM (Matrix.diagonal d)) x).ofLp i) := by
    have hmap : HasSum (fun k : ℕ => L ((k.factorial : ℂ)⁻¹ • (matToCLM (Matrix.diagonal d) ^ k)))
        (L (NormedSpace.exp (matToCLM (Matrix.diagonal d)))) :=
      hsum.map L.toLinearMap.toAddMonoidHom L.continuous
    refine hmap.congr_fun fun k => ?_
    change _ = (((k.factorial : ℂ)⁻¹ • (matToCLM (Matrix.diagonal d) ^ k)) x).ofLp i
    simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, hpow k]
  have hexp_sum : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * (d i ^ k * x.ofLp i))
      (Complex.exp (d i) * x.ofLp i) := by
    have h1 := (NormedSpace.expSeries_div_hasSum_exp (d i)).mul_right (x.ofLp i)
    rw [← Complex.exp_eq_exp_ℂ] at h1
    refine h1.congr_fun fun k => ?_
    simp [div_eq_inv_mul, mul_assoc]
  rw [hcoord.unique hexp_sum, matToCLM_apply, Matrix.mulVec_diagonal]

/-- Spectral decomposition of `matrixExp A` for Hermitian `A`. -/
theorem matrixExp_spectral_theorem {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    matrixExp A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (Real.exp (hA.eigenvalues i) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  have hspec : A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  conv_lhs => rw [hspec]
  rw [matrixExp_unitary_conj, matrixExp_diagonal]
  congr 2; ext i; simp [Complex.ofReal_exp]

/-- The exponential of a Hermitian matrix is Hermitian. -/
theorem matrixExp_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (matrixExp A).IsHermitian := by
  rw [matrixExp_spectral_theorem hA, Matrix.IsHermitian, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose]
  have hd : star (fun i : n => (Real.exp (hA.eigenvalues i) : ℂ)) =
      (fun i : n => (Real.exp (hA.eigenvalues i) : ℂ)) := by
    funext i; simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [hd, Matrix.mul_assoc]

/-- The exponential of a Hermitian matrix is positive semidefinite. -/
theorem matrixExp_posSemidef {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (matrixExp A).PosSemidef := by
  rw [matrixExp_spectral_theorem hA]
  set U := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hD : (Matrix.diagonal (fun i : n => (Real.exp (hA.eigenvalues i) : ℂ))).PosSemidef := by
    have hfac : Matrix.diagonal (fun i : n => (Real.exp (hA.eigenvalues i) : ℂ)) =
        (Matrix.diagonal (fun i : n => (Real.exp (hA.eigenvalues i / 2) : ℂ)))ᴴ *
          Matrix.diagonal (fun i : n => (Real.exp (hA.eigenvalues i / 2) : ℂ)) := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← Real.exp_add, add_halves]
    rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hrew : U * Matrix.diagonal (fun i => (Real.exp (hA.eigenvalues i) : ℂ)) * star U =
      (star U)ᴴ * Matrix.diagonal (fun i => (Real.exp (hA.eigenvalues i) : ℂ)) * star U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [hrew]; exact hD.conjTranspose_mul_mul_same (star U)

/-- Exact spectral trace formula for `e^A` (`A` Hermitian): `tr(e^A) = ∑ i, exp (λ_i(A))`. -/
theorem trace_matrixExp_eq_sum_exp_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (matrixExp A).trace = ∑ i : n, (Real.exp (hA.eigenvalues i) : ℂ) := by
  rw [matrixExp_spectral_theorem hA, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, Matrix.one_mul, Matrix.trace_diagonal]

theorem re_trace_matrixExp_eq_sum_exp_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ((matrixExp A).trace).re = ∑ i : n, Real.exp (hA.eigenvalues i) := by
  rw [trace_matrixExp_eq_sum_exp_eigenvalues hA, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

end MatrixExpCore

/-! ## Lie–Trotter Product Formula -/

section LieTrotter

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma pow_sub_pow_eq_sum {R : Type*} [Ring R] (S T : R) (m : ℕ) :
    S ^ m - T ^ m = ∑ j ∈ Finset.range m, S ^ j * (S - T) * T ^ (m - 1 - j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : S ^ (m + 1) - T ^ (m + 1) = (S ^ m - T ^ m) * T + S ^ m * (S - T) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub]; abel
    rw [hsplit, ih, Finset.sum_mul, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hexp : m - j = (m - 1 - j) + 1 := by omega
      simp only [Nat.add_sub_cancel, hexp, pow_succ, mul_assoc]
    · simp

private lemma norm_exp_le_exp_norm_clm {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (h1 : ‖(1 : A)‖ ≤ 1) (W : A) :
    ‖NormedSpace.exp W‖ ≤ Real.exp ‖W‖ := by
  have hsum : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • W ^ k)) (NormedSpace.exp W) :=
    NormedSpace.exp_series_hasSum_exp' W
  have hterm : ∀ k : ℕ, ‖((k.factorial : ℂ)⁻¹ • W ^ k)‖ ≤ ‖W‖ ^ k / (k.factorial : ℝ) := fun k => by
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using h1
    · exact norm_pow_le' W hk
  have hrhs_sum : HasSum (fun k : ℕ => ‖W‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖W‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖W‖
  have hnorm_sum : Summable (fun k : ℕ => ‖((k.factorial : ℂ)⁻¹ • W ^ k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hrhs_sum.summable
  rw [← hsum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((hnorm_sum.tsum_le_tsum hterm hrhs_sum.summable).trans_eq hrhs_sum.tsum_eq)

private lemma norm_exp_sub_one_sub_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (W : A) :
    ‖NormedSpace.exp W - 1 - W‖ ≤ ‖W‖ ^ 2 * Real.exp ‖W‖ := by
  have hsum : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • W ^ k)) (NormedSpace.exp W) :=
    NormedSpace.exp_series_hasSum_exp' W
  have h01 : NormedSpace.exp W - 1 - W =
      ∑' k : ℕ, ((k + 2).factorial : ℂ)⁻¹ • W ^ (k + 2) := by
    have hshift := (hasSum_nat_add_iff' 2).mpr hsum
    have hhead : ∑ i ∈ Finset.range 2, (i.factorial : ℂ)⁻¹ • W ^ i = 1 + W := by
      simp [Finset.sum_range_succ]
    have hsub : NormedSpace.exp W - (1 + W) =
        ∑' k : ℕ, ((k + 2).factorial : ℂ)⁻¹ • W ^ (k + 2) := by
      rw [← hhead]; exact hshift.tsum_eq.symm
    have hrew : NormedSpace.exp W - 1 - W = NormedSpace.exp W - (1 + W) := by abel
    rw [hrew, hsub]
  rw [h01]
  have hterm : ∀ k : ℕ, ‖((k + 2).factorial : ℂ)⁻¹ • W ^ (k + 2)‖ ≤
      ‖W‖ ^ 2 * (‖W‖ ^ k / (k.factorial : ℝ)) := fun k => by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hpow : ‖W ^ (k + 2)‖ ≤ ‖W‖ ^ 2 * ‖W‖ ^ k := by
      calc ‖W ^ (k + 2)‖ ≤ ‖W‖ ^ (k + 2) := norm_pow_le' W (by omega)
        _ = ‖W‖ ^ 2 * ‖W‖ ^ k := by rw [pow_add, mul_comm]
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
    have hinv : (((k + 2).factorial : ℝ))⁻¹ ≤ ((k.factorial : ℝ))⁻¹ := inv_anti₀ (by positivity) hfac
    calc (((k + 2).factorial : ℝ))⁻¹ * ‖W ^ (k + 2)‖
        ≤ ((k.factorial : ℝ))⁻¹ * (‖W‖ ^ 2 * ‖W‖ ^ k) :=
          mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
      _ = ‖W‖ ^ 2 * (‖W‖ ^ k / (k.factorial : ℝ)) := by ring
  have hrhs_sum : HasSum (fun k : ℕ => ‖W‖ ^ 2 * (‖W‖ ^ k / (k.factorial : ℝ)))
      (‖W‖ ^ 2 * Real.exp ‖W‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖W‖).mul_left (‖W‖ ^ 2)
  have hnorm_sum : Summable (fun k : ℕ => ‖((k + 2).factorial : ℂ)⁻¹ • W ^ (k + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hrhs_sum.summable
  calc ‖∑' k : ℕ, ((k + 2).factorial : ℂ)⁻¹ • W ^ (k + 2)‖
      ≤ ∑' k : ℕ, ‖((k + 2).factorial : ℂ)⁻¹ • W ^ (k + 2)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, ‖W‖ ^ 2 * (‖W‖ ^ k / (k.factorial : ℝ)) :=
        hnorm_sum.tsum_le_tsum hterm hrhs_sum.summable
    _ = ‖W‖ ^ 2 * Real.exp ‖W‖ := hrhs_sum.tsum_eq

private lemma norm_exp_mul_exp_sub_exp_add_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (U V : A) (hUV : ‖U‖ + ‖V‖ ≤ 1) :
    ‖NormedSpace.exp U * NormedSpace.exp V - NormedSpace.exp (U + V)‖ ≤
      16 * (‖U‖ + ‖V‖) ^ 2 := by
  set RU := NormedSpace.exp U - 1 - U
  set RV := NormedSpace.exp V - 1 - V
  set RUV := NormedSpace.exp (U + V) - 1 - (U + V)
  have hU_eq : NormedSpace.exp U = 1 + U + RU := by dsimp only [RU]; abel
  have hV_eq : NormedSpace.exp V = 1 + V + RV := by dsimp only [RV]; abel
  have hUV_eq : NormedSpace.exp (U + V) = 1 + (U + V) + RUV := by dsimp only [RUV]; abel
  have hdiff : NormedSpace.exp U * NormedSpace.exp V - NormedSpace.exp (U + V) =
      U * V + RU + RV + U * RV + RU * V + RU * RV - RUV := by
    rw [hU_eq, hV_eq, hUV_eq]; noncomm_ring
  set r := ‖U‖ + ‖V‖
  have hU_le : ‖U‖ ≤ r := le_add_of_nonneg_right (norm_nonneg V)
  have hV_le : ‖V‖ ≤ r := le_add_of_nonneg_left (norm_nonneg U)
  have hUV_le : ‖U + V‖ ≤ r := norm_add_le U V
  have hexp1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hRUV : ‖RUV‖ ≤ 3 * r ^ 2 := by
    calc ‖RUV‖ ≤ ‖U + V‖ ^ 2 * Real.exp ‖U + V‖ := norm_exp_sub_one_sub_le (U + V)
      _ ≤ r ^ 2 * Real.exp 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hUV_le 2)
          (Real.exp_le_exp.mpr (hUV_le.trans hUV)) (Real.exp_pos _).le (sq_nonneg r)
      _ ≤ r ^ 2 * 3 := mul_le_mul_of_nonneg_left hexp1 (sq_nonneg r)
      _ = 3 * r ^ 2 := by ring
  have hUV_prod : ‖U * V‖ ≤ r ^ 2 :=
    (norm_mul_le U V).trans (by nlinarith [norm_nonneg U, norm_nonneg V])
  rw [hdiff]
  have htri : ‖U * V + RU + RV + U * RV + RU * V + RU * RV - RUV‖ ≤
      ‖U * V‖ + ‖RU‖ + ‖RV‖ + ‖U * RV‖ + ‖RU * V‖ + ‖RU * RV‖ + ‖RUV‖ := by
    calc ‖U * V + RU + RV + U * RV + RU * V + RU * RV - RUV‖
        ≤ ‖U * V + RU + RV + U * RV + RU * V + RU * RV‖ + ‖RUV‖ := norm_sub_le _ _
      _ ≤ ‖U * V + RU + RV + U * RV + RU * V‖ + ‖RU * RV‖ + ‖RUV‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖U * V + RU + RV + U * RV‖ + ‖RU * V‖ + ‖RU * RV‖ + ‖RUV‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖U * V + RU + RV‖ + ‖U * RV‖ + ‖RU * V‖ + ‖RU * RV‖ + ‖RUV‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖U * V + RU‖ + ‖RV‖ + ‖U * RV‖ + ‖RU * V‖ + ‖RU * RV‖ + ‖RUV‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖U * V‖ + ‖RU‖ + ‖RV‖ + ‖U * RV‖ + ‖RU * V‖ + ‖RU * RV‖ + ‖RUV‖ := by gcongr; exact norm_add_le _ _
  have hRU_u : ‖RU‖ ≤ 3 * ‖U‖ ^ 2 := by
    calc ‖RU‖ ≤ ‖U‖ ^ 2 * Real.exp ‖U‖ := norm_exp_sub_one_sub_le U
      _ ≤ ‖U‖ ^ 2 * Real.exp 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (hU_le.trans hUV)) (sq_nonneg _)
      _ ≤ ‖U‖ ^ 2 * 3 := mul_le_mul_of_nonneg_left hexp1 (sq_nonneg _)
      _ = 3 * ‖U‖ ^ 2 := by ring
  have hRV_v : ‖RV‖ ≤ 3 * ‖V‖ ^ 2 := by
    calc ‖RV‖ ≤ ‖V‖ ^ 2 * Real.exp ‖V‖ := norm_exp_sub_one_sub_le V
      _ ≤ ‖V‖ ^ 2 * Real.exp 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (hV_le.trans hUV)) (sq_nonneg _)
      _ ≤ ‖V‖ ^ 2 * 3 := mul_le_mul_of_nonneg_left hexp1 (sq_nonneg _)
      _ = 3 * ‖V‖ ^ 2 := by ring
  have hRU_add_RV : ‖RU‖ + ‖RV‖ ≤ 3 * r ^ 2 := by nlinarith [norm_nonneg U, norm_nonneg V]
  have hURV_add : ‖U * RV‖ + ‖RU * V‖ ≤ 3 * r ^ 2 := by
    have h1 : ‖U * RV‖ ≤ ‖U‖ * (3 * ‖V‖ ^ 2) :=
      (norm_mul_le U RV).trans (mul_le_mul_of_nonneg_left hRV_v (norm_nonneg U))
    have h2 : ‖RU * V‖ ≤ (3 * ‖U‖ ^ 2) * ‖V‖ :=
      (norm_mul_le RU V).trans (mul_le_mul_of_nonneg_right hRU_u (norm_nonneg V))
    nlinarith [norm_nonneg U, norm_nonneg V, hUV]
  have hRURV_tight : ‖RU * RV‖ ≤ 3 * r ^ 2 := by
    have h1 : ‖RU * RV‖ ≤ (3 * ‖U‖ ^ 2) * (3 * ‖V‖ ^ 2) :=
      (norm_mul_le RU RV).trans (mul_le_mul hRU_u hRV_v (norm_nonneg RV) (by positivity))
    have h2 : ‖U‖ * ‖V‖ ≤ r ^ 2 / 4 := by nlinarith [sq_nonneg (‖U‖ - ‖V‖)]
    have h3 : (‖U‖ * ‖V‖) ^ 2 ≤ (r ^ 2 / 4) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg U) (norm_nonneg V)) h2 2
    have h4 : r ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg r]
  linarith [sq_nonneg r]

/-- **Lie–Trotter Product Formula for Matrices (Operator-Norm Convergence):**
For ALL `A, B : Matrix n n ℂ`, `(e^{A/m} e^{B/m})^m → e^{A+B}` as `m → ∞`. -/
theorem tendsto_lie_trotter (A B : Matrix n n ℂ) :
    Tendsto (fun m : ℕ =>
        matToCLM ((matrixExp (((m : ℂ)⁻¹) • A) * matrixExp (((m : ℂ)⁻¹) • B)) ^ m))
      atTop (𝓝 (matToCLM (matrixExp (A + B)))) := by
  set X := matToCLM A
  set Y := matToCLM B
  set R := ‖X‖ + ‖Y‖
  have hR_nn : 0 ≤ R := add_nonneg (norm_nonneg X) (norm_nonneg Y)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun m : ℕ => (16 * R ^ 2 * Real.exp R) / (m : ℝ)) ?_ ?_
  · obtain ⟨M, hM⟩ := exists_nat_gt (max R 1)
    filter_upwards [eventually_ge_atTop M] with m hm
    have hm_pos : (0 : ℝ) < m := by
      have : (1 : ℝ) < M := lt_of_le_of_lt (le_max_right R 1) hM
      have : (M : ℝ) ≤ m := Nat.cast_le.mpr hm
      linarith
    have hRm : R / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]
      have : R < M := lt_of_le_of_lt (le_max_left R 1) hM
      have : (M : ℝ) ≤ m := Nat.cast_le.mpr hm
      linarith
    set U := ((m : ℂ)⁻¹) • X
    set V := ((m : ℂ)⁻¹) • Y
    set S := NormedSpace.exp U * NormedSpace.exp V
    set T := NormedSpace.exp (U + V)
    have hLHS : matToCLM ((matrixExp (((m : ℂ)⁻¹) • A) * matrixExp (((m : ℂ)⁻¹) • B)) ^ m) = S ^ m := by
      rw [matToCLM_pow, matToCLM_mul, matToCLM_matrixExp, matToCLM_matrixExp, matToCLM_smul,
        matToCLM_smul]
      rfl
    have hRHS : matToCLM (matrixExp (A + B)) = T ^ m := by
      have hsc : ((m : ℂ) • (((m : ℂ)⁻¹) • (A + B))) = A + B := by
        rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by
          intro h0; rw [h0, Nat.cast_zero] at hm_pos; exact lt_irrefl 0 hm_pos)), one_smul]
      conv_lhs => rw [← hsc, matrixExp_nsmul, matToCLM_pow, matToCLM_matrixExp, matToCLM_smul,
        matToCLM_add, smul_add]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hLHS, hRHS, pow_sub_pow_eq_sum]
    have hU_norm : ‖U‖ = ‖X‖ / (m : ℝ) := by simp [U, norm_smul, div_eq_inv_mul]
    have hV_norm : ‖V‖ = ‖Y‖ / (m : ℝ) := by simp [V, norm_smul, div_eq_inv_mul]
    have hUV_sum : ‖U‖ + ‖V‖ = R / (m : ℝ) := by rw [hU_norm, hV_norm, ← add_div]
    have h1le : ‖(1 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    have hS_norm : ‖S‖ ≤ Real.exp (R / (m : ℝ)) := by
      calc ‖S‖ ≤ ‖NormedSpace.exp U‖ * ‖NormedSpace.exp V‖ := norm_mul_le _ _
        _ ≤ Real.exp ‖U‖ * Real.exp ‖V‖ :=
            mul_le_mul (norm_exp_le_exp_norm_clm h1le U) (norm_exp_le_exp_norm_clm h1le V)
              (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (R / (m : ℝ)) := by rw [← Real.exp_add, hUV_sum]
    have hT_norm : ‖T‖ ≤ Real.exp (R / (m : ℝ)) := by
      calc ‖T‖ ≤ Real.exp ‖U + V‖ := norm_exp_le_exp_norm_clm h1le (U + V)
        _ ≤ Real.exp (R / (m : ℝ)) := Real.exp_le_exp.mpr ((norm_add_le U V).trans_eq hUV_sum)
    have hdiff_norm : ‖S - T‖ ≤ 16 * (R / (m : ℝ)) ^ 2 := by
      rw [← hUV_sum]; exact norm_exp_mul_exp_sub_exp_add_le U V (hUV_sum.trans_le hRm)
    calc ‖∑ j ∈ Finset.range m, S ^ j * (S - T) * T ^ (m - 1 - j)‖
        ≤ ∑ j ∈ Finset.range m, ‖S ^ j * (S - T) * T ^ (m - 1 - j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range m, (Real.exp R * (16 * (R / (m : ℝ)) ^ 2)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j < m := Finset.mem_range.mp hj
          have hS_pow : ‖S ^ j‖ ≤ Real.exp (R / (m : ℝ)) ^ j := by
            rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · simpa using h1le
            · exact (norm_pow_le' S hjpos).trans (pow_le_pow_left₀ (norm_nonneg S) hS_norm j)
          have hT_pow : ‖T ^ (m - 1 - j)‖ ≤ Real.exp (R / (m : ℝ)) ^ (m - 1 - j) := by
            rcases Nat.eq_zero_or_pos (m - 1 - j) with h0 | hpos
            · rw [h0, pow_zero, pow_zero]; exact h1le
            · exact (norm_pow_le' T hpos).trans (pow_le_pow_left₀ (norm_nonneg T) hT_norm _)
          have hcomb : Real.exp (R / (m : ℝ)) ^ j * Real.exp (R / (m : ℝ)) ^ (m - 1 - j) ≤
              Real.exp R := by
            rw [← pow_add, show j + (m - 1 - j) = m - 1 by omega, ← Real.exp_nat_mul]
            refine Real.exp_le_exp.mpr ?_
            have hle : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
            have : ((m - 1 : ℕ) : ℝ) * (R / (m : ℝ)) ≤ (m : ℝ) * (R / (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hle (div_nonneg hR_nn hm_pos.le)
            rwa [mul_div_cancel₀ R hm_pos.ne'] at this
          calc ‖S ^ j * (S - T) * T ^ (m - 1 - j)‖
              ≤ ‖S ^ j‖ * ‖S - T‖ * ‖T ^ (m - 1 - j)‖ :=
                (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ Real.exp (R / (m : ℝ)) ^ j * (16 * (R / (m : ℝ)) ^ 2) *
                  Real.exp (R / (m : ℝ)) ^ (m - 1 - j) := by
                have h1 : ‖S ^ j‖ * ‖S - T‖ ≤ Real.exp (R / (m : ℝ)) ^ j * (16 * (R / (m : ℝ)) ^ 2) :=
                  mul_le_mul hS_pow hdiff_norm (norm_nonneg _) (by positivity)
                exact mul_le_mul h1 hT_pow (norm_nonneg _) (by positivity)
            _ = (Real.exp (R / (m : ℝ)) ^ j * Real.exp (R / (m : ℝ)) ^ (m - 1 - j)) *
                  (16 * (R / (m : ℝ)) ^ 2) := by ring
            _ ≤ Real.exp R * (16 * (R / (m : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_right hcomb (by positivity)
      _ = (16 * R ^ 2 * Real.exp R) / (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  · have hlim : Tendsto (fun m : ℕ => (16 * R ^ 2 * Real.exp R) * ((m : ℝ)⁻¹)) atTop
        (𝓝 ((16 * R ^ 2 * Real.exp R) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using hlim

private lemma continuous_clmTrace :
    Continuous (fun T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n =>
      ∑ i : n, ((T (EuclideanSpace.basisFun n ℂ i)).ofLp i)) := by
  have hsum : ∀ s : Finset n,
      Continuous (fun T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n =>
        ∑ i ∈ s, ((T (EuclideanSpace.basisFun n ℂ i)).ofLp i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((EuclideanSpace.proj a).continuous.comp
        ((ContinuousLinearMap.apply ℂ _ (EuclideanSpace.basisFun n ℂ a)).continuous)).add ih
  exact hsum Finset.univ

private lemma trace_eq_sum_clm_diag (M : Matrix n n ℂ) :
    M.trace = ∑ i : n, ((matToCLM M (EuclideanSpace.basisFun n ℂ i)).ofLp i) := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matToCLM_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · simp [EuclideanSpace.basisFun_apply]
  · intro j _ hji
    simp [EuclideanSpace.basisFun_apply, hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Trace form of the Lie–Trotter product formula:
`tr((e^{A/m} e^{B/m})^m) → tr(e^{A+B})` as `m → ∞`. -/
theorem tendsto_trace_lie_trotter (A B : Matrix n n ℂ) :
    Tendsto (fun m : ℕ =>
        ((matrixExp (((m : ℂ)⁻¹) • A) * matrixExp (((m : ℂ)⁻¹) • B)) ^ m).trace)
      atTop (𝓝 ((matrixExp (A + B)).trace)) := by
  have hfn : (fun m : ℕ =>
      ((matrixExp (((m : ℂ)⁻¹) • A) * matrixExp (((m : ℂ)⁻¹) • B)) ^ m).trace) =
      (fun T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n =>
        ∑ i : n, ((T (EuclideanSpace.basisFun n ℂ i)).ofLp i)) ∘
      (fun m : ℕ =>
        matToCLM ((matrixExp (((m : ℂ)⁻¹) • A) * matrixExp (((m : ℂ)⁻¹) • B)) ^ m)) := by
    funext m; exact trace_eq_sum_clm_diag _
  rw [hfn, trace_eq_sum_clm_diag (matrixExp (A + B))]
  exact (continuous_clmTrace.tendsto _).comp (tendsto_lie_trotter A B)

end LieTrotter

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Lie–Trotter convergence for non-commuting `2×2` matrices. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    A * B ≠ B * A ∧
      Tendsto (fun m : ℕ =>
          ((matrixExp (((m : ℂ)⁻¹) • A) * matrixExp (((m : ℂ)⁻¹) • B)) ^ m).trace)
        atTop (𝓝 ((matrixExp (A + B)).trace)) := by
  intro A B
  refine ⟨?_, tendsto_trace_lie_trotter A B⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end MatrixInequalities.LibF
