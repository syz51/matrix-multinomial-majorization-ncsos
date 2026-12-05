/-
Foundations of `LibF` (`matrix-inequalities`):
Dyadic Schatten-Hölder Trace Power Bound, Golden–Thompson Inequality, and
Trace-Exponential Loewner Monotonicity.

Builds atop `MatrixExpLieTrotter` and `MatrixSchatten`:
1. **Schatten-Hölder Power & Trace Bounds (`matrixSchattenNorm_pow_le`,
   `norm_trace_pow_le_matrixSchattenNorm_rpow`):**
   `‖X^k‖_{S_{r/k}} ≤ ‖X‖_{S_r}^k` and `‖(X^r).trace‖ ≤ ‖X‖_{S_r}^r`.
2. **Dyadic Trace Power Inequality (`re_trace_mul_pow_two_pow_le`):**
   `Re tr((P Q)^{2^k}) ≤ Re tr(P^{2^k} Q^{2^k})` for all Hermitian `P, Q` and `k : ℕ`.
3. **Golden–Thompson Inequality (`golden_thompson_trace_exp_le`):**
   `Re tr(e^{A + B}) ≤ Re tr(e^A e^B)` for all Hermitian `A, B : Matrix n n ℂ`.
4. **Trace-Exponential Loewner Monotonicity (`re_trace_matrixExp_mono`):**
   `(B - A).PosSemidef → Re tr(e^A) ≤ Re tr(e^B)`.
-/
import MatrixInequalities.LibF.MatrixExpLieTrotter

set_option autoImplicit false

namespace MatrixInequalities.LibF

open ContinuousLinearMap InnerProductSpace Matrix Filter Topology
open MatrixInequalities.LibOp
open scoped Matrix BigOperators InnerProduct ComplexOrder

section GoldenThompson

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Schatten-Hölder Power Bound (`1 ≤ k ≤ r`):**
`‖X^k‖_{S_{r/k}} ≤ ‖X‖_{S_r}^k`. -/
theorem matrixSchattenNorm_pow_le {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) (X : Matrix n n ℂ) :
    matrixSchattenNorm ((r : ℝ) / (k : ℝ)) (X ^ k) ≤ matrixSchattenNorm (r : ℝ) X ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hkr' : k ≤ r := by omega
      have hih := ih hk_pos hkr'
      have hp : (1 : ℝ) ≤ (r : ℝ) / (k : ℝ) := by
        rw [one_le_div (by positivity : (0 : ℝ) < k)]; exact_mod_cast hkr'
      have hq : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_trans hk1 hkr)
      have hs : (1 : ℝ) ≤ (r : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        rw [one_le_div (by positivity : (0 : ℝ) < (k + 1 : ℕ))]; exact_mod_cast hkr
      have hr0 : (0 : ℝ) < r := by positivity
      have hexp : ((r : ℝ) / (k : ℝ))⁻¹ + (r : ℝ)⁻¹ = ((r : ℝ) / ((k + 1 : ℕ) : ℝ))⁻¹ := by
        rw [inv_div, inv_div]; push_cast; field_simp [hr0.ne']
      rw [pow_succ, pow_succ]
      calc matrixSchattenNorm ((r : ℝ) / ((k + 1 : ℕ) : ℝ)) (X ^ k * X)
          ≤ matrixSchattenNorm ((r : ℝ) / (k : ℝ)) (X ^ k) * matrixSchattenNorm (r : ℝ) X :=
            matrixSchattenNorm_mul_holder hp hq hs hexp (X ^ k) X
        _ ≤ matrixSchattenNorm (r : ℝ) X ^ k * matrixSchattenNorm (r : ℝ) X :=
            mul_le_mul_of_nonneg_right hih (matrixSchattenNorm_nonneg _ _)

/-- **Trace-Power Schatten Bound (`r ≥ 1`):** `‖(X^r).trace‖ ≤ ‖X‖_{S_r}^r`. -/
theorem norm_trace_pow_le_matrixSchattenNorm_rpow {r : ℕ} (hr : 1 ≤ r) (X : Matrix n n ℂ) :
    ‖(X ^ r).trace‖ ≤ matrixSchattenNorm (r : ℝ) X ^ (r : ℝ) := by
  have hr0 : (0 : ℝ) < r := by positivity
  have h1 : ‖(X ^ r).trace‖ ≤ matrixSchattenNorm 1 (X ^ r) := by
    rw [← opTrace_matToCLM]
    exact norm_opTrace_le_traceNorm (isTraceClass_matToCLM _)
  have h2 := matrixSchattenNorm_pow_le hr le_rfl X
  rw [div_self hr0.ne'] at h2
  rw [Real.rpow_natCast]
  exact h1.trans h2

private lemma trace_alternating_pow_eq (P Q : Matrix n n ℂ) (m : ℕ) :
    ((Q * P * P * Q) ^ m).trace = ((P * P * (Q * Q)) ^ m).trace := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hstep : ∀ j : ℕ, (Q * P * P * Q) ^ j * Q = Q * (P * P * (Q * Q)) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, pow_succ]
        calc (Q * P * P * Q) ^ j * (Q * P * P * Q) * Q
            = ((Q * P * P * Q) ^ j * Q) * (P * P * (Q * Q)) := by simp only [Matrix.mul_assoc]
          _ = Q * (P * P * (Q * Q)) ^ j * (P * P * (Q * Q)) := by rw [ih]
          _ = Q * ((P * P * (Q * Q)) ^ j * (P * P * (Q * Q))) := by simp only [Matrix.mul_assoc]
    have hmul : (Q * P * P * Q) ^ (k + 1) = Q * ((P * P * (Q * Q)) ^ k * (P * P * Q)) := by
      rw [pow_succ]
      calc (Q * P * P * Q) ^ k * (Q * P * P * Q)
          = ((Q * P * P * Q) ^ k * Q) * (P * P * Q) := by simp only [Matrix.mul_assoc]
        _ = Q * (P * P * (Q * Q)) ^ k * (P * P * Q) := by rw [hstep k]
        _ = Q * ((P * P * (Q * Q)) ^ k * (P * P * Q)) := by simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm]
    congr 1; rw [pow_succ]; simp only [Matrix.mul_assoc]

/-- **One-Step Hermitian Squaring Inequality:**
For Hermitian `P, Q` and `m ≥ 1`, `‖((P * Q)^{2m}).trace‖ ≤ Re tr(((P^2)(Q^2))^m)`. -/
theorem norm_trace_mul_pow_two_mul_le {P Q : Matrix n n ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) {m : ℕ} (hm : 1 ≤ m) :
    ‖((P * Q) ^ (2 * m)).trace‖ ≤ (((P * P) * (Q * Q)) ^ m).trace.re := by
  have h1 := norm_trace_pow_le_matrixSchattenNorm_rpow (r := 2 * m) (by omega) (P * Q)
  have h2 := matrixSchattenNorm_rpow_two_mul_nat (P * Q) hm
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; rfl
  rw [hcast, h2] at h1
  have hPQ : (P * Q)ᴴ * (P * Q) = Q * P * P * Q := by
    rw [Matrix.conjTranspose_mul, hP.eq, hQ.eq]; simp only [Matrix.mul_assoc]
  rw [hPQ, trace_alternating_pow_eq] at h1
  exact h1

/-- **Dyadic Trace Power Inequality (All `k : ℕ`):**
For Hermitian `P, Q : Matrix n n ℂ`, `Re tr((P Q)^{2^k}) ≤ Re tr(P^{2^k} Q^{2^k})`. -/
theorem re_trace_mul_pow_two_pow_le (k : ℕ) :
    ∀ {P Q : Matrix n n ℂ}, P.IsHermitian → Q.IsHermitian →
      (((P * Q) ^ (2 ^ k)).trace).re ≤ ((P ^ (2 ^ k) * Q ^ (2 ^ k)).trace).re := by
  induction k with
  | zero => intro P Q _ _; simp
  | succ k ih =>
    intro P Q hP hQ
    have hP2 : (P * P).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hP.eq]
    have hQ2 : (Q * Q).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hQ.eq]
    have hpow_eq : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hstep1 : (((P * Q) ^ (2 ^ (k + 1))).trace).re ≤ (((P * P) * (Q * Q)) ^ (2 ^ k)).trace.re := by
      rw [hpow_eq]
      exact (Complex.re_le_norm _).trans (norm_trace_mul_pow_two_mul_le hP hQ (Nat.one_le_two_pow))
    have hstep2 := ih hP2 hQ2
    have hP_pow : (P * P) ^ (2 ^ k) = P ^ (2 ^ (k + 1)) := by rw [← pow_two, ← pow_mul, hpow_eq]
    have hQ_pow : (Q * Q) ^ (2 ^ k) = Q ^ (2 ^ (k + 1)) := by rw [← pow_two, ← pow_mul, hpow_eq]
    rw [hP_pow, hQ_pow] at hstep2
    exact hstep1.trans hstep2

/-- **Golden–Thompson Inequality:**
For ALL Hermitian matrices `A, B : Matrix n n ℂ`,
`Re tr(e^{A + B}) ≤ Re tr(e^A e^B)`. -/
theorem golden_thompson_trace_exp_le {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((matrixExp (A + B)).trace).re ≤ ((matrixExp A * matrixExp B).trace).re := by
  have hsubseq : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.lt_two_pow_self.le) tendsto_id
  have hlim : Tendsto (fun k : ℕ =>
      (((matrixExp (((((2 : ℕ) ^ k : ℕ) : ℂ)⁻¹) • A) *
          matrixExp (((((2 : ℕ) ^ k : ℕ) : ℂ)⁻¹) • B)) ^ (2 ^ k)).trace).re)
      atTop (𝓝 (((matrixExp (A + B)).trace).re)) :=
    (Complex.continuous_re.tendsto _).comp ((tendsto_trace_lie_trotter A B).comp hsubseq)
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun k => ?_)
  set m : ℕ := 2 ^ k
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hAm : (((m : ℂ)⁻¹) • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]; congr 1; simp
  have hBm : (((m : ℂ)⁻¹) • B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hB.eq]; congr 1; simp
  have hbound := re_trace_mul_pow_two_pow_le k (matrixExp_isHermitian hAm) (matrixExp_isHermitian hBm)
  have hPm : (matrixExp (((m : ℂ)⁻¹) • A)) ^ m = matrixExp A := by
    rw [← matrixExp_nsmul, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
  have hQm : (matrixExp (((m : ℂ)⁻¹) • B)) ^ m = matrixExp B := by
    rw [← matrixExp_nsmul, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
  simpa only [m, hPm, hQm] using hbound

/-- **Trace-Exponential Loewner Monotonicity:**
For Hermitian `A, B : Matrix n n ℂ` with `(B - A).PosSemidef`,
`Re tr(e^A) ≤ Re tr(e^B)`. -/
theorem re_trace_matrixExp_mono {A B : Matrix n n ℂ}
    (_hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (B - A).PosSemidef) :
    ((matrixExp A).trace).re ≤ ((matrixExp B).trace).re := by
  have hneg_H : (-(B - A)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hAB.isHermitian.eq]
  have hgt := golden_thompson_trace_exp_le hB hneg_H
  have hsum_eq : B + -(B - A) = A := by abel
  rw [hsum_eq] at hgt
  have hle1 : (1 - matrixExp (-(B - A))).PosSemidef := by
    rw [matrixExp_spectral_theorem hneg_H]
    set U := (hneg_H.eigenvectorUnitary : Matrix n n ℂ)
    have h1_eq : (1 : Matrix n n ℂ) = U * (1 : Matrix n n ℂ) * star U := by
      rw [Matrix.mul_one, Unitary.mul_star_self_of_mem hneg_H.eigenvectorUnitary.2]
    rw [h1_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
    have hdiag_le : ∀ i : n, hneg_H.eigenvalues i ≤ 0 := by
      intro i
      have hq := (Complex.le_def.mp (hAB.dotProduct_mulVec_nonneg (hneg_H.eigenvectorBasis i).ofLp)).1
      have heig : (-(B - A)) *ᵥ (hneg_H.eigenvectorBasis i).ofLp =
          (hneg_H.eigenvalues i : ℂ) • (hneg_H.eigenvectorBasis i).ofLp :=
        hneg_H.mulVec_eigenvectorBasis i
      have hdot : star (hneg_H.eigenvectorBasis i).ofLp ⬝ᵥ
          ((-(B - A)) *ᵥ (hneg_H.eigenvectorBasis i).ofLp) = (hneg_H.eigenvalues i : ℂ) := by
        rw [heig, dotProduct_smul, smul_eq_mul]
        have hnorm : star (hneg_H.eigenvectorBasis i).ofLp ⬝ᵥ (hneg_H.eigenvectorBasis i).ofLp = 1 := by
          have h1' : ⟪hneg_H.eigenvectorBasis i, hneg_H.eigenvectorBasis i⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hneg_H.eigenvectorBasis.orthonormal.1 i]; simp
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1'
          exact h1'
        rw [hnorm, mul_one]
      have hneg_dot : star (hneg_H.eigenvectorBasis i).ofLp ⬝ᵥ
          ((B - A) *ᵥ (hneg_H.eigenvectorBasis i).ofLp) = -(hneg_H.eigenvalues i : ℂ) := by
        rw [← hdot, Matrix.neg_mulVec, dotProduct_neg, neg_neg]
      rw [hneg_dot, Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at hq
      linarith
    have hD_psd : ((1 : Matrix n n ℂ) -
        Matrix.diagonal (fun i => (Real.exp (hneg_H.eigenvalues i) : ℂ))).PosSemidef := by
      have hfac : (1 : Matrix n n ℂ) -
          Matrix.diagonal (fun i => (Real.exp (hneg_H.eigenvalues i) : ℂ)) =
          (Matrix.diagonal (fun i => (Real.sqrt (1 - Real.exp (hneg_H.eigenvalues i)) : ℂ)))ᴴ *
            Matrix.diagonal (fun i => (Real.sqrt (1 - Real.exp (hneg_H.eigenvalues i)) : ℂ)) := by
        rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        ext i j
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          have h1e : 0 ≤ 1 - Real.exp (hneg_H.eigenvalues i) := by
            have := Real.exp_le_one_iff.mpr (hdiag_le i); linarith
          simp only [↓reduceIte, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul, Real.mul_self_sqrt h1e]
          push_cast; rfl
        · simp [hij]
      rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have hrew : U * ((1 : Matrix n n ℂ) -
        Matrix.diagonal (fun i => (Real.exp (hneg_H.eigenvalues i) : ℂ))) * star U =
        (star U)ᴴ * ((1 : Matrix n n ℂ) -
          Matrix.diagonal (fun i => (Real.exp (hneg_H.eigenvalues i) : ℂ))) * star U := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    rw [hrew]; exact hD_psd.conjTranspose_mul_mul_same (star U)
  have htr_diff : 0 ≤ ((matrixExp B * (1 - matrixExp (-(B - A)))).trace).re := by
    have hpsd1 := matrixExp_posSemidef hB
    have hH1 : (matrixExp B).IsHermitian := hpsd1.isHermitian
    set U := (hH1.eigenvectorUnitary : Matrix n n ℂ)
    set C := star U * (1 - matrixExp (-(B - A))) * U
    have hC_psd : C.PosSemidef := hle1.conjTranspose_mul_mul_same U
    have hspec : matrixExp B = U * Matrix.diagonal (RCLike.ofReal ∘ hH1.eigenvalues) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hH1.spectral_theorem
    have htr_eq : (matrixExp B * (1 - matrixExp (-(B - A)))).trace =
        (Matrix.diagonal (RCLike.ofReal ∘ hH1.eigenvalues) * C).trace := by
      conv_lhs => rw [hspec]
      calc (U * Matrix.diagonal (RCLike.ofReal ∘ hH1.eigenvalues) * star U *
              (1 - matrixExp (-(B - A)))).trace
          = (U * (Matrix.diagonal (RCLike.ofReal ∘ hH1.eigenvalues) * star U *
              (1 - matrixExp (-(B - A))))).trace := by simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (RCLike.ofReal ∘ hH1.eigenvalues) * star U *
              (1 - matrixExp (-(B - A))) * U).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [C, Matrix.mul_assoc]
    rw [htr_eq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have heig_nn : 0 ≤ hH1.eigenvalues i := hH1.posSemidef_iff_eigenvalues_nonneg.mp hpsd1 i
    have hdiag_nn : 0 ≤ (C i i).re := by
      have hq := (Complex.le_def.mp (hC_psd.dotProduct_mulVec_nonneg (Pi.single i 1))).1
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hq
    have hre_mul : ((RCLike.ofReal (hH1.eigenvalues i) : ℂ) * C i i).re =
        hH1.eigenvalues i * (C i i).re := by simp [Complex.mul_re]
    rw [hre_mul]
    exact mul_nonneg heig_nn hdiag_nn
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re] at htr_diff
  linarith

end GoldenThompson

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Golden–Thompson inequality on non-commuting Hermitian `2×2` Pauli-like
matrices `A = !![1, 0; 0, -1]` and `B = !![0, 1; 1, 0]`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    A * B ≠ B * A ∧
      ((matrixExp (A + B)).trace).re ≤ ((matrixExp A * matrixExp B).trace).re := by
  intro A B
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply]
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.conjTranspose_apply]
  refine ⟨?_, golden_thompson_trace_exp_le hA hB⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end MatrixInequalities.LibF
