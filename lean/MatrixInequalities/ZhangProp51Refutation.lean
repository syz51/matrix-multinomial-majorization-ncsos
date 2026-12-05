import MatrixInequalities.QubitBlochReduction

/-!
# `3 × 3` Strictly SPD Refutation of Zhang Prop. 5.1 & Thm. 5.3 

Proves Zhang Lemma 2.3 (`Re tr(E₁ [X, [X, F]]) ≥ 0`) and refutes Zhang Prop. 5.1 & Thm. 5.3
eq. (5.1) commutator-plus-SOS decompositions at `k = 5, 6` on raw complex `PosDef` `3 × 3` matrices.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

universe u

namespace MatrixInequalities

/-! ## Part 3: Complex `3 × 3` SPD Refutation of Zhang Prop. 5.1 & Thm. 5.3 (Eq. 5.1) -/

section ZhangProp51AndThm53Refutation

/-- **Zhang Lemma 2.3 (Top-Eigenprojection Form, All `n`):**
For any Hermitian `F, X : Matrix n n ℂ`, top eigenvalue `λmax : ℝ` with `(λmax • 1 - F).PosSemidef`,
and orthogonal projection `E` (`Eᴴ = E`, `E² = E`, `F * E = λmax • E`):
`0 ≤ Re tr(E [X, [X, F]])`. -/
theorem zhang_lemma23_top_proj_nonneg {n : Type u} [Fintype n] [DecidableEq n]
    {F X E : Matrix n n ℂ} (hF : F.IsHermitian) (hX : X.IsHermitian)
    (hE : E.IsHermitian) (hE2 : E * E = E) {lam : ℝ}
    (hFE : F * E = (lam : ℂ) • E) (hle : ((lam : ℂ) • 1 - F).PosSemidef) :
    0 ≤ ((E * (X * (X * F - F * X) - (X * F - F * X) * X)).trace).re := by
  have hEF : E * F = (lam : ℂ) • E := by
    have := congrArg Matrix.conjTranspose hFE
    rw [Matrix.conjTranspose_mul, hE.eq, hF.eq, Matrix.conjTranspose_smul, hE.eq] at this
    simpa using this
  have htr_id : (E * (X * (X * F - F * X) - (X * F - F * X) * X)).trace =
      (2 : ℂ) * ((X * E)ᴴ * ((lam : ℂ) • 1 - F) * (X * E)).trace := by
    have h1 : (E * (X * (X * F - F * X) - (X * F - F * X) * X)).trace =
        (E * X * X * F).trace + (E * F * X * X).trace - 2 * (E * X * F * X).trace := by
      have hexp : E * (X * (X * F - F * X) - (X * F - F * X) * X) =
          E * X * X * F - E * X * F * X - E * X * F * X + E * F * X * X := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]; ring
    have h2 : (E * X * X * F).trace = (lam : ℂ) * (E * X * X).trace := by
      calc (E * X * X * F).trace = ((E * X * X) * F).trace := rfl
        _ = (F * (E * X * X)).trace := Matrix.trace_mul_comm _ _
        _ = ((F * E) * X * X).trace := by simp only [Matrix.mul_assoc]
        _ = ((lam : ℂ) • (E * X * X)).trace := by rw [hFE, Matrix.smul_mul, Matrix.smul_mul]
        _ = (lam : ℂ) * (E * X * X).trace := by rw [Matrix.trace_smul, smul_eq_mul]
    have h3 : (E * F * X * X).trace = (lam : ℂ) * (E * X * X).trace := by
      rw [hEF, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h4 : ((X * E)ᴴ * ((lam : ℂ) • 1 - F) * (X * E)).trace =
        (lam : ℂ) * (E * X * X).trace - (E * X * F * X).trace := by
      rw [Matrix.conjTranspose_mul, hE.eq, hX.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
      have ha : (E * X * ((lam : ℂ) • 1) * (X * E)).trace = (lam : ℂ) * (E * X * X).trace := by
        calc (E * X * ((lam : ℂ) • 1) * (X * E)).trace
            = ((lam : ℂ) • ((E * X * X) * E)).trace := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
          _ = (lam : ℂ) * (E * (E * X * X)).trace := by
              rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
          _ = (lam : ℂ) * (E * X * X).trace := by
              simp only [← Matrix.mul_assoc, hE2]
      have hb : (E * X * F * (X * E)).trace = (E * X * F * X).trace := by
        calc (E * X * F * (X * E)).trace = ((E * X * F * X) * E).trace := by simp only [Matrix.mul_assoc]
          _ = (E * (E * X * F * X)).trace := Matrix.trace_mul_comm _ _
          _ = (E * X * F * X).trace := by simp only [← Matrix.mul_assoc, hE2]
      rw [ha, hb]
    rw [h1, h2, h3, h4]; ring
  rw [htr_id, Complex.mul_re]
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  have hnn : 0 ≤ (((X * E)ᴴ * ((lam : ℂ) • 1 - F) * (X * E)).trace).re :=
    re_trace_conjTranspose_mul_posSemidef_mul_nonneg hle (X * E)
  linarith

/-- **Theorem 3(iv) (`3 × 3` SPD Refutation of Zhang Prop. 5.1 & Thm. 5.3):**
For `A = !![3, 1, 0; 1, 3, 1; 0, 1, 1]` and `B = !![3, -1, 0; -1, 149/50, -1; 0, -1, 1]` in
`Matrix (Fin 3) (Fin 3) ℂ`:
1. `A.PosDef` and `B.PosDef` (strictly positive definite in Mathlib's `Matrix.PosDef`);
2. `H = A + B = Matrix.diagonal ![6, 299/50, 2]` with unique top spectral projection
   `E1 = !![1, 0, 0; 0, 0, 0; 0, 0, 0]`;
3. `Re tr(E1 * (R_5 - H^5)) = -145562 / 15625 < 0` and
   `Re tr(E1 * (R_6 - H^6)) = -649928561 / 1250000 < 0`;
4. **Refutation of Zhang Theorem 5.3 (eq. 5.1):** NO finite nonnegative commutator + SOS
   decomposition `∑ c_j [X, [X, diag(f_j(6), f_j(299/50), f_j(2))]] + ∑ W_qᴴ W_q`
   (`c_j ≥ 0`, `f_j` monotone) can equal `R_5 - H^5` or `R_6 - H^6`! -/
theorem zhang_thm53_commutator_sos_nonexistence_k5_k6 :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![3, 1, 0; 1, 3, 1; 0, 1, 1]
    let B : Matrix (Fin 3) (Fin 3) ℂ := !![3, -1, 0; -1, (149 / 50 : ℂ), -1; 0, -1, 1]
    let H : Matrix (Fin 3) (Fin 3) ℂ := A + B
    let X : Matrix (Fin 3) (Fin 3) ℂ := A - B
    let E1 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
    A.PosDef ∧ B.PosDef ∧ H = Matrix.diagonal ![(6 : ℂ), (299 / 50 : ℂ), 2] ∧
      ((E1 * (symmBinomialOpC A B 5 - H ^ 5)).trace).re = -145562 / 15625 ∧
      ((E1 * (symmBinomialOpC A B 6 - H ^ 6)).trace).re = -649928561 / 1250000 ∧
      (∀ (m l : ℕ) (c : Fin m → ℝ) (_hc : ∀ j, 0 ≤ c j)
         (f : Fin m → ℝ → ℝ) (_hf : ∀ j, Monotone (f j))
         (W : Fin l → Matrix (Fin 3) (Fin 3) ℂ),
         let decomp : Matrix (Fin 3) (Fin 3) ℂ :=
           (∑ j : Fin m, (c j : ℂ) •
             let Fj : Matrix (Fin 3) (Fin 3) ℂ :=
               Matrix.diagonal ![(f j 6 : ℂ), (f j (299 / 50) : ℂ), (f j 2 : ℂ)]
             (X * (X * Fj - Fj * X) - (X * Fj - Fj * X) * X))
           + ∑ q : Fin l, (W q)ᴴ * W q
         decomp ≠ symmBinomialOpC A B 5 - H ^ 5 ∧
         decomp ≠ symmBinomialOpC A B 6 - H ^ 6) := by
  intro A B H X E1
  have hAh : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.conjTranspose_apply]
  have hBh : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.conjTranspose_apply]
  have hXh : X.IsHermitian := hAh.sub hBh
  have hA_pd : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hAh, fun v hv => ?_⟩
    have hqf : (star v ⬝ᵥ (A *ᵥ v)).re =
        3 * ‖v 0 + v 1 / 3‖ ^ 2 + (8 / 3 : ℝ) * ‖v 1 + 3 * v 2 / 8‖ ^ 2 + (5 / 8 : ℝ) * ‖v 2‖ ^ 2 := by
      simp only [A, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply,
        Complex.normSq_apply, Complex.sq_norm, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im]
      ring
    have him : (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
      exact Complex.conj_eq_iff_im.mp (by
        have h1 : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
          calc star (star v ⬝ᵥ (A *ᵥ v)) = star (A *ᵥ v) ⬝ᵥ v := by
                simp [dotProduct, mul_comm]
            _ = (star v ᵥ* Aᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
            _ = star v ⬝ᵥ (A *ᵥ v) := by rw [hAh.eq, Matrix.dotProduct_mulVec]
        simpa [Complex.star_def] using h1)
    rw [Complex.lt_def]
    refine ⟨?_, by simp [him]⟩
    rw [Complex.zero_re, hqf]
    by_contra hle; push Not at hle
    have h0 : ‖v 0 + v 1 / 3‖ = 0 := by
      nlinarith [sq_nonneg ‖v 0 + v 1 / 3‖, sq_nonneg ‖v 1 + 3 * v 2 / 8‖, sq_nonneg ‖v 2‖]
    have h1 : ‖v 1 + 3 * v 2 / 8‖ = 0 := by
      nlinarith [sq_nonneg ‖v 0 + v 1 / 3‖, sq_nonneg ‖v 1 + 3 * v 2 / 8‖, sq_nonneg ‖v 2‖]
    have h2 : ‖v 2‖ = 0 := by
      nlinarith [sq_nonneg ‖v 0 + v 1 / 3‖, sq_nonneg ‖v 1 + 3 * v 2 / 8‖, sq_nonneg ‖v 2‖]
    have hv2 : v 2 = 0 := norm_eq_zero.mp h2
    have hv1 : v 1 = 0 := by
      have := norm_eq_zero.mp h1; rw [hv2] at this; simpa using this
    have hv0 : v 0 = 0 := by
      have := norm_eq_zero.mp h0; rw [hv1] at this; simpa using this
    apply hv; ext i; fin_cases i <;> [exact hv0; exact hv1; exact hv2]
  have hB_pd : B.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hBh, fun v hv => ?_⟩
    have hqf : (star v ⬝ᵥ (B *ᵥ v)).re =
        3 * ‖v 0 - v 1 / 3‖ ^ 2 + (397 / 150 : ℝ) * ‖v 1 - 150 * v 2 / 397‖ ^ 2 +
          (247 / 397 : ℝ) * ‖v 2‖ ^ 2 := by
      simp only [B, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply,
        Complex.normSq_apply, Complex.sq_norm, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Complex.re_ofNat, Complex.im_ofNat,
        Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
      ring
    have him : (star v ⬝ᵥ (B *ᵥ v)).im = 0 := by
      exact Complex.conj_eq_iff_im.mp (by
        have h1 : star (star v ⬝ᵥ (B *ᵥ v)) = star v ⬝ᵥ (B *ᵥ v) := by
          calc star (star v ⬝ᵥ (B *ᵥ v)) = star (B *ᵥ v) ⬝ᵥ v := by
                simp [dotProduct, mul_comm]
            _ = (star v ᵥ* Bᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
            _ = star v ⬝ᵥ (B *ᵥ v) := by rw [hBh.eq, Matrix.dotProduct_mulVec]
        simpa [Complex.star_def] using h1)
    rw [Complex.lt_def]
    refine ⟨?_, by simp [him]⟩
    rw [Complex.zero_re, hqf]
    by_contra hle; push Not at hle
    have h0 : ‖v 0 - v 1 / 3‖ = 0 := by
      nlinarith [sq_nonneg ‖v 0 - v 1 / 3‖, sq_nonneg ‖v 1 - 150 * v 2 / 397‖, sq_nonneg ‖v 2‖]
    have h1 : ‖v 1 - 150 * v 2 / 397‖ = 0 := by
      nlinarith [sq_nonneg ‖v 0 - v 1 / 3‖, sq_nonneg ‖v 1 - 150 * v 2 / 397‖, sq_nonneg ‖v 2‖]
    have h2 : ‖v 2‖ = 0 := by
      nlinarith [sq_nonneg ‖v 0 - v 1 / 3‖, sq_nonneg ‖v 1 - 150 * v 2 / 397‖, sq_nonneg ‖v 2‖]
    have hv2 : v 2 = 0 := norm_eq_zero.mp h2
    have hv1 : v 1 = 0 := by
      have := norm_eq_zero.mp h1; rw [hv2] at this; simpa using this
    have hv0 : v 0 = 0 := by
      have := norm_eq_zero.mp h0; rw [hv1] at this; simpa using this
    apply hv; ext i; fin_cases i <;> [exact hv0; exact hv1; exact hv2]
  have hH_diag : H = Matrix.diagonal ![(6 : ℂ), (299 / 50 : ℂ), 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, A, B, Matrix.diagonal] <;> norm_num
  -- Lift the exact rational `(0, 0)` gaps from `zhang_prop51_3x3_spd_refutation_k5_k6` via `Matrix.map (Rat.castHom ℂ)`!
  let Aq : Matrix (Fin 3) (Fin 3) ℚ := !![3, 1, 0; 1, 3, 1; 0, 1, 1]
  let Bq : Matrix (Fin 3) (Fin 3) ℚ := !![3, -1, 0; -1, 149 / 50, -1; 0, -1, 1]
  let Hq : Matrix (Fin 3) (Fin 3) ℚ := Aq + Bq
  have hrat := zhang_prop51_3x3_spd_refutation_k5_k6
  dsimp only at hrat
  have hA_map : A = Aq.map (Rat.castHom ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Aq]
  have hB_map : B = Bq.map (Rat.castHom ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Bq]
  have hH_map : H = Hq.map (Rat.castHom ℂ) := by
    dsimp only [H, Hq]; rw [hA_map, hB_map, ← Matrix.map_add _ (map_add _)]
  have hmap_pow : ∀ (M : Matrix (Fin 3) (Fin 3) ℚ) (k : ℕ),
      (M.map (Rat.castHom ℂ)) ^ k = (M ^ k).map (Rat.castHom ℂ) := by
    intro M k; induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]
  have hsym_map : ∀ k : ℕ, symmBinomialOpC A B k = (symmBinomialOp Aq Bq k).map (Rat.castHom ℂ) := by
    intro k
    unfold symmBinomialOpC symmBinomialOp
    rw [hA_map, hB_map]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.map_apply,
      smul_eq_mul, map_mul, map_sum, map_add, map_div₀, map_one, map_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hmap_pow Aq p, hmap_pow Bq (k - p), ← Matrix.map_mul, ← Matrix.map_mul]
    simp
  have hE1_tr : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, (E1 * M).trace = M 0 0 := fun M => by
    simp [E1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  have hd5 : ((E1 * (symmBinomialOpC A B 5 - H ^ 5)).trace).re = -145562 / 15625 := by
    rw [hE1_tr, Matrix.sub_apply, hsym_map 5, hH_map, hmap_pow Hq 5]
    simp only [Matrix.map_apply, ← map_sub]
    have hq5 : (symmBinomialOp Aq Bq 5 - Hq ^ 5) 0 0 = -145562 / 15625 := hrat.2.2.2.1
    rw [show symmBinomialOp Aq Bq 5 0 0 - (Hq ^ 5) 0 0 = (symmBinomialOp Aq Bq 5 - Hq ^ 5) 0 0 from rfl,
      hq5]
    norm_num
  have hd6 : ((E1 * (symmBinomialOpC A B 6 - H ^ 6)).trace).re = -649928561 / 1250000 := by
    rw [hE1_tr, Matrix.sub_apply, hsym_map 6, hH_map, hmap_pow Hq 6]
    simp only [Matrix.map_apply, ← map_sub]
    have hq6 : (symmBinomialOp Aq Bq 6 - Hq ^ 6) 0 0 = -649928561 / 1250000 := hrat.2.2.2.2
    rw [show symmBinomialOp Aq Bq 6 0 0 - (Hq ^ 6) 0 0 = (symmBinomialOp Aq Bq 6 - Hq ^ 6) 0 0 from rfl,
      hq6]
    norm_num
  -- Prove non-existence of any form-(5.1) commutator + SOS decomposition!
  have hE1_h : E1.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [E1, Matrix.conjTranspose_apply]
  have hE1_2 : E1 * E1 = E1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E1, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨hA_pd, hB_pd, hH_diag, hd5, hd6, ?_⟩
  intro m l c hc f hf W decomp
  have hdecomp_nn : 0 ≤ ((E1 * decomp).trace).re := by
    dsimp only [decomp]
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    refine add_nonneg ?_ ?_
    · rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      set Fj : Matrix (Fin 3) (Fin 3) ℂ :=
        Matrix.diagonal ![(f j 6 : ℂ), (f j (299 / 50) : ℂ), (f j 2 : ℂ)]
      have hFj_h : Fj.IsHermitian := by
        rw [Matrix.IsHermitian]; ext a b; fin_cases a <;> fin_cases b <;>
          simp [Fj, Matrix.diagonal, Matrix.conjTranspose_apply]
      have hFjE : Fj * E1 = (f j 6 : ℂ) • E1 := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [Fj, E1, Matrix.diagonal, Matrix.mul_apply]
      have hFj_le : ((f j 6 : ℂ) • 1 - Fj).PosSemidef := by
        have h1 : 0 ≤ f j 6 - f j (299 / 50) := sub_nonneg.mpr (hf j (by norm_num))
        have h2 : 0 ≤ f j 6 - f j 2 := sub_nonneg.mpr (hf j (by norm_num))
        let Dsqrt : Matrix (Fin 3) (Fin 3) ℂ :=
          Matrix.diagonal ![0, (Real.sqrt (f j 6 - f j (299 / 50)) : ℂ), (Real.sqrt (f j 6 - f j 2) : ℂ)]
        have hfac : (f j 6 : ℂ) • 1 - Fj = Dsqrtᴴ * Dsqrt := by
          rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
          ext a b; fin_cases a <;> fin_cases b <;>
            simp [Fj, Matrix.diagonal, ← Complex.ofReal_mul, Real.mul_self_sqrt h1,
              Real.mul_self_sqrt h2]
        rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self Dsqrt
      have hlem := zhang_lemma23_top_proj_nonneg hFj_h hXh hE1_h hE1_2 hFjE hFj_le
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (hc j) hlem
    · rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_nonneg fun q _ => ?_
      have htr : (E1 * ((W q)ᴴ * W q)).trace = ((W q * E1)ᴴ * (W q * E1)).trace := by
        rw [Matrix.conjTranspose_mul, hE1_h.eq]
        calc (E1 * ((W q)ᴴ * W q)).trace = (E1 * (E1 * (W q)ᴴ * W q)).trace := by
              simp only [← Matrix.mul_assoc, hE1_2]
          _ = (E1 * (W q)ᴴ * W q * E1).trace := Matrix.trace_mul_comm _ _
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [htr]
      exact frobSq_nonneg (W q * E1)
  constructor
  · intro heq; rw [heq] at hdecomp_nn; linarith
  · intro heq; rw [heq] at hdecomp_nn; linarith

end ZhangProp51AndThm53Refutation

/-! ## Concrete Non-Vacuity Witness -/

example :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![3, 1, 0; 1, 3, 1; 0, 1, 1]
    let B : Matrix (Fin 3) (Fin 3) ℂ := !![3, -1, 0; -1, (149 / 50 : ℂ), -1; 0, -1, 1]
    A.PosDef ∧ B.PosDef := by
  have h := zhang_thm53_commutator_sos_nonexistence_k5_k6
  exact ⟨h.1, h.2.1⟩

end MatrixInequalities
