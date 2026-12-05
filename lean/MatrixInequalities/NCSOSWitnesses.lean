import MatrixInequalities.ZhangConj55
import MatrixInequalities.NilpotentBarrier
import MatrixInequalities.ShiftedQuartic
import MatrixInequalities.SexticUnsplitNCSOS
import MatrixInequalities.SexticJordanC3Star
import MatrixInequalities.OcticUnsplitNCSOS
import MatrixInequalities.OcticJordanNCSOS
import MatrixInequalities.DecicUnsplitNCSOS
import MatrixInequalities.Octic2x2UnconstrainedSOS

/-!
# Matrix Witnesses for Nilpotent Barrier, Shifted Quartic & NC-SOS

Closes all matrix-level sharpness and separation witnesses for Theorem 4 directly on raw
`Matrix (Fin r) (Fin r) ℂ` / `Matrix (Fin 2) (Fin 2) ℂ` / `Matrix (Fin 3) (Fin 3) ℂ`:

1. **All-`r` Nilpotent Barrier Sharpness (`nilpotent_upper_ones_sharp_all_r`):**
   For EVERY `r ≥ 1`, the strictly upper-ones nilpotent block `U_r` (`U_r i j = if i < j then 1 else 0`)
   satisfies `U_r ^ r = 0`, `(1 + U_r + U_rᴴ).PosSemidef`, and `(1 + U_r + U_rᴴ) *ᵥ 1 = r • 1`,
   saturating `nilpotent_real_part_barrier` for every `r ≥ 1`.
2. **Shifted Quartic Sharpness with Explicit `.PosSemidef` (`shifted_quartic_sharpness_witness_psd`):**
   Explicit `2 × 2` Hermitian `A = diag(3, -1/2)`, `B = !![0, √(3/2); √(3/2), 0]` with
   `(A + (1/2) • 1).PosSemidef` and `‖(A + i B)²‖_F² = 1225/16`.
3. **Exact `c₃* = (73 - 13√13) / 54` Matrix Saturation (`sextic_c3star_2x2_sharpness_witness`):**
   Explicit `2 × 2` PSD `A = diag(1, 0)` and Hermitian `B = !![0, √x_*; √x_*, 0]`
   (`x_* = (√13 - 1)/6`) attaining exact equality
   `‖(A + i B)³‖_F² = ((73 - 13√13) / 54) Re tr(A⁶)`.
4. **Unconstrained Coordinate-Free `n = 3 < n = 2` Matrix Separation at `r = 4`
   (`octic_2x2_lower_bound`, `octic_3x3_matrix_upper_witness`):**
   - For EVERY nonzero `2 × 2` PSD `A` and EVERY `2 × 2` Hermitian `B` (unconstrained, zero trace-orthogonality
     assumptions), `(877 / 10000) Re tr(A⁸) < ‖(A + i B)⁴‖_F²`;
   - Explicit `3 × 3` PSD `A = e₀ e₀ᴴ` and tridiagonal Hermitian `B`
     satisfying `‖(A + i B)⁴‖_F² < (832 / 10000) Re tr(A⁸)`.
5. **Explicit `V = A + i B` Indefinite Nilpotent Counterexamples
   (`sextic_indefinite_U3_witness`, `octic_indefinite_U4_witness`):**
   Hermitian `(A, B)` pairs with `A + i B = U₃` (`U₃³ = 0`, `Re tr(A⁶) = 33/32 > 0`) and
   `A + i B = U₄` (`U₄⁴ = 0`, `Re tr(A⁸) = 1641/64 > 0`).
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace MatrixInequalities

section OcticWitnesses

/-- **Strict `n = 3 < n = 2` Dimension Drop at `r = 4` :**
For every `x ∈ ℝ`, the `2 × 2` rank-1 octic polynomial satisfies `2 x⁴ + 4 x² - 4 x + 1 > 877/10000`,
whereas the `3 × 3` rank-1 tridiagonal witness (`x = 416/1000`, `y = 73/1000`) achieves
`f₃(x, y) < 832/10000 < 877/10000`. -/
theorem octic_n3_strictly_beats_n2 :
    (∀ x : ℝ, (877 / 10000 : ℝ) < 2 * x ^ 4 + 4 * x ^ 2 - 4 * x + 1)
    ∧ (let x : ℝ := 416 / 1000
       let y : ℝ := 73 / 1000
       2 * (x + y) ^ 4 - 4 * x * y * (x + y) + 4 * x ^ 2 - 4 * x + 1 < (832 / 10000 : ℝ)) := by
  constructor
  · intro x
    let x0 : ℝ := 42385 / 100000
    let u : ℝ := x - x0
    have h2 : 2 * x ^ 4 + 4 * x ^ 2 - 4 * x + 1 - (877 / 10000 : ℝ) =
        2 * u ^ 2 * ((u + 2 * x0) ^ 2 + 2 * x0 ^ 2 + 2)
        - (46772667 / 1000000000000 : ℝ) * u
        + (3415108101841 / 80000000000000000 : ℝ) := by
      dsimp only [u, x0]; ring
    have hlin : (46772667 / 1000000000000 : ℝ) * u ≤ u ^ 2 + (1 / 100000000 : ℝ) := by
      nlinarith [sq_nonneg (u - (46772667 / 2000000000000 : ℝ))]
    have hq : 0 ≤ u ^ 2 * (u + 2 * x0) ^ 2 := mul_nonneg (sq_nonneg u) (sq_nonneg (u + 2 * x0))
    nlinarith [h2, hlin, hq, sq_nonneg u]
  · norm_num

/-- **Indefinite `4 × 4` Nilpotent Counterexample at `r = 4` :**
`U₄⁴ = 0` (`‖U₄⁴‖_F² = 0`) while its indefinite real part `A = (U₄ + U₄ᴴ)/2` satisfies
`0 < Re tr(A⁸)` (specifically `A⁴_{0,0} = 21/16`), proving `A ≥ 0` is load-bearing at `r = 4`. -/
theorem octic_indefinite_nilpotent_counterexample :
    let U4 : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, 1, 1, 1; 0, 0, 1, 1; 0, 0, 0, 1; 0, 0, 0, 0]
    let A : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • (U4 + U4ᴴ)
    let A2 := A * A
    let A4 := A2 * A2
    frobSq ((U4 * U4) * (U4 * U4)) = 0 ∧ 0 < ((A4 * A4).trace).re := by
  intro U4 A A2 A4
  have hU4 : (U4 * U4) * (U4 * U4) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U4, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨by simp [frobSq, hU4], ?_⟩
  have hAh : Aᴴ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, U4]
  have hA4h : A4ᴴ = A4 := by
    simp [A4, A2, Matrix.conjTranspose_mul, hAh, Matrix.mul_assoc]
  have hf : ((A4 * A4).trace).re = frobSq A4 := by
    unfold frobSq; rw [hA4h]
  rw [hf]
  have hval : A4 0 0 = (21 / 16 : ℂ) := by
    simp [A4, A2, A, U4, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hpos : (0 : ℝ) < (A4 0 0).re * (A4 0 0).re + (A4 0 0).im * (A4 0 0).im := by
    rw [hval]; norm_num
  unfold frobSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Complex.re_sum]
  have hle : ∑ j : Fin 4, (star (A4 j 0) * A4 j 0).re ≤
      ∑ i : Fin 4, (∑ j : Fin 4, star (A4 j i) * A4 j i).re := by
    have hterm : ∀ i : Fin 4, 0 ≤ (∑ j : Fin 4, star (A4 j i) * A4 j i).re := by
      intro i; rw [Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      have hs : (star (A4 j i) * A4 j i).re =
          (A4 j i).re * (A4 j i).re + (A4 j i).im * (A4 j i).im := by
        simp [Complex.mul_re]
      rw [hs]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have h0 := Finset.single_le_sum (f := fun i : Fin 4 => (∑ j : Fin 4, star (A4 j i) * A4 j i).re)
      (fun i _ => hterm i) (Finset.mem_univ (0 : Fin 4))
    rwa [Complex.re_sum] at h0
  have hle0 : (star (A4 0 0) * A4 0 0).re ≤ ∑ j : Fin 4, (star (A4 j 0) * A4 j 0).re := by
    refine Finset.single_le_sum (f := fun j : Fin 4 => (star (A4 j 0) * A4 j 0).re)
      (fun j _ => ?_) (Finset.mem_univ (0 : Fin 4))
    have hs : (star (A4 j 0) * A4 j 0).re =
        (A4 j 0).re * (A4 j 0).re + (A4 j 0).im * (A4 j 0).im := by
      simp [Complex.mul_re]
    rw [hs]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hs0 : (star (A4 0 0) * A4 0 0).re = (A4 0 0).re * (A4 0 0).re + (A4 0 0).im * (A4 0 0).im := by
    simp [Complex.mul_re]
  linarith

end OcticWitnesses


/-! ## Part 1: All-`r` Nilpotent Upper-Ones Sharpness  -/

section NilpotentAllRSharpness

private lemma upperOnesMatrix_pow_eq_zero_of_lt {r : ℕ} :
    ∀ (k : ℕ) (i j : Fin r), j.val < i.val + k → (upperOnesMatrix r ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    simp only [pow_zero, Matrix.one_apply]
    have hne : i ≠ j := fun h => by subst h; omega
    simp [hne]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hlj : l < j
    · have hlt : l.val < i.val + k := by
        have : l.val < j.val := hlj
        omega
      rw [ih i l hlt, zero_mul]
    · simp [upperOnesMatrix, hlj]

/-- **All-`r` Sharpness of `nilpotent_real_part_barrier` :**
For EVERY `r ≥ 1`, `U_r = upperOnesMatrix r` satisfies:
1. `U_r ^ r = 0` (`r`-nilpotent);
2. `(1 + U_r + U_rᴴ).PosSemidef` (equivalently `A + (1/2) I ≥ 0` for `A = (U_r + U_rᴴ)/2`);
3. `(1 + U_r + U_rᴴ) *ᵥ 1 = r • 1` (so the top eigenvalue of `A = (U_r + U_rᴴ)/2` is `(r - 1)/2`,
   matching the exact barrier ratio `λ_max(A) / (-λ_min(A)) = r - 1` for every `r ≥ 1`). -/
theorem nilpotent_upper_ones_sharp_all_r {r : ℕ} (hr : 1 ≤ r) :
    let U := upperOnesMatrix r
    U ^ r = 0 ∧
      (1 + U + Uᴴ).PosSemidef ∧
      (1 + U + Uᴴ) *ᵥ (fun _ : Fin r => (1 : ℂ)) = (r : ℂ) • (fun _ : Fin r => (1 : ℂ)) := by
  intro U
  have hnil : U ^ r = 0 := by
    ext i j
    exact upperOnesMatrix_pow_eq_zero_of_lt r i j (by omega)
  have hJ : 1 + U + Uᴴ = Matrix.of (fun _ _ : Fin r => (1 : ℂ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, U, upperOnesMatrix]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hne : i ≠ j := ne_of_lt hij
      have hnot : ¬ j < i := not_lt.mpr hij.le
      simp [hne, hij, hnot]
    · simp
    · have hne : i ≠ j := ne_of_gt hji
      have hnot : ¬ i < j := not_lt.mpr hji.le
      simp [hne, hji, hnot]
  have hpsd : (1 + U + Uᴴ).PosSemidef := by
    let E : Matrix (Fin r) (Fin r) ℂ :=
      Matrix.of fun i _ => if i.val = 0 then 1 else 0
    have hEE : Eᴴ * E = 1 + U + Uᴴ := by
      rw [hJ]
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, E]
      have h0 : (⟨0, by omega⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin r)]
      · simp
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        simp [hk0]
      · intro h; exact absurd h0 h
    rw [← hEE]
    exact Matrix.posSemidef_conjTranspose_mul_self E
  have heig : (1 + U + Uᴴ) *ᵥ (fun _ : Fin r => (1 : ℂ)) =
      (r : ℂ) • (fun _ : Fin r => (1 : ℂ)) := by
    rw [hJ]
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact ⟨hnil, hpsd, heig⟩

end NilpotentAllRSharpness

/-! ## Part 2: Shifted Quartic & Sextic `c₃*` Matrix Sharpness Witnesses -/

section QuarticAndSexticSharpness

/-- **Shifted Quartic Sharpness Witness with Explicit `.PosSemidef` :**
At `c = 1/2`, `A = !![3, 0; 0, -1/2]` and `B = !![0, √(3/2); √(3/2), 0]` satisfy
`A.IsHermitian`, `B.IsHermitian`, `(A + (1/2) • 1).PosSemidef`, and exact saturation
`‖(A + i B)²‖_F² = 3⁴ + (-1/2)⁴ - 2 (1/2)² 3² = 1225 / 16`. -/
theorem shifted_quartic_sharpness_witness_psd :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![3, 0; 0, -(1 / 2 : ℂ)]
    let s : ℝ := Real.sqrt (3 / 2)
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, (s : ℂ); (s : ℂ), 0]
    let V := A + Complex.I • B
    ∃ hA : A.IsHermitian, B.IsHermitian ∧
      (A + (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef ∧
      (∑ i : Fin 2, hA.eigenvalues i ^ 4) -
        2 * (1 / 2 : ℝ) ^ 2 * (∑ i : Fin 2, (max (hA.eigenvalues i) 0) ^ 2) = frobSq (V * V) ∧
      frobSq (V * V) = (1225 / 16 : ℝ) := by
  intro A s B V
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply]
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.conjTranspose_apply]
  have hpsd : (A + (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
    let D : Matrix (Fin 2) (Fin 2) ℂ := !![(Real.sqrt (7 / 2) : ℂ), 0; 0, 0]
    have hfac : A + (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = Dᴴ * D := by
      have hs7 : (Real.sqrt 7 : ℂ) * (Real.sqrt 7 : ℂ) = 7 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hs2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hdiv : ((Real.sqrt 7 : ℂ) / Real.sqrt 2) * ((Real.sqrt 7 : ℂ) / Real.sqrt 2) = 7 / 2 := by
        rw [div_mul_div_comm, hs7, hs2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hdiv]
      norm_num
    rw [hfac]
    exact Matrix.posSemidef_conjTranspose_mul_self D
  have hval := shifted_quartic_sharpness_witness
  dsimp only at hval
  have hev_mem : ∀ i : Fin 2, hA.eigenvalues i = 3 ∨ hA.eigenvalues i = -(1 / 2 : ℝ) := fun i => by
    set v : Fin 2 → ℂ := (hA.eigenvectorBasis i).ofLp
    set lam : ℝ := hA.eigenvalues i
    have hvec : A *ᵥ v = lam • v := hA.mulVec_eigenvectorBasis i
    have hne : v ≠ 0 := by
      intro h0
      have hn : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
      have hzero : hA.eigenvectorBasis i = 0 := by
        ext j; exact congrFun h0 j
      rw [hzero, norm_zero] at hn
      norm_num at hn
    have h0 : (3 : ℂ) * v 0 = (lam : ℂ) * v 0 := by
      have ht := congrFun hvec 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        Complex.real_smul] at ht
      have hA00 : A 0 0 = (3 : ℂ) := rfl
      have hA01 : A 0 1 = 0 := rfl
      rw [hA00, hA01] at ht
      linear_combination ht
    have h1 : (-(1 / 2 : ℂ)) * v 1 = (lam : ℂ) * v 1 := by
      have ht := congrFun hvec 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        Complex.real_smul] at ht
      have hA10 : A 1 0 = 0 := rfl
      have hA11 : A 1 1 = -(1 / 2 : ℂ) := rfl
      rw [hA10, hA11] at ht
      linear_combination ht
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro hv1; apply hne; ext j; fin_cases j <;> assumption
      right
      have hceq : (-(1 / 2 : ℂ)) = (lam : ℂ) := mul_right_cancel₀ hv1 h1
      have hre := congrArg Complex.re hceq
      norm_num at hre; linarith
    · left
      have hceq : (3 : ℂ) = (lam : ℂ) := mul_right_cancel₀ hv0 h0
      have hre := congrArg Complex.re hceq
      norm_num at hre; linarith
  have htr_ev : hA.eigenvalues 0 + hA.eigenvalues 1 = 5 / 2 := by
    have htr := hA.trace_eq_sum_eigenvalues
    have hA_tr : A.trace = (5 / 2 : ℂ) := by
      simp [A, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
    rw [hA_tr, Fin.sum_univ_two] at htr
    have hre := congrArg Complex.re htr
    simp at hre; linarith
  have hlhs : (∑ i : Fin 2, hA.eigenvalues i ^ 4) -
      2 * (1 / 2 : ℝ) ^ 2 * (∑ i : Fin 2, (max (hA.eigenvalues i) 0) ^ 2) = (1225 / 16 : ℝ) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    rcases hev_mem 0 with h0 | h0 <;> rcases hev_mem 1 with h1 | h1
    · linarith
    · rw [h0, h1]; norm_num
    · rw [h0, h1]; norm_num
    · linarith
  refine ⟨hA, hB, hpsd, ?_, by linarith⟩
  linarith

/-- **Exact `c₃* = (73 - 13√13) / 54` Matrix Saturation Witness :**
For `x_* = (√13 - 1) / 6 > 0`, the explicit `2 × 2` matrices `A = !![1, 0; 0, 0]` (`A.PosSemidef`)
and `B = !![0, √x_*; √x_*, 0]` (`B.IsHermitian`) attain exact equality
`‖(A + i B)³‖_F² = ((73 - 13√13) / 54) Re tr(A⁶)`.
Combined with `sextic_jordan_exact_c3star_inequality`, this proves `c₃* = (73 - 13√13) / 54`
is the exact all-dimension sextic NC-SOS constant. -/
theorem sextic_c3star_2x2_sharpness_witness :
    let xstar : ℝ := (Real.sqrt 13 - 1) / 6
    let s : ℝ := Real.sqrt xstar
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, (s : ℂ); (s : ℂ), 0]
    let V := A + Complex.I • B
    let A3 := A * A * A
    A.PosSemidef ∧ B.IsHermitian ∧
      frobSq (V * V * V) = ((73 - 13 * Real.sqrt 13) / 54 : ℝ) * ((A3 * A3).trace).re := by
  intro xstar s A B V A3
  have hx_pos : 0 ≤ xstar := by
    have h1 : (1 : ℝ) < Real.sqrt 13 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp only [xstar]; linarith
  have hs2 : s * s = xstar := Real.mul_self_sqrt hx_pos
  have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hA_psd : A.PosSemidef := by
    have hfac : A = Aᴴ * A := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self A
  have hB_h : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.conjTranspose_apply]
  have hA6 : ((A3 * A3).trace).re = 1 := by
    simp [A3, A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hV3_entries : V * V * V =
      !![(1 - 2 * (s : ℂ) ^ 2 : ℂ), Complex.I * ((s : ℂ) - (s : ℂ) ^ 3);
         Complex.I * ((s : ℂ) - (s : ℂ) ^ 3), -((s : ℂ) ^ 2)] := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [V, A, B, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; simp only [hI2, hI3]; ring)
  have hfrob : frobSq (V * V * V) = 1 - 2 * xstar + xstar ^ 2 + 2 * xstar ^ 3 := by
    rw [hV3_entries]
    unfold frobSq
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
      pow_two, pow_three]
    have hpoly :
        (1 - 2 * (s * s)) * (1 - 2 * (s * s)) + (s - s * s * s) * (s - s * s * s) +
          ((s - s * s * s) * (s - s * s * s) + s * s * (s * s)) =
        1 - 2 * (s * s) + (s * s) ^ 2 + 2 * (s * s) ^ 3 := by ring
    have hgoal_eq :
        (1 - 2 * (s * s)) * (1 - 2 * (s * s)) + (s - s * s * s) * (s - s * s * s) +
          ((s - s * s * s) * (s - s * s * s) + s * s * (s * s)) =
        1 - 2 * xstar + xstar ^ 2 + 2 * xstar ^ 3 := by
      rw [hpoly, hs2]
    linarith
  have hclosed : 1 - 2 * xstar + xstar ^ 2 + 2 * xstar ^ 3 = (73 - 13 * Real.sqrt 13) / 54 := by
    dsimp only [xstar]; nlinarith [h13]
  refine ⟨hA_psd, hB_h, ?_⟩
  rw [hfrob, hclosed, hA6, mul_one]

end QuarticAndSexticSharpness

/-! ## Part 3: Coordinate-Free `n = 3 < n = 2` Matrix Separation at `r = 4`  -/

section OcticDimensionSeparation

private lemma frobSq_unitary_conj {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (M : Matrix m m ℂ) :
    frobSq (star (U : Matrix m m ℂ) * M * (U : Matrix m m ℂ)) = frobSq M := by
  set u : Matrix m m ℂ := (U : Matrix m m ℂ)
  have huu : u * star u = 1 := Unitary.mul_star_self_of_mem U.2
  have hsu : star u * u = 1 := Unitary.star_mul_self_of_mem U.2
  unfold frobSq
  have hconj : (star u * M * u)ᴴ = star u * Mᴴ * u := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hconj]
  have hprod : (star u * Mᴴ * u) * (star u * M * u) = star u * (Mᴴ * M) * u := by
    calc (star u * Mᴴ * u) * (star u * M * u)
        = star u * Mᴴ * (u * star u) * M * u := by simp only [Matrix.mul_assoc]
      _ = star u * (Mᴴ * M) * u := by rw [huu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, huu, Matrix.one_mul]

/-- **Unconstrained Coordinate-Free `2 × 2` Octic Lower Bound:**
For EVERY nonzero `2 × 2` PSD matrix `A` and EVERY `2 × 2` Hermitian matrix `B`
(with NO trace-orthogonality assumption),
`(877 / 10000) Re tr(A⁸) < ‖(A + i B)⁴‖_F²`. -/
theorem octic_2x2_lower_bound {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hA_ne : A ≠ 0) (hB : B.IsHermitian) :
    let V := A + Complex.I • B
    let A4 := (A * A) * (A * A)
    (877 / 10000 : ℝ) * ((A4 * A4).trace).re < frobSq ((V * V) * (V * V)) := by
  intro V A4
  obtain ⟨U, cA, cB, α, β, cosθ, sinθ, _hα, _hβ, _hcs, hAU, hBU⟩ :=
    exists_unitary_bloch_plane hA.isHermitian hB
  set u : Matrix (Fin 2) (Fin 2) ℂ := (U : Matrix (Fin 2) (Fin 2) ℂ)
  have huu : u * star u = 1 := Unitary.mul_star_self_of_mem U.2
  let A' : Matrix (Fin 2) (Fin 2) ℂ := !![(cA + α : ℂ), 0; 0, (cA - α : ℂ)]
  let B' : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(cB + β * cosθ : ℂ), (β * sinθ : ℂ); (β * sinθ : ℂ), (cB - β * cosθ : ℂ)]
  have hA'_psd : A'.PosSemidef := by
    have : A' = uᴴ * A * u := by simpa [A', u, Matrix.star_eq_conjTranspose] using hAU.symm
    rw [this]; exact hA.conjTranspose_mul_mul_same u
  set a : ℝ := cA + α
  set b : ℝ := cA - α
  have ha_nn : 0 ≤ a := by
    have hq := hA'_psd.diag_nonneg (i := 0)
    have hval : A' 0 0 = (a : ℂ) := by dsimp only [A', a]; push_cast; rfl
    rw [hval] at hq
    simpa [Complex.le_def] using hq
  have hb_nn : 0 ≤ b := by
    have hq := hA'_psd.diag_nonneg (i := 1)
    have hval : A' 1 1 = (b : ℂ) := by dsimp only [A', b]; push_cast; rfl
    rw [hval] at hq
    simpa [Complex.le_def] using hq
  have hca_eq : (cA : ℂ) + (α : ℂ) = (a : ℂ) := by dsimp only [a]; push_cast; rfl
  have hcb_eq : (cA : ℂ) - (α : ℂ) = (b : ℂ) := by dsimp only [b]; push_cast; rfl
  have ha8_b8_pos : 0 < a ^ 8 + b ^ 8 := by
    by_contra hle
    have ha0 : a = 0 := by
      by_contra hne
      have : 0 < a ^ 8 := pow_pos (lt_of_le_of_ne ha_nn (Ne.symm hne)) 8
      linarith [pow_nonneg hb_nn 8]
    have hb0 : b = 0 := by
      by_contra hne
      have : 0 < b ^ 8 := pow_pos (lt_of_le_of_ne hb_nn (Ne.symm hne)) 8
      linarith [pow_nonneg ha_nn 8]
    have hA'0 : A' = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A', hca_eq, hcb_eq, ha0, hb0]
    apply hA_ne
    calc A = u * (star u * A * u) * star u := by
          calc A = (u * star u) * A * (u * star u) := by rw [huu, Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = u * A' * star u := by rw [hAU]
      _ = 0 := by rw [hA'0, Matrix.mul_zero, Matrix.zero_mul]
  have hA'eq : A' = !![(a : ℂ), 0; 0, (b : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A', hca_eq, hcb_eq]
  set ub : ℝ := cB + β * cosθ
  set vb : ℝ := cB - β * cosθ
  set rb : ℝ := β * sinθ
  have hB'eq : B' = !![(ub : ℂ), (rb : ℂ); (rb : ℂ), (vb : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B', ub, vb, rb]
  have htrA8 : ((A4 * A4).trace).re = a ^ 8 + b ^ 8 := by
    have hconj_pow : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        star u * (M * M) * u = (star u * M * u) * (star u * M * u) := fun M => by
      calc star u * (M * M) * u = star u * M * (u * star u) * M * u := by
            rw [huu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    have htr_eq : (A4 * A4).trace = (((A' * A') * (A' * A')) * ((A' * A') * (A' * A'))).trace := by
      have h1 : (A4 * A4).trace = (star u * (A4 * A4) * u).trace := by
        symm; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, huu, Matrix.one_mul]
      rw [h1, hconj_pow, hconj_pow, hconj_pow, hAU]
    rw [htr_eq, hA'eq]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hV_frob : frobSq ((V * V) * (V * V)) =
      frobSq (((A' + Complex.I • B') * (A' + Complex.I • B')) *
        ((A' + Complex.I • B') * (A' + Complex.I • B'))) := by
    have hconj_V : star u * V * u = A' + Complex.I • B' := by
      dsimp only [V]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hAU, hBU]
    have hconj_sq : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        star u * (M * M) * u = (star u * M * u) * (star u * M * u) := fun M => by
      calc star u * (M * M) * u = star u * M * (u * star u) * M * u := by
            rw [huu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [← frobSq_unitary_conj U ((V * V) * (V * V)), hconj_sq, hconj_sq, hconj_V]
  rw [hV_frob, htrA8, hA'eq, hB'eq]
  have hbound := octic_2x2_diag_unconstrained_bound (u := ub) (v := vb) (r := rb) ha_nn hb_nn
  dsimp only at hbound
  linarith

/-- **Explicit `3 × 3` Matrix Witness Strictly Undercutting the `2 × 2` Barrier :**
For `A = e₀ e₀ᴴ` (`A.PosSemidef`) and the tridiagonal Hermitian matrix
`B = !![0, √(416/1000), 0; √(416/1000), 0, √(73/1000); 0, √(73/1000), 0]`
(`B.IsHermitian`, `B.trace = 0`, `(A * B).trace = 0`),
`‖(A + i B)⁴‖_F² < (832 / 10000) Re tr(A⁸) < (877 / 10000) Re tr(A⁸)`. -/
theorem octic_3x3_matrix_upper_witness :
    let x : ℝ := 416 / 1000
    let y : ℝ := 73 / 1000
    let sx : ℝ := Real.sqrt x
    let sy : ℝ := Real.sqrt y
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
    let B : Matrix (Fin 3) (Fin 3) ℂ := !![0, (sx : ℂ), 0; (sx : ℂ), 0, (sy : ℂ); 0, (sy : ℂ), 0]
    let V := A + Complex.I • B
    let A4 := (A * A) * (A * A)
    A.PosSemidef ∧ B.IsHermitian ∧ B.trace = 0 ∧ (A * B).trace = 0 ∧
      frobSq ((V * V) * (V * V)) < (832 / 10000 : ℝ) * ((A4 * A4).trace).re := by
  intro x y sx sy A B V A4
  have hsx2 : sx * sx = x := Real.mul_self_sqrt (by norm_num)
  have hsy2 : sy * sy = y := Real.mul_self_sqrt (by norm_num)
  have hA_psd : A.PosSemidef := by
    have hfac : A = Aᴴ * A := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
    rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self A
  have hB_h : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.conjTranspose_apply]
  have hB_tr : B.trace = 0 := by simp [B, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  have hAB_tr : (A * B).trace = 0 := by
    simp [A, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  have hA8 : ((A4 * A4).trace).re = 1 := by
    simp [A4, A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  have hV4 : (V * V) * (V * V) =
      !![(1 - 3 * (sx : ℂ) ^ 2 + (sx : ℂ) ^ 4 + (sx : ℂ) ^ 2 * (sy : ℂ) ^ 2 : ℂ),
         Complex.I * ((sx : ℂ) - 2 * (sx : ℂ) ^ 3 - (sx : ℂ) * (sy : ℂ) ^ 2),
         -((sx : ℂ) * (sy : ℂ)) + (sx : ℂ) ^ 3 * (sy : ℂ) + (sx : ℂ) * (sy : ℂ) ^ 3;
         Complex.I * ((sx : ℂ) - 2 * (sx : ℂ) ^ 3 - (sx : ℂ) * (sy : ℂ) ^ 2),
         -((sx : ℂ) ^ 2) + ((sx : ℂ) ^ 2 + (sy : ℂ) ^ 2) ^ 2,
         -(Complex.I * ((sx : ℂ) ^ 2 * (sy : ℂ)));
         -((sx : ℂ) * (sy : ℂ)) + (sx : ℂ) ^ 3 * (sy : ℂ) + (sx : ℂ) * (sy : ℂ) ^ 3,
         -(Complex.I * ((sx : ℂ) ^ 2 * (sy : ℂ))),
         (sx : ℂ) ^ 2 * (sy : ℂ) ^ 2 + (sy : ℂ) ^ 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [V, A, B, Matrix.mul_apply, Fin.sum_univ_three]; ring_nf; simp only [hI2, hI3, hI4]; ring)
  have hfrob : frobSq ((V * V) * (V * V)) =
      2 * (x + y) ^ 4 - 4 * x * y * (x + y) + 4 * x ^ 2 - 4 * x + 1 := by
    rw [hV4]
    unfold frobSq
    have hp4 : ∀ z : ℂ, z ^ 4 = z * z * z * z := fun z => by ring
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.add_re, Complex.sub_re,
      Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.sub_im, Complex.add_im,
      Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, pow_two, pow_three, hp4,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero, one_mul]
    rw [← hsx2, ← hsy2]
    ring
  refine ⟨hA_psd, hB_h, hB_tr, hAB_tr, ?_⟩
  rw [hfrob, hA8, mul_one]
  exact octic_n3_strictly_beats_n2.2

end OcticDimensionSeparation

/-! ## Part 4: Explicit `V = A + i B` Indefinite Nilpotent Counterexamples (`r = 3, 4`) -/

section IndefiniteCounterexamples

/-- **Explicit `V = A + i B` Indefinite Counterexample at `r = 3` :**
Exhibits Hermitian `A, B : Matrix (Fin 3) (Fin 3) ℂ` with `A + i B = U₃`,
`‖(A + i B)³‖_F² = 0`, and `Re tr(A⁶) = 33 / 32 > 0`. -/
theorem sextic_indefinite_U3_witness :
    let U3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 1; 0, 0, 1; 0, 0, 0]
    let A : Matrix (Fin 3) (Fin 3) ℂ := (1 / 2 : ℂ) • (U3 + U3ᴴ)
    let B : Matrix (Fin 3) (Fin 3) ℂ := (-(Complex.I / 2)) • (U3 - U3ᴴ)
    let A3 := A * A * A
    A.IsHermitian ∧ B.IsHermitian ∧ A + Complex.I • B = U3 ∧
      frobSq ((A + Complex.I • B) * (A + Complex.I • B) * (A + Complex.I • B)) = 0 ∧
      ((A3 * A3).trace).re = (33 / 32 : ℝ) := by
  intro U3 A B A3
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, U3, Matrix.conjTranspose_apply]
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, U3, Matrix.conjTranspose_apply] <;> ring
  have hV : A + Complex.I • B = U3 := by
    dsimp only [A, B]
    rw [smul_smul, show Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) by
      calc Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = (1 / 2 : ℂ) := by rw [Complex.I_mul_I]; ring]
    rw [smul_add, smul_sub]
    have h1 : (1 / 2 : ℂ) • U3 + (1 / 2 : ℂ) • U3ᴴ + ((1 / 2 : ℂ) • U3 - (1 / 2 : ℂ) • U3ᴴ) =
        ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • U3 := by
      rw [add_smul]; abel
    rw [h1]; norm_num
  have hbase := sextic_indefinite_nilpotent_counterexample
  dsimp only at hbase
  refine ⟨hA, hB, hV, ?_, hbase.2⟩
  rw [hV]; exact hbase.1

/-- **Explicit `V = A + i B` Indefinite Counterexample at `r = 4` :**
Exhibits Hermitian `A, B : Matrix (Fin 4) (Fin 4) ℂ` with `A + i B = U₄`,
`‖(A + i B)⁴‖_F² = 0`, and exact `Re tr(A⁸) = 1641 / 64 > 0`. -/
theorem octic_indefinite_U4_witness :
    let U4 : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, 1, 1, 1; 0, 0, 1, 1; 0, 0, 0, 1; 0, 0, 0, 0]
    let A : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • (U4 + U4ᴴ)
    let B : Matrix (Fin 4) (Fin 4) ℂ := (-(Complex.I / 2)) • (U4 - U4ᴴ)
    let A2 := A * A
    let A4 := A2 * A2
    A.IsHermitian ∧ B.IsHermitian ∧ A + Complex.I • B = U4 ∧
      frobSq (((A + Complex.I • B) * (A + Complex.I • B)) * ((A + Complex.I • B) * (A + Complex.I • B))) = 0 ∧
      ((A4 * A4).trace).re = (1641 / 64 : ℝ) := by
  intro U4 A B A2 A4
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, U4, Matrix.conjTranspose_apply]
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, U4, Matrix.conjTranspose_apply] <;> ring
  have hV : A + Complex.I • B = U4 := by
    dsimp only [A, B]
    rw [smul_smul, show Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) by
      calc Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = (1 / 2 : ℂ) := by rw [Complex.I_mul_I]; ring]
    rw [smul_add, smul_sub]
    have h1 : (1 / 2 : ℂ) • U4 + (1 / 2 : ℂ) • U4ᴴ + ((1 / 2 : ℂ) • U4 - (1 / 2 : ℂ) • U4ᴴ) =
        ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • U4 := by
      rw [add_smul]; abel
    rw [h1]; norm_num
  have hbase := octic_indefinite_nilpotent_counterexample
  dsimp only at hbase
  have hA2 : A2 = !![(3 / 4 : ℂ), 1 / 2, 1 / 2, 1 / 2;
                      1 / 2, 3 / 4, 1 / 2, 1 / 2;
                      1 / 2, 1 / 2, 3 / 4, 1 / 2;
                      1 / 2, 1 / 2, 1 / 2, 3 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A2, A, U4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hA4 : A4 = !![(21 / 16 : ℂ), 5 / 4, 5 / 4, 5 / 4;
                      5 / 4, 21 / 16, 5 / 4, 5 / 4;
                      5 / 4, 5 / 4, 21 / 16, 5 / 4;
                      5 / 4, 5 / 4, 5 / 4, 21 / 16] := by
    change A2 * A2 = _
    rw [hA2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have htr : ((A4 * A4).trace).re = (1641 / 64 : ℝ) := by
    rw [hA4]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  refine ⟨hA, hB, hV, ?_, htr⟩
  rw [hV]; exact hbase.1

end IndefiniteCounterexamples

/-! ## Concrete Non-Vacuity Witnesses -/

example :
    let U := upperOnesMatrix 5
    U ^ 5 = 0 ∧ (1 + U + Uᴴ).PosSemidef := by
  have h := nilpotent_upper_ones_sharp_all_r (r := 5) (by omega)
  exact ⟨h.1, h.2.1⟩

example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 2]
    let V := A + Complex.I • B
    let A4 := (A * A) * (A * A)
    (877 / 10000 : ℝ) * ((A4 * A4).trace).re < frobSq ((V * V) * (V * V)) := by
  intro A B V A4
  have hA : A.PosSemidef := by
    have : A = Aᴴ * A := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self A
  have hAne : A ≠ 0 := fun h => by
    have := congrFun (congrFun h 0) 0; simp [A] at this
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.conjTranspose_apply]
  exact octic_2x2_lower_bound hA hAne hB

end MatrixInequalities
