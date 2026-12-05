import MatrixInequalities.ZhangConj55
import MatrixInequalities.NilpotentBarrier
import MatrixInequalities.ShiftedQuartic
import MatrixInequalities.SexticUnsplitNCSOS
import MatrixInequalities.SexticJordanC3Star
import MatrixInequalities.OcticUnsplitNCSOS
import MatrixInequalities.OcticJordanNCSOS
import MatrixInequalities.DecicUnsplitNCSOS

/-!
# Matrix Witnesses for Nilpotent Barrier, Shifted Quartic & NC-SOS

Closes all matrix-level sharpness and separation witnesses for (Theorems 1.1–1.3) and
(Theorems 1.1–2.4) directly on raw `Matrix (Fin r) (Fin r) ℂ` / `Matrix (Fin 2) (Fin 2) ℂ` /
`Matrix (Fin 3) (Fin 3) ℂ`:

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
4. **Coordinate-Free `n = 3 < n = 2` Matrix Separation at `r = 4`
   (`octic_2x2_trace_orth_lower_bound`, `octic_3x3_matrix_upper_witness`):**
   - For EVERY `2 × 2` PSD `A ≠ 0` and EVERY `2 × 2` Hermitian `B` with `B.trace = 0` and
     `(A * B).trace = 0`, `(877 / 10000) Re tr(A⁸) < ‖(A + i B)⁴‖_F²`;
   - Explicit `3 × 3` PSD `A = e₀ e₀ᴴ` and tridiagonal Hermitian `B` (`B.trace = 0`,
     `(A * B).trace = 0`) satisfying `‖(A + i B)⁴‖_F² < (832 / 10000) Re tr(A⁸)`.
5. **Explicit `V = A + i B` Indefinite Nilpotent Counterexamples
   (`sextic_indefinite_U3_witness`, `octic_indefinite_U4_witness`):**
   Hermitian `(A, B)` pairs with `A + i B = U₃` (`U₃³ = 0`, `Re tr(A⁶) = 33/32 > 0`) and
   `A + i B = U₄` (`U₄⁴ = 0`, `0 < Re tr(A⁸)`).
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

/-- The `r × r` strictly upper-ones matrix `U_r` (`(U_r)_{i,j} = 1` if `i < j`, else `0`). -/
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
    A.IsHermitian ∧ B.IsHermitian ∧ (A + (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef ∧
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
  refine ⟨hA, hB, hpsd, ?_⟩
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

private lemma frobSq_2x2_diag_offdiag_quartic (a b r : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), 0; 0, (b : ℂ)]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, (r : ℂ); (r : ℂ), 0]
    let V := A + Complex.I • B
    frobSq ((V * V) * (V * V)) =
      a ^ 8 + b ^ 8 + 2 * r ^ 8 + 8 * a * b * r ^ 6 +
        4 * r ^ 4 * (a ^ 4 + a ^ 2 * b ^ 2 + b ^ 4) +
        r ^ 2 * (-4 * a ^ 6 + 4 * a ^ 4 * b ^ 2 + 8 * a ^ 3 * b ^ 3 + 4 * a ^ 2 * b ^ 4 - 4 * b ^ 6) := by
  intro A B V
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  have hV4 : (V * V) * (V * V) =
      !![(a : ℂ) ^ 4 - (3 * a ^ 2 + 2 * a * b + b ^ 2 : ℂ) * (r : ℂ) ^ 2 + (r : ℂ) ^ 4,
         Complex.I * ((a + b : ℂ) * ((a ^ 2 + b ^ 2 : ℂ) * (r : ℂ) - 2 * (r : ℂ) ^ 3));
         Complex.I * ((a + b : ℂ) * ((a ^ 2 + b ^ 2 : ℂ) * (r : ℂ) - 2 * (r : ℂ) ^ 3)),
         (b : ℂ) ^ 4 - (a ^ 2 + 2 * a * b + 3 * b ^ 2 : ℂ) * (r : ℂ) ^ 2 + (r : ℂ) ^ 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [V, A, B, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; simp [hI2, hI3, hI4]; ring)
  rw [hV4]
  unfold frobSq
  have hp4 : ∀ z : ℂ, z ^ 4 = z * z * z * z := fun z => by ring
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, pow_two, pow_three, hp4]
  ring

private lemma frobSq_scalar_plus_I_herm_quartic {a β : ℝ} {B' : Matrix (Fin 2) (Fin 2) ℂ}
    (hB'2 : B' * B' = ((β ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hB'h : B'ᴴ = B') (hB'tr : B'.trace = 0) :
    let W := (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • B'
    frobSq ((W * W) * (W * W)) = 2 * (a ^ 2 + β ^ 2) ^ 4 := by
  intro W
  have hsq : ∀ x y : ℂ,
      (x • (1 : Matrix (Fin 2) (Fin 2) ℂ) + y • B') * (x • 1 + y • B') =
        (x * x + y * y * ((β ^ 2 : ℝ) : ℂ)) • 1 + (2 * x * y) • B' := fun x y => by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hB'2, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hV2 : W * W = ((a ^ 2 - β ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (((2 * a : ℝ) : ℂ) * Complex.I) • B' := by
    dsimp only [W]
    rw [hsq (a : ℂ) Complex.I]
    congr 1
    · congr 1; rw [Complex.I_mul_I]; push_cast; ring
    · congr 1; push_cast; ring
  set p : ℝ := (a ^ 2 - β ^ 2) ^ 2 - 4 * a ^ 2 * β ^ 2
  set q : ℝ := 4 * a * (a ^ 2 - β ^ 2)
  have hV4 : (W * W) * (W * W) =
      (p : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((q : ℂ) * Complex.I) • B' := by
    rw [hV2, hsq ((a ^ 2 - β ^ 2 : ℝ) : ℂ) (((2 * a : ℝ) : ℂ) * Complex.I)]
    congr 1
    · congr 1
      dsimp only [p]; push_cast
      calc ((a : ℂ) ^ 2 - (β : ℂ) ^ 2) * ((a : ℂ) ^ 2 - (β : ℂ) ^ 2) +
            2 * (a : ℂ) * Complex.I * (2 * (a : ℂ) * Complex.I) * (β : ℂ) ^ 2
          = ((a : ℂ) ^ 2 - (β : ℂ) ^ 2) ^ 2 +
            4 * (a : ℂ) ^ 2 * (β : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
        _ = ((a : ℂ) ^ 2 - (β : ℂ) ^ 2) ^ 2 - 4 * (a : ℂ) ^ 2 * (β : ℂ) ^ 2 := by
            rw [Complex.I_mul_I]; ring
    · congr 1; dsimp only [q]; push_cast; ring
  rw [hV4]
  unfold frobSq
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hB'h]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hB'2, smul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hB'tr, Fintype.card_fin, smul_zero,
    add_zero, zero_add]
  simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Nat.cast_ofNat, Complex.re_ofNat, Complex.im_ofNat]
  dsimp only [p, q]; ring

/-- **Coordinate-Free `2 × 2` Octic Lower Bound on Trace-Orthogonal Pairs :**
For EVERY nonzero `2 × 2` PSD matrix `A` and EVERY `2 × 2` Hermitian matrix `B` satisfying
`B.trace = 0` and `(A * B).trace = 0`,
`(877 / 10000) Re tr(A⁸) < ‖(A + i B)⁴‖_F²`. -/
theorem octic_2x2_trace_orth_lower_bound {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hA_ne : A ≠ 0) (hB : B.IsHermitian)
    (hB_tr : B.trace = 0) (hAB_tr : (A * B).trace = 0) :
    let V := A + Complex.I • B
    let A4 := (A * A) * (A * A)
    (877 / 10000 : ℝ) * ((A4 * A4).trace).re < frobSq ((V * V) * (V * V)) := by
  intro V A4
  obtain ⟨U, cA, cB, α, β, cosθ, sinθ, hα, _hβ, hcs, hAU, hBU⟩ :=
    exists_unitary_bloch_plane hA.isHermitian hB
  set u : Matrix (Fin 2) (Fin 2) ℂ := (U : Matrix (Fin 2) (Fin 2) ℂ)
  have huu : u * star u = 1 := Unitary.mul_star_self_of_mem U.2
  have hsu : star u * u = 1 := Unitary.star_mul_self_of_mem U.2
  let A' : Matrix (Fin 2) (Fin 2) ℂ := !![(cA + α : ℂ), 0; 0, (cA - α : ℂ)]
  let B' : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(cB + β * cosθ : ℂ), (β * sinθ : ℂ); (β * sinθ : ℂ), (cB - β * cosθ : ℂ)]
  -- `A'` is PSD so both diagonal entries `a = cA + α` and `b = cA - α` are `≥ 0`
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
  have hba : b ≤ a := by dsimp only [a, b]; linarith
  have hca_eq : (cA : ℂ) + (α : ℂ) = (a : ℂ) := by dsimp only [a]; push_cast; rfl
  have hcb_eq : (cA : ℂ) - (α : ℂ) = (b : ℂ) := by dsimp only [b]; push_cast; rfl
  have ha_pos : 0 < a := by
    by_contra hle
    have ha0 : a = 0 := le_antisymm (not_lt.mp hle) ha_nn
    have hb0 : b = 0 := le_antisymm (by linarith) hb_nn
    have hA'0 : A' = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A', hca_eq, hcb_eq, ha0, hb0]
    apply hA_ne
    calc A = u * (star u * A * u) * star u := by
          calc A = (u * star u) * A * (u * star u) := by rw [huu, Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = u * A' * star u := by rw [hAU]
      _ = 0 := by rw [hA'0, Matrix.mul_zero, Matrix.zero_mul]
  -- `cB = 0` from `B.trace = 0`
  have hcB0 : cB = 0 := by
    have htr : B'.trace = 0 := by
      have : B' = star u * B * u := hBU.symm
      rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, huu, Matrix.one_mul, hB_tr]
    have hre := congrArg Complex.re htr
    simp [B', Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hre
    linarith
  -- Compute `Re tr(A⁸) = a^8 + b^8`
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
    rw [htr_eq]
    have hA'eq : A' = !![(a : ℂ), 0; 0, (b : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A', hca_eq, hcb_eq]
    rw [hA'eq]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
  -- Split on `α = 0` (scalar `A = a • 1`, commutes with `B`) vs `0 < α` (`B'` purely off-diagonal)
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
  rw [hV_frob, htrA8]
  by_cases hα0 : α = 0
  · -- Case 1: `A' = a • 1` commutes with `B'`, and `B'² = β² • 1`, so `‖(a I + i B')⁴‖_F² = 2 (a² + β²)⁴ ≥ 2 a⁸`!
    have hab : b = a := by dsimp only [a, b]; linarith
    have hA'sc : A' = (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A', a, hα0]
    have hcsC : (cosθ : ℂ) ^ 2 + (sinθ : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    have hB'2 : B' * B' = ((β ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [B', hcB0, Matrix.mul_apply, Fin.sum_univ_two];
          first | (ring; done) | linear_combination ((β : ℂ) ^ 2) * hcsC)
    have hB'h : B'ᴴ = B' := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B', Matrix.conjTranspose_apply]
    have hB'tr : B'.trace = 0 := by simp [B', hcB0, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [hA'sc, frobSq_scalar_plus_I_herm_quartic hB'2 hB'h hB'tr, hab]
    have hge : a ^ 8 ≤ (a ^ 2 + β ^ 2) ^ 4 := by
      have h1 : a ^ 2 ≤ a ^ 2 + β ^ 2 := le_add_of_nonneg_right (sq_nonneg β)
      have h2 := pow_le_pow_left₀ (sq_nonneg a) h1 4
      linarith [show (a ^ 2) ^ 4 = a ^ 8 by ring]
    have ha8 : 0 < a ^ 8 := pow_pos ha_pos 8
    linarith
  · -- Case 2: `0 < α`, so `(A * B).trace = 0` forces `β * cosθ = 0`, making `B'` purely off-diagonal!
    have hβcos0 : β * cosθ = 0 := by
      have htr : (A' * B').trace = 0 := by
        have h1 : star u * (A * B) * u = A' * B' := by
          calc star u * (A * B) * u = star u * A * (u * star u) * B * u := by
                rw [huu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (star u * A * u) * (star u * B * u) := by simp only [Matrix.mul_assoc]
            _ = A' * B' := by rw [hAU, hBU]
        rw [← h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, huu, Matrix.one_mul, hAB_tr]
      have hre := congrArg Complex.re htr
      simp [A', B', hcB0, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] at hre
      have hmul : 2 * α * (β * cosθ) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
    have hA'eq : A' = !![(a : ℂ), 0; 0, (b : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A', hca_eq, hcb_eq]
    have hB'eq : B' = !![0, ((β * sinθ : ℝ) : ℂ); ((β * sinθ : ℝ) : ℂ), 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B', hcB0] <;> exact mul_eq_zero.mp hβcos0
    rw [hA'eq, hB'eq, frobSq_2x2_diag_offdiag_quartic a b (β * sinθ)]
    set r : ℝ := β * sinθ
    have hrank1 := octic_n3_strictly_beats_n2.1 (r ^ 2 / a ^ 2)
    have ha8 : 0 < a ^ 8 := pow_pos ha_pos 8
    have hterm1 : (877 / 10000 : ℝ) * a ^ 8 <
        a ^ 8 - 4 * a ^ 6 * r ^ 2 + 4 * a ^ 4 * r ^ 4 + 2 * r ^ 8 := by
      have hmul := mul_lt_mul_of_pos_left hrank1 ha8
      have hne : a ≠ 0 := ne_of_gt ha_pos
      have hid : a ^ 8 * (2 * (r ^ 2 / a ^ 2) ^ 4 + 4 * (r ^ 2 / a ^ 2) ^ 2 - 4 * (r ^ 2 / a ^ 2) + 1) =
          a ^ 8 - 4 * a ^ 6 * r ^ 2 + 4 * a ^ 4 * r ^ 4 + 2 * r ^ 8 := by
        field_simp [hne]; ring
      linarith
    have hrem : 0 ≤ (9123 / 10000 : ℝ) * b ^ 8 +
        4 * b * r ^ 2 * ((a ^ 4 - b ^ 4) * b + 2 * a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 +
          a ^ 2 * b * r ^ 2 + 2 * a * r ^ 4 + b ^ 3 * r ^ 2) := by
      have ha4b4 : 0 ≤ a ^ 4 - b ^ 4 := sub_nonneg.mpr (pow_le_pow_left₀ hb_nn hba 4)
      positivity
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
`‖(A + i B)⁴‖_F² = 0`, and `0 < Re tr(A⁸)`. -/
theorem octic_indefinite_U4_witness :
    let U4 : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, 1, 1, 1; 0, 0, 1, 1; 0, 0, 0, 1; 0, 0, 0, 0]
    let A : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • (U4 + U4ᴴ)
    let B : Matrix (Fin 4) (Fin 4) ℂ := (-(Complex.I / 2)) • (U4 - U4ᴴ)
    let A2 := A * A
    let A4 := A2 * A2
    A.IsHermitian ∧ B.IsHermitian ∧ A + Complex.I • B = U4 ∧
      frobSq (((A + Complex.I • B) * (A + Complex.I • B)) * ((A + Complex.I • B) * (A + Complex.I • B))) = 0 ∧
      0 < ((A4 * A4).trace).re := by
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
  refine ⟨hA, hB, hV, ?_, hbase.2⟩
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
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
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
  have hBtr : B.trace = 0 := by simp [B, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hABtr : (A * B).trace = 0 := by
    simp [A, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  exact octic_2x2_trace_orth_lower_bound hA hAne hB hBtr hABtr

end MatrixInequalities
