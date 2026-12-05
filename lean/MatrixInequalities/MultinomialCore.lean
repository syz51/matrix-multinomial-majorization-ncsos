import MatrixInequalities.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Non-Commutative Trinomial `8/9`, Contraction Self-Commutator Parallelogram & Zhang Conjecture 5.5 

Certifies the algebraic, operator-theoretic, and exact-rational theorems of , extending
Kumar–Meka (`arXiv:2611.33774`, Nov 2026) and Zhang (`arXiv:2601.07286`, Jan 2026):

1. **Theorem 1 — Contraction Self-Commutator Parallelogram Inequality (All `d ≥ 1`):**
   - `contraction_parallelogram_exact_identity` & `contraction_self_commutator_parallelogram`:
     For every finite index type `n`, Hermitian `R` (`S = R² ≥ 0`), and contraction `T`
     (`(1 - T * Tᴴ).PosSemidef`), with `W = R T R`, `P = Wᴴ W`, `Q = W Wᴴ`:
     `‖P - Q‖_F² + ‖S² - P - Q‖_F² ≤ tr(S⁴)`, via the exact 3-term SOS deficit identity.
   - `contraction_parallelogram_sharp_witness`: exact saturation `2 + 0 = 2` at `(I₂, E₁₂)`.
   - `contraction_single_term_counterexample`: `tr(P²) = 4 > 2 = tr(S² P)` at
     `S = diag(1, 2), T = E₂₁`, proving the symmetrized `P + Q` pairing is load-bearing.

2. **Theorem 2 — Sharp `8/9` 3-Matrix Non-Commutative Trinomial Theorem & Witnesses (All `d ≥ 1`):**
   - `commutator_gram_quartic_identity` & `commutator_gram_third_bound`:
     `tr((A+B+C)⁴) - ∑_{a+b+c=4} C(4;a,b,c) Re tr(Aᵃ Bᵇ Cᶜ) = ‖X+Y+Z‖_F² - 2(‖X‖_F²+‖Y‖_F²+‖Z‖_F²) ≤ (1/3) ‖X+Y+Z‖_F²`.
   - `root_of_unity_self_commutator`, `psd_povm_root_of_unity_contraction`, and
     `noncommutative_trinomial_eight_ninths`:
     `(8/9) Re tr((A+B+C)⁴) ≤ ∑_{a+b+c=4} C(4;a,b,c) Re tr(Aᵃ Bᵇ Cᶜ)` for all `d ≥ 1`.
   - `mercedes_benz_povm_sharpness`: exact `8/9` saturation (`16/9 = (8/9) * 2`).
   - `integer_psd_trinomial_violation`: `2×2` integer PSD witness (`512 > 488`, gap `-24`).
   - `mgon_deficit_algebraic_identity`: exact algebraic collapse of the `m`-gon orbit sum.

3. **Theorem 3 — Exact `d = 2` Operator-Lift, Full Zhang Conj. 5.5 Resolution at `d = 2`, & `f⁽⁴⁾ > 0` Counterexample:**
   - `qubit_operator_lift_trace_and_bloch_norm`: exact closed-form trace and traceless squared-norm
     of `R_f(A, B)` for arbitrary `f : ℝ → ℝ` and arbitrary `A, B ∈ H₂`.
   - `zhang_conj55_d2_even_all_k`: Zhang Conj. 5.5 holds at `d = 2` for all even `k = 2n ≥ 0`.
   - `zhang_conj55_d2_odd_nonneg_trace` & `zhang_conj55_d2_odd_neg_trace_strict_fail`:
     for odd `k = 2n + 1 ≥ 5`, holds whenever `tr(A + B) ≥ 0` and fails strictly in trace
     whenever `tr(A + B) < 0` for non-commuting `A, B ∈ H₂`.
   - `f_fourth_pos_separates_km9_from_weak_maj`: `f(x) = x³ - 10x + (1/100) x⁴` (`f⁽⁴⁾ > 0`)
     satisfies `tr(R_f) > tr(f(A+B))` yet violates `λ₁(f(A+B)) ≤ λ₁(R_f)`.

4. **Theorem 4 — Exact Rational `3×3` SPD Simple-Spectrum Refutation of Zhang Prop. 5.1 & Thm. 5.3:**
   - `tridiagonal_degenerate_top_d5_d6`: exact degenerate-top mechanism `-6 a² b² (h₁ - h₃)` and
     `-2 a² b² (h₁ - h₃)(13 h₁ + 5 h₃)`.
   - `zhang_prop51_3x3_spd_refutation_k5_k6`: strictly positive-definite simple-spectrum `3×3`
     rational pair `A, B > 0` with `H = diag(6, 299/50, 2)` and exact negative projections
     `(R₅ - H⁵) 0 0 = -145562/15625 < 0`, `(R₆ - H⁶) 0 0 = -649928561/1250000 < 0`.
-/

open scoped Matrix BigOperators ComplexOrder

namespace MatrixInequalities

/-! ## Part 1: Theorem 1 — Contraction Self-Commutator Parallelogram Inequality (All `d ≥ 1`) -/

section ContractionParallelogram

variable {n : Type*} [Fintype n]

/-- Frobenius (Hilbert–Schmidt) norm squared `‖M‖_F² = Re tr(Mᴴ M)`. -/
lemma frobSq_nonneg (M : Matrix n n ℂ) : 0 ≤ frobSq M := by
  have hpsd : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  exact (Complex.le_def.mp hpsd.trace_nonneg).1

lemma re_trace_conjTranspose_mul_posSemidef_mul_nonneg {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (X : Matrix n n ℂ) :
    0 ≤ ((Xᴴ * M * X).trace).re := by
  have hpsd : (Xᴴ * M * X).PosSemidef := hM.conjTranspose_mul_mul_same X
  exact (Complex.le_def.mp hpsd.trace_nonneg).1

lemma re_trace_conjTranspose (A : Matrix n n ℂ) :
    ((Aᴴ).trace).re = (A.trace).re := by
  rw [Matrix.trace_conjTranspose]
  exact Complex.conj_re A.trace

lemma frobSq_sub (A B : Matrix n n ℂ) :
    frobSq (A - B) = frobSq A + frobSq B - ((Aᴴ * B).trace).re - ((Bᴴ * A).trace).re := by
  unfold frobSq
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.trace_sub, Complex.sub_re]
  ring

lemma frobSq_add (A B : Matrix n n ℂ) :
    frobSq (A + B) = frobSq A + frobSq B + ((Aᴴ * B).trace).re + ((Bᴴ * A).trace).re := by
  unfold frobSq
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.trace_add, Complex.add_re]
  ring

/-- Exact 3-term sum-of-squares / PSD-trace deficit identity for Theorem 1 (valid for all finite `n`,
all Hermitian `R` with `S = R * R`, and all `T : Matrix n n ℂ`). -/
theorem contraction_parallelogram_exact_identity [DecidableEq n]
    {R : Matrix n n ℂ} (hR : R.IsHermitian) (T : Matrix n n ℂ) :
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    let U := S * Tᴴ * S * T
    let K := (R * R * R) * T * R - R * T * (R * R * R)
    ((S * S * S * S).trace).re - frobSq (P - Q) - frobSq (S * S - P - Q) =
      2 * frobSq K +
        4 * (((S * T * S)ᴴ * (1 - T * Tᴴ) * (S * T * S)).trace).re +
        2 * frobSq (U - Uᴴ) := by
  intro S W P Q U K
  have hRh : Rᴴ = R := hR.eq
  have hSh : Sᴴ = S := by
    show (R * R)ᴴ = R * R
    rw [Matrix.conjTranspose_mul, hRh]
  have hS2h : (S * S)ᴴ = S * S := by
    rw [Matrix.conjTranspose_mul, hSh]
  have hPh : Pᴴ = P := by
    show (Wᴴ * W)ᴴ = Wᴴ * W
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hQh : Qᴴ = Q := by
    show (W * Wᴴ)ᴴ = W * Wᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hWh : Wᴴ = R * Tᴴ * R := by
    show (R * T * R)ᴴ = R * Tᴴ * R
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRh, Matrix.mul_assoc]
  -- Step 1: Parallelogram cancellation on LHS
  have h_para :
      ((S * S * S * S).trace).re - frobSq (P - Q) - frobSq (S * S - P - Q) =
        2 * (((S * S * P).trace).re + ((S * S * Q).trace).re - 2 * ((P * P).trace).re) := by
    have h1 : frobSq (P - Q) =
        ((P * P).trace).re + ((Q * Q).trace).re - ((P * Q).trace).re - ((Q * P).trace).re := by
      rw [frobSq_sub]
      unfold frobSq
      rw [hPh, hQh]
    have h2 : frobSq (S * S - P - Q) =
        ((S * S * S * S).trace).re + ((P * P).trace).re + ((Q * Q).trace).re
          + ((P * Q).trace).re + ((Q * P).trace).re
          - ((S * S * P).trace).re - ((P * (S * S)).trace).re
          - ((S * S * Q).trace).re - ((Q * (S * S)).trace).re := by
      have hsub : S * S - P - Q = S * S - (P + Q) := by rw [sub_sub]
      rw [hsub, frobSq_sub, frobSq_add]
      unfold frobSq
      rw [Matrix.conjTranspose_add, hS2h, hPh, hQh, Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.trace_add, Complex.add_re, Matrix.mul_assoc]
      ring
    have htr_PQ : (P * Q).trace = (Q * P).trace := Matrix.trace_mul_comm P Q
    have htr_SP : (P * (S * S)).trace = (S * S * P).trace := Matrix.trace_mul_comm P (S * S)
    have htr_SQ : (Q * (S * S)).trace = (S * S * Q).trace := Matrix.trace_mul_comm Q (S * S)
    have htr_QQ : (Q * Q).trace = (P * P).trace := by
      show (W * Wᴴ * (W * Wᴴ)).trace = (Wᴴ * W * (Wᴴ * W)).trace
      calc
        (W * Wᴴ * (W * Wᴴ)).trace = (W * (Wᴴ * W * Wᴴ)).trace := by simp [Matrix.mul_assoc]
        _ = (Wᴴ * W * Wᴴ * W).trace := by rw [Matrix.trace_mul_comm]
        _ = (Wᴴ * W * (Wᴴ * W)).trace := by simp [Matrix.mul_assoc]
    rw [h1, h2, htr_PQ, htr_SP, htr_SQ, htr_QQ]
    ring
  -- Step 2: Expand `frobSq K`
  have h_K :
      frobSq K =
        ((S * S * P).trace).re + ((S * S * Q).trace).re
          - 2 * ((S * S * Tᴴ * S * S * T).trace).re := by
    have hK_exp :
        frobSq K =
          frobSq ((R * R * R) * T * R) + frobSq (R * T * (R * R * R))
            - ((((R * R * R) * T * R)ᴴ * (R * T * (R * R * R))).trace).re
            - (((R * T * (R * R * R))ᴴ * ((R * R * R) * T * R)).trace).re :=
      frobSq_sub _ _
    have hR3h : (R * R * R)ᴴ = R * R * R := by
      simp only [Matrix.conjTranspose_mul, hRh, Matrix.mul_assoc]
    have hKa : frobSq ((R * R * R) * T * R) = ((S * S * Q).trace).re := by
      unfold frobSq
      have htr : (((R * R * R) * T * R)ᴴ * ((R * R * R) * T * R)).trace = (S * S * Q).trace := by
        show (((R * R * R) * T * R)ᴴ * ((R * R * R) * T * R)).trace =
          (R * R * (R * R) * (R * T * R * Wᴴ)).trace
        rw [hWh]
        simp only [Matrix.conjTranspose_mul, hRh, Matrix.mul_assoc]
        calc
          (R * (Tᴴ * (R * (R * (R * (R * (R * (R * (T * R))))))))).trace
              = ((R * Tᴴ * R) * (R * R * R * R * R * T * R)).trace := by simp [Matrix.mul_assoc]
          _ = (R * R * R * R * R * T * R * (R * Tᴴ * R)).trace := by rw [Matrix.trace_mul_comm]
          _ = (R * (R * (R * (R * (R * (T * (R * (R * (Tᴴ * R))))))))).trace := by
              simp [Matrix.mul_assoc]
      rw [htr]
    have hKb : frobSq (R * T * (R * R * R)) = ((S * S * P).trace).re := by
      unfold frobSq
      have htr : ((R * T * (R * R * R))ᴴ * (R * T * (R * R * R))).trace = (S * S * P).trace := by
        show ((R * T * (R * R * R))ᴴ * (R * T * (R * R * R))).trace =
          (R * R * (R * R) * (Wᴴ * (R * T * R))).trace
        rw [hWh]
        simp only [Matrix.conjTranspose_mul, hRh, Matrix.mul_assoc]
        calc
          (R * (R * (R * (Tᴴ * (R * (R * (T * (R * (R * R))))))))).trace
              = ((R * R * R * Tᴴ * R * R * T * R) * (R * R)).trace := by simp [Matrix.mul_assoc]
          _ = (R * R * (R * R * R * Tᴴ * R * R * T * R)).trace := by rw [Matrix.trace_mul_comm]
          _ = (R * (R * (R * (R * (R * (Tᴴ * (R * (R * (T * R))))))))).trace := by
              simp [Matrix.mul_assoc]
      rw [htr]
    have hKc1 :
        (((R * R * R) * T * R)ᴴ * (R * T * (R * R * R))).trace =
          (S * S * Tᴴ * S * S * T).trace := by
      show (((R * R * R) * T * R)ᴴ * (R * T * (R * R * R))).trace =
        (R * R * (R * R) * Tᴴ * (R * R) * (R * R) * T).trace
      simp only [Matrix.conjTranspose_mul, hRh, Matrix.mul_assoc]
      calc
        (R * (Tᴴ * (R * (R * (R * (R * (T * (R * (R * R))))))))).trace
            = ((R * Tᴴ * R * R * R * R * T) * (R * R * R)).trace := by simp [Matrix.mul_assoc]
        _ = (R * R * R * (R * Tᴴ * R * R * R * R * T)).trace := by rw [Matrix.trace_mul_comm]
        _ = (R * (R * (R * (R * (Tᴴ * (R * (R * (R * (R * T))))))))).trace := by
            simp [Matrix.mul_assoc]
    have hKc2 :
        (((R * T * (R * R * R))ᴴ * ((R * R * R) * T * R)).trace).re =
          ((S * S * Tᴴ * S * S * T).trace).re := by
      have hconj :
          ((R * T * (R * R * R))ᴴ * ((R * R * R) * T * R)) =
            (((R * R * R) * T * R)ᴴ * (R * T * (R * R * R)))ᴴ := by
        symm
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [hconj, re_trace_conjTranspose, hKc1]
    have _ := hR3h
    rw [hK_exp, hKa, hKb, hKc1, hKc2]
    ring
  -- Step 3: Expand contraction trace term
  have h_contr :
      (((S * T * S)ᴴ * (1 - T * Tᴴ) * (S * T * S)).trace).re =
        ((S * S * Tᴴ * S * S * T).trace).re - ((Uᴴ * U).trace).re := by
    have hSTSh : (S * T * S)ᴴ = S * Tᴴ * S := by
      simp only [Matrix.conjTranspose_mul, hSh, Matrix.mul_assoc]
    have hUh : Uᴴ = Tᴴ * S * T * S := by
      show (S * Tᴴ * S * T)ᴴ = Tᴴ * S * T * S
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSh, Matrix.mul_assoc]
    rw [hSTSh, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    have h1 : (S * Tᴴ * S * (S * T * S)).trace = (S * S * Tᴴ * S * S * T).trace := by
      calc
        (S * Tᴴ * S * (S * T * S)).trace
            = ((S * Tᴴ * S * S * T) * S).trace := by simp [Matrix.mul_assoc]
        _ = (S * (S * Tᴴ * S * S * T)).trace := by rw [Matrix.trace_mul_comm]
        _ = (S * S * Tᴴ * S * S * T).trace := by simp [Matrix.mul_assoc]
    have h2 : (S * Tᴴ * S * (T * Tᴴ) * (S * T * S)).trace = (Uᴴ * U).trace := by
      have hUU : S * Tᴴ * S * (T * Tᴴ) * (S * T * S) = U * Uᴴ := by
        rw [hUh]
        show S * Tᴴ * S * (T * Tᴴ) * (S * T * S) = S * Tᴴ * S * T * (Tᴴ * S * T * S)
        simp [Matrix.mul_assoc]
      rw [hUU, Matrix.trace_mul_comm]
    rw [h1, h2]
  -- Step 4: Expand `frobSq (U - Uᴴ)`
  have h_U : frobSq (U - Uᴴ) = 2 * ((Uᴴ * U).trace).re - 2 * ((P * P).trace).re := by
    rw [frobSq_sub]
    unfold frobSq
    rw [Matrix.conjTranspose_conjTranspose]
    have hU1 : (U * Uᴴ).trace = (Uᴴ * U).trace := Matrix.trace_mul_comm U Uᴴ
    have hU2 : (U * U).trace = (P * P).trace := by
      show (S * Tᴴ * S * T * (S * Tᴴ * S * T)).trace = (Wᴴ * W * (Wᴴ * W)).trace
      rw [hWh]
      show (R * R * Tᴴ * (R * R) * T * (R * R * Tᴴ * (R * R) * T)).trace =
        (R * Tᴴ * R * (R * T * R) * (R * Tᴴ * R * (R * T * R))).trace
      calc
        (R * R * Tᴴ * (R * R) * T * (R * R * Tᴴ * (R * R) * T)).trace
            = (R * (R * Tᴴ * R * R * T * R * R * Tᴴ * R * R * T)).trace := by simp [Matrix.mul_assoc]
        _ = (R * Tᴴ * R * R * T * R * R * Tᴴ * R * R * T * R).trace := by
            rw [Matrix.trace_mul_comm]
        _ = (R * Tᴴ * R * (R * T * R) * (R * Tᴴ * R * (R * T * R))).trace := by
            simp [Matrix.mul_assoc]
    have hU3 : ((Uᴴ * Uᴴ).trace).re = ((U * U).trace).re := by
      have hconj : Uᴴ * Uᴴ = (U * U)ᴴ := (Matrix.conjTranspose_mul U U).symm
      rw [hconj, re_trace_conjTranspose]
    rw [hU1, hU3, hU2]
    ring
  rw [h_para, h_K, h_contr, h_U]
  ring

/-- **Theorem 1 (Contraction Self-Commutator Parallelogram Inequality, All `d ≥ 1`).**
For any Hermitian `R` (`S = R² ≥ 0`) and contraction `T` (`1 - T Tᴴ ≥ 0`), with
`W = R T R`, `P = Wᴴ W`, `Q = W Wᴴ`:
`‖P - Q‖_F² + ‖S² - P - Q‖_F² ≤ tr(S⁴)`. -/
theorem contraction_self_commutator_parallelogram [DecidableEq n]
    {R : Matrix n n ℂ} (hR : R.IsHermitian) {T : Matrix n n ℂ}
    (hT : (1 - T * Tᴴ).PosSemidef) :
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    frobSq (P - Q) + frobSq (S * S - P - Q) ≤ ((S * S * S * S).trace).re := by
  intro S W P Q
  have hid := contraction_parallelogram_exact_identity hR T
  dsimp only at hid
  have h1 : 0 ≤ frobSq ((R * R * R) * T * R - R * T * (R * R * R)) := frobSq_nonneg _
  have h2 : 0 ≤ (((S * T * S)ᴴ * (1 - T * Tᴴ) * (S * T * S)).trace).re :=
    re_trace_conjTranspose_mul_posSemidef_mul_nonneg hT (S * T * S)
  have h3 : 0 ≤ frobSq (S * Tᴴ * S * T - (S * Tᴴ * S * T)ᴴ) := frobSq_nonneg _
  linarith

/-- Sharpness witness for Theorem 1: at `S = I₂` (`R = I₂`) and `T = E₁₂`,
`‖P - Q‖_F² + ‖S² - P - Q‖_F² = 2 + 0 = 2 = tr(S⁴)`. -/
theorem contraction_parallelogram_sharp_witness :
    let R : Matrix (Fin 2) (Fin 2) ℂ := 1
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    frobSq (P - Q) = 2 ∧ frobSq (S * S - P - Q) = 0 ∧ ((S * S * S * S).trace).re = 2 := by
  intro R T S W P Q
  have hW : W = !![0, 1; 0, 0] := by simp [W, R, T]
  have hP : P = !![0, 0; 0, 1] := by
    dsimp only [P]; rw [hW]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two]
  have hQ : Q = !![1, 0; 0, 0] := by
    dsimp only [Q]; rw [hW]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two]
  have hS : S = 1 := by simp [S, R]
  refine ⟨?_, ?_, ?_⟩
  · rw [hP, hQ]
    simp [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two]
    norm_num
  · rw [hS, hP, hQ]
    simp [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two]
  · rw [hS]
    simp [Matrix.trace, Matrix.diag]

/-- Individual term failure: at `S = diag(1, 2)` (`R = diag(1, √2)`) and `T = E₂₁`,
`tr(P²) = 4 > 2 = tr(S² P)`, proving the symmetrized `P + Q` pairing is load-bearing. -/
theorem contraction_single_term_counterexample :
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (Real.sqrt 2 : ℂ)]
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    ((P * P).trace).re = 4 ∧ ((S * S * P).trace).re = 2 ∧
      ((S * S * (P + Q)).trace).re = 10 := by
  intro R T S W P Q
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hconj : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have hS : S = !![1, 0; 0, 2] := by
    dsimp only [S, R]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hsq]
  have hW : W = !![0, 0; (Real.sqrt 2 : ℂ), 0] := by
    dsimp only [W, R, T]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hP : P = !![2, 0; 0, 0] := by
    dsimp only [P]; rw [hW]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two, hsq]
  have hQ : Q = !![0, 0; 0, 2] := by
    dsimp only [Q]; rw [hW]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two, hsq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hP]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · rw [hS, hP]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hS, hP, hQ]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

end ContractionParallelogram

/-! ## Part 2: Theorem 2 — Sharp `8/9` 3-Matrix Non-Commutative Trinomial Theorem (All `d ≥ 1`) -/

section NonCommutativeTrinomial

variable {n : Type*} [Fintype n]

/-- The 15-term ordered quartic trinomial trace sum
`∑_{a+b+c=4} C(4; a, b, c) Re tr(Aᵃ Bᵇ Cᶜ)`. -/
lemma re_trace_skew_mul_skew {X Y : Matrix n n ℂ} (hX : Xᴴ = -X) :
    ((Xᴴ * Y).trace).re = -((X * Y).trace).re := by
  rw [hX, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]

lemma skew_commutator {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B - B * A)ᴴ = -(A * B - B * A) := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hB.eq]
  abel

private lemma cyc4 (P Q R S : Matrix n n ℂ) :
    (P * Q * R * S).trace = (S * P * Q * R).trace := by
  rw [Matrix.trace_mul_comm (P * Q * R) S]
  simp [Matrix.mul_assoc]

private lemma adj4 (P Q R S : Matrix n n ℂ)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hR : Rᴴ = R) (hS : Sᴴ = S) :
    ((P * Q * R * S).trace).re = ((S * R * Q * P).trace).re := by
  have hconj : (P * Q * R * S)ᴴ = S * R * Q * P := by
    simp [Matrix.conjTranspose_mul, hP, hQ, hR, hS, Matrix.mul_assoc]
  rw [← re_trace_conjTranspose, hconj]

/-- Two-variable quartic trace expansion for Hermitian matrices. -/
private lemma re_trace_add_quartic {P Q : Matrix n n ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (((P + Q) * (P + Q) * (P + Q) * (P + Q)).trace).re =
      ((P * P * P * P).trace).re + ((Q * Q * Q * Q).trace).re
      + 4 * ((P * P * P * Q).trace).re + 4 * ((P * Q * Q * Q).trace).re
      + 4 * ((P * P * Q * Q).trace).re + 2 * ((P * Q * P * Q).trace).re := by
  have hexp :
      (P + Q) * (P + Q) * (P + Q) * (P + Q) =
        P * P * P * P + P * P * P * Q + P * P * Q * P + P * P * Q * Q
        + P * Q * P * P + P * Q * P * Q + P * Q * Q * P + P * Q * Q * Q
        + Q * P * P * P + Q * P * P * Q + Q * P * Q * P + Q * P * Q * Q
        + Q * Q * P * P + Q * Q * P * Q + Q * Q * Q * P + Q * Q * Q * Q := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [hexp]
  simp only [Matrix.trace_add, Complex.add_re]
  have h1 : (P * P * Q * P).trace = (P * P * P * Q).trace := cyc4 P P Q P
  have h2 : (P * Q * P * P).trace = (P * P * P * Q).trace := by rw [cyc4 P Q P P, cyc4 P P Q P]
  have h3 : (Q * P * P * P).trace = (P * P * P * Q).trace := by
    rw [cyc4 Q P P P, cyc4 P Q P P, cyc4 P P Q P]
  have h4 : (Q * P * Q * Q).trace = (P * Q * Q * Q).trace := by
    rw [cyc4 Q P Q Q, cyc4 Q Q P Q, cyc4 Q Q Q P]
  have h5 : (Q * Q * P * Q).trace = (P * Q * Q * Q).trace := by
    rw [cyc4 Q Q P Q, cyc4 Q Q Q P]
  have h6 : (Q * Q * Q * P).trace = (P * Q * Q * Q).trace := cyc4 Q Q Q P
  have h7 : (P * Q * Q * P).trace = (P * P * Q * Q).trace := cyc4 P Q Q P
  have h8 : (Q * P * P * Q).trace = (P * P * Q * Q).trace := by
    rw [cyc4 Q P P Q, cyc4 Q Q P P, cyc4 P Q Q P]
  have h9 : (Q * Q * P * P).trace = (P * P * Q * Q).trace := by
    rw [cyc4 Q Q P P, cyc4 P Q Q P]
  have h10 : (Q * P * Q * P).trace = (P * Q * P * Q).trace := cyc4 Q P Q P
  have _ := hP; have _ := hQ
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  ring

/-- **Exact Commutator-Gram Quartic Identity (All `d ≥ 1`, All Hermitian `A, B, C`).**
`Re tr((A+B+C)⁴) - ∑_{a+b+c=4} C(4; a, b, c) Re tr(Aᵃ Bᵇ Cᶜ) = ‖X+Y+Z‖_F² - 2(‖X‖_F² + ‖Y‖_F² + ‖Z‖_F²)`. -/
theorem commutator_gram_quartic_identity {A B C : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    let X := A * B - B * A
    let Y := B * C - C * B
    let Z := C * A - A * C
    (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re -
        trinomialQuarticSum A B C =
      frobSq (X + Y + Z) - 2 * (frobSq X + frobSq Y + frobSq Z) := by
  intro X Y Z
  have hAh : Aᴴ = A := hA.eq
  have hBh : Bᴴ = B := hB.eq
  have hCh : Cᴴ = C := hC.eq
  have hAB : (A + B).IsHermitian := hA.add hB
  have hXh : Xᴴ = -X := skew_commutator hA hB
  have hYh : Yᴴ = -Y := skew_commutator hB hC
  have hZh : Zᴴ = -Z := skew_commutator hC hA
  -- Step 1: Expand `((A+B) + C)⁴` via the 2-variable quartic formula
  have hLHS :
      (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re =
        ((A * A * A * A).trace).re + ((B * B * B * B).trace).re + ((C * C * C * C).trace).re
        + 4 * ((A * A * A * B).trace).re + 4 * ((A * B * B * B).trace).re
        + 4 * ((A * A * A * C).trace).re + 4 * ((A * C * C * C).trace).re
        + 4 * ((B * B * B * C).trace).re + 4 * ((B * C * C * C).trace).re
        + 4 * ((A * A * B * B).trace).re + 2 * ((A * B * A * B).trace).re
        + 4 * ((A * A * C * C).trace).re + 2 * ((A * C * A * C).trace).re
        + 4 * ((B * B * C * C).trace).re + 2 * ((B * C * B * C).trace).re
        + 8 * ((A * A * B * C).trace).re + 4 * ((A * B * A * C).trace).re
        + 8 * ((A * B * B * C).trace).re + 4 * ((A * B * C * B).trace).re
        + 8 * ((A * B * C * C).trace).re + 4 * ((A * C * B * C).trace).re := by
    rw [re_trace_add_quartic hAB hC, re_trace_add_quartic hA hB]
    have hP3C : (((A + B) * (A + B) * (A + B) * C).trace).re =
        ((A * A * A * C).trace).re + ((B * B * B * C).trace).re
        + 2 * ((A * A * B * C).trace).re + ((A * B * A * C).trace).re
        + 2 * ((A * B * B * C).trace).re + ((A * B * C * B).trace).re := by
      have hexp : (A + B) * (A + B) * (A + B) * C =
          A * A * A * C + A * A * B * C + A * B * A * C + A * B * B * C
          + B * A * A * C + B * A * B * C + B * B * A * C + B * B * B * C := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      rw [hexp]; simp only [Matrix.trace_add, Complex.add_re]
      have r1 : ((B * A * A * C).trace).re = ((A * A * B * C).trace).re := by
        rw [cyc4 B A A C, adj4 C B A A hCh hBh hAh hAh]
      have r2 : ((B * A * B * C).trace).re = ((A * B * C * B).trace).re := by
        rw [adj4 B A B C hBh hAh hBh hCh, cyc4 C B A B, cyc4 B C B A]
      have r3 : ((B * B * A * C).trace).re = ((A * B * B * C).trace).re := by
        rw [cyc4 B B A C, adj4 C B B A hCh hBh hBh hAh]
      rw [r1, r2, r3]; ring
    have hPC3 : (((A + B) * C * C * C).trace).re =
        ((A * C * C * C).trace).re + ((B * C * C * C).trace).re := by
      simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    have hP2C2 : (((A + B) * (A + B) * C * C).trace).re =
        ((A * A * C * C).trace).re + ((B * B * C * C).trace).re
        + 2 * ((A * B * C * C).trace).re := by
      have hexp : (A + B) * (A + B) * C * C =
          A * A * C * C + A * B * C * C + B * A * C * C + B * B * C * C := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      rw [hexp]; simp only [Matrix.trace_add, Complex.add_re]
      have r1 : ((B * A * C * C).trace).re = ((A * B * C * C).trace).re := by
        rw [adj4 B A C C hBh hAh hCh hCh, cyc4 C C A B, cyc4 B C C A]
      rw [r1]; ring
    have hPCPC : (((A + B) * C * (A + B) * C).trace).re =
        ((A * C * A * C).trace).re + ((B * C * B * C).trace).re
        + 2 * ((A * C * B * C).trace).re := by
      have hexp : (A + B) * C * (A + B) * C =
          A * C * A * C + A * C * B * C + B * C * A * C + B * C * B * C := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      rw [hexp]; simp only [Matrix.trace_add, Complex.add_re]
      have r1 : (B * C * A * C).trace = (A * C * B * C).trace := by
        rw [cyc4 B C A C, cyc4 C B C A]
      rw [r1]; ring
    rw [hP3C, hPC3, hP2C2, hPCPC]
    ring
  -- Step 2: Evaluate `frobSq X, Y, Z` and cross inner products
  have hfX : frobSq X = 2 * ((A * A * B * B).trace).re - 2 * ((A * B * A * B).trace).re := by
    unfold frobSq; rw [hXh, Matrix.neg_mul]
    have hX2 : -(X * X) = -(A * B * A * B) + A * B * B * A + B * A * A * B - B * A * B * A := by
      simp [X, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hX2]; simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg,
      Complex.sub_re, Complex.add_re, Complex.neg_re]
    rw [cyc4 A B B A, cyc4 B A A B, cyc4 B B A A, cyc4 A B B A, cyc4 B A B A]; ring
  have hfY : frobSq Y = 2 * ((B * B * C * C).trace).re - 2 * ((B * C * B * C).trace).re := by
    unfold frobSq; rw [hYh, Matrix.neg_mul]
    have hY2 : -(Y * Y) = -(B * C * B * C) + B * C * C * B + C * B * B * C - C * B * C * B := by
      simp [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hY2]; simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg,
      Complex.sub_re, Complex.add_re, Complex.neg_re]
    rw [cyc4 B C C B, cyc4 C B B C, cyc4 C C B B, cyc4 B C C B, cyc4 C B C B]; ring
  have hfZ : frobSq Z = 2 * ((A * A * C * C).trace).re - 2 * ((A * C * A * C).trace).re := by
    unfold frobSq; rw [hZh, Matrix.neg_mul]
    have hZ2 : -(Z * Z) = -(C * A * C * A) + C * A * A * C + A * C * C * A - A * C * A * C := by
      simp [Z, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hZ2]; simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg,
      Complex.sub_re, Complex.add_re, Complex.neg_re]
    rw [cyc4 C A A C, cyc4 C C A A, cyc4 A C C A, cyc4 C A C A]; ring
  have hXZ : ((Xᴴ * Z).trace).re = 2 * ((A * B * A * C).trace).re - 2 * ((A * A * B * C).trace).re := by
    rw [re_trace_skew_mul_skew hXh]
    have hprod : X * Z = A * B * C * A - A * B * A * C - B * A * C * A + B * A * A * C := by
      simp [X, Z, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hprod]; simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]
    have h1 : (A * B * C * A).trace = (A * A * B * C).trace := cyc4 A B C A
    have h2 : (B * A * C * A).trace = (A * B * A * C).trace := cyc4 B A C A
    have h3 : ((B * A * A * C).trace).re = ((A * A * B * C).trace).re := by
      rw [cyc4 B A A C, adj4 C B A A hCh hBh hAh hAh]
    rw [h1, h2, h3]; ring
  have hXY : ((Xᴴ * Y).trace).re = 2 * ((A * B * C * B).trace).re - 2 * ((A * B * B * C).trace).re := by
    rw [re_trace_skew_mul_skew hXh]
    have hprod : X * Y = A * B * B * C - A * B * C * B - B * A * B * C + B * A * C * B := by
      simp [X, Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hprod]; simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]
    have h1 : ((B * A * B * C).trace).re = ((A * B * C * B).trace).re := by
      rw [adj4 B A B C hBh hAh hBh hCh, cyc4 C B A B, cyc4 B C B A]
    have h2 : ((B * A * C * B).trace).re = ((A * B * B * C).trace).re := by
      rw [cyc4 B A C B, cyc4 B B A C, adj4 C B B A hCh hBh hBh hAh]
    rw [h1, h2]; ring
  have hYZ : ((Yᴴ * Z).trace).re = 2 * ((A * C * B * C).trace).re - 2 * ((A * B * C * C).trace).re := by
    rw [re_trace_skew_mul_skew hYh]
    have hprod : Y * Z = B * C * C * A - B * C * A * C - C * B * C * A + C * B * A * C := by
      simp [Y, Z, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hprod]; simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]
    have h1 : (B * C * C * A).trace = (A * B * C * C).trace := cyc4 B C C A
    have h2 : (B * C * A * C).trace = (A * C * B * C).trace := by rw [cyc4 B C A C, cyc4 C B C A]
    have h3 : (C * B * C * A).trace = (A * C * B * C).trace := cyc4 C B C A
    have h4 : ((C * B * A * C).trace).re = ((A * B * C * C).trace).re := by
      rw [adj4 C B A C hCh hBh hAh hCh, cyc4 C A B C, cyc4 C C A B, cyc4 B C C A]
    rw [h1, h2, h3, h4]; ring
  -- Step 3: Expand `frobSq (X + Y + Z)`
  have h_sum :
      frobSq (X + Y + Z) =
        frobSq X + frobSq Y + frobSq Z
        + 2 * ((Xᴴ * Y).trace).re + 2 * ((Yᴴ * Z).trace).re + 2 * ((Xᴴ * Z).trace).re := by
    rw [frobSq_add (X + Y) Z, frobSq_add X Y, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    simp only [Matrix.trace_add, Complex.add_re]
    have c1 : ((Yᴴ * X).trace).re = ((Xᴴ * Y).trace).re := by
      rw [← re_trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have c2 : ((Zᴴ * X).trace).re = ((Xᴴ * Z).trace).re := by
      rw [← re_trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have c3 : ((Zᴴ * Y).trace).re = ((Yᴴ * Z).trace).re := by
      rw [← re_trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [c1, c2, c3]; ring
  rw [hLHS, h_sum, hfX, hfY, hfZ, hXY, hYZ, hXZ]
  unfold trinomialQuarticSum
  ring

/-- Cauchy–Schwarz commutator-Gram upper bound:
`‖X + Y + Z‖_F² - 2(‖X‖_F² + ‖Y‖_F² + ‖Z‖_F²) ≤ (1/3) ‖X + Y + Z‖_F²`. -/
theorem commutator_gram_third_bound (X Y Z : Matrix n n ℂ) :
    frobSq (X + Y + Z) - 2 * (frobSq X + frobSq Y + frobSq Z) ≤
      (1 / 3 : ℝ) * frobSq (X + Y + Z) := by
  have h1 : 0 ≤ frobSq (X - Y) := frobSq_nonneg _
  have h2 : 0 ≤ frobSq (Y - Z) := frobSq_nonneg _
  have h3 : 0 ≤ frobSq (Z - X) := frobSq_nonneg _
  have hid :
      frobSq (X - Y) + frobSq (Y - Z) + frobSq (Z - X) =
        3 * (frobSq X + frobSq Y + frobSq Z) - frobSq (X + Y + Z) := by
    rw [frobSq_sub X Y, frobSq_sub Y Z, frobSq_sub Z X,
      frobSq_add (X + Y) Z, frobSq_add X Y, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    simp only [Matrix.trace_add, Complex.add_re]
    ring
  linarith

/-- Primitive cube root of unity `ω = -1/2 + i √3 / 2`. -/
lemma omega3_sq : omega3 * omega3 = star omega3 := by
  apply Complex.ext
  · simp [omega3, mul_comm]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp [omega3]
    ring

lemma omega3_cube : omega3 * omega3 * omega3 = 1 := by
  rw [omega3_sq]
  apply Complex.ext
  · simp [omega3]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp [omega3]
    ring

lemma omega3_mul_conj : omega3 * star omega3 = 1 := by
  rw [← omega3_sq, ← mul_assoc]
  exact omega3_cube

lemma conj_omega3_mul : star omega3 * omega3 = 1 := by
  rw [mul_comm]; exact omega3_mul_conj

lemma omega3_sub_conj : omega3 - star omega3 = Complex.I * (Real.sqrt 3 : ℂ) := by
  apply Complex.ext <;> simp [omega3]

/-- Exact self-commutator identity for the root-of-unity combination `W = A + ω B + ω² C`:
`Wᴴ W - W Wᴴ = i √3 (X + Y + Z)` and `‖Wᴴ W - W Wᴴ‖_F² = 3 ‖X + Y + Z‖_F²`. -/
theorem root_of_unity_self_commutator {A B C : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    let W := A + omega3 • B + (star omega3) • C
    let X := A * B - B * A
    let Y := B * C - C * B
    let Z := C * A - A * C
    Wᴴ * W - W * Wᴴ = (Complex.I * (Real.sqrt 3 : ℂ)) • (X + Y + Z) ∧
      frobSq (Wᴴ * W - W * Wᴴ) = 3 * frobSq (X + Y + Z) := by
  intro W X Y Z
  have hWh : Wᴴ = A + (star omega3) • B + omega3 • C := by
    show (A + omega3 • B + (star omega3) • C)ᴴ = A + (star omega3) • B + omega3 • C
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hA.eq, hB.eq, hC.eq, star_star]
  have hcomm : Wᴴ * W - W * Wᴴ = (Complex.I * (Real.sqrt 3 : ℂ)) • (X + Y + Z) := by
    have hmul :
        Wᴴ * W - W * Wᴴ =
          (omega3 - star omega3) • (A * B - B * A)
          + (star omega3 * star omega3 - omega3 * omega3) • (B * C - C * B)
          + (omega3 - star omega3) • (C * A - A * C) := by
      rw [hWh]
      show (A + (star omega3) • B + omega3 • C) * (A + omega3 • B + (star omega3) • C) -
          (A + omega3 • B + (star omega3) • C) * (A + (star omega3) • B + omega3 • C) = _
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hsq_diff : star omega3 * star omega3 - omega3 * omega3 = omega3 - star omega3 := by
      have h1' : star omega3 * star omega3 = omega3 := by
        calc
          star omega3 * star omega3 = star (omega3 * omega3) := by rw [star_mul']
          _ = star (star omega3) := by rw [omega3_sq]
          _ = omega3 := star_star _
      rw [h1', omega3_sq]
    rw [hmul, hsq_diff, omega3_sub_conj]
    simp only [smul_add]
    rfl
  refine ⟨hcomm, ?_⟩
  rw [hcomm]
  unfold frobSq
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
  have hcoef : star (Complex.I * (Real.sqrt 3 : ℂ)) * (Complex.I * (Real.sqrt 3 : ℂ)) = (3 : ℂ) := by
    have h3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    calc
      -Complex.I * (Real.sqrt 3 : ℂ) * (Complex.I * (Real.sqrt 3 : ℂ))
          = ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) * (-(Complex.I * Complex.I)) := by ring
      _ = 3 * (-(-1)) := by rw [h3, Complex.I_mul_I]
      _ = 3 := by ring
  rw [hcoef]
  simp [Complex.mul_re]

/-- Zero-spectral-theorem proof that `T = M_A + ω M_B + ω² M_C` is a contraction (`1 - T Tᴴ ≥ 0`)
whenever `M_A = E_Aᴴ E_A`, `M_B = E_Bᴴ E_B`, `M_C = E_Cᴴ E_C` satisfy `M_A + M_B + M_C ≤ 1`. -/
theorem psd_povm_root_of_unity_contraction [DecidableEq n]
    (EA EB EC : Matrix n n ℂ)
    (hsum : (1 - (EAᴴ * EA + EBᴴ * EB + ECᴴ * EC)).PosSemidef) :
    let T := EAᴴ * EA + omega3 • (EBᴴ * EB) + (star omega3) • (ECᴴ * EC)
    (1 - T * Tᴴ).PosSemidef := by
  intro T
  have hTh : Tᴴ = EAᴴ * EA + (star omega3) • (EBᴴ * EB) + omega3 • (ECᴴ * EC) := by
    show (EAᴴ * EA + omega3 • (EBᴴ * EB) + (star omega3) • (ECᴴ * EC))ᴴ = _
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, star_star]
  have hHerm : (1 - T * Tᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
  have him : (star x ⬝ᵥ ((1 - T * Tᴴ) *ᵥ x)).im = 0 := by
    have hconj : star (star x ⬝ᵥ ((1 - T * Tᴴ) *ᵥ x)) = star x ⬝ᵥ ((1 - T * Tᴴ) *ᵥ x) := by
      calc
        star (star x ⬝ᵥ ((1 - T * Tᴴ) *ᵥ x))
            = star ((1 - T * Tᴴ) *ᵥ x) ⬝ᵥ x := by
              rw [Matrix.star_dotProduct, star_star, dotProduct_comm]
        _ = (star x ᵥ* (1 - T * Tᴴ)) ⬝ᵥ x := by rw [Matrix.star_mulVec, hHerm.eq]
        _ = star x ⬝ᵥ ((1 - T * Tᴴ) *ᵥ x) := (Matrix.dotProduct_mulVec _ _ _).symm
    exact Complex.conj_eq_iff_im.mp hconj
  rw [Complex.le_def]
  refine ⟨?_, him.symm⟩
  set w : n → ℂ := Tᴴ *ᵥ x
  have norm_nonneg : ∀ v : n → ℂ, 0 ≤ (star v ⬝ᵥ v).re := by
    intro v
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have hmul : (star (v i) * v i).re = (v i).re * (v i).re + (v i).im * (v i).im := by
      simp [Complex.mul_re]
    rw [hmul]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have h1 := norm_nonneg (EA *ᵥ w - EA *ᵥ x)
  have h2 := norm_nonneg (EB *ᵥ w - (star omega3) • (EB *ᵥ x))
  have h3 := norm_nonneg (EC *ᵥ w - omega3 • (EC *ᵥ x))
  have hexp_diff : ∀ u v : n → ℂ,
      (star (u - v) ⬝ᵥ (u - v)).re =
        (star u ⬝ᵥ u).re + (star v ⬝ᵥ v).re - 2 * (star u ⬝ᵥ v).re := by
    intro u v
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    simp only [Complex.sub_re]
    have hsym : (star v ⬝ᵥ u).re = (star u ⬝ᵥ v).re := by
      have hc : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
        rw [Matrix.star_dotProduct, star_star, dotProduct_comm]
      rw [← hc]
      exact Complex.conj_re _
    linarith
  rw [hexp_diff] at h1 h2 h3
  have hscB : (star ((star omega3) • (EB *ᵥ x)) ⬝ᵥ ((star omega3) • (EB *ᵥ x))).re =
      (star (EB *ᵥ x) ⬝ᵥ (EB *ᵥ x)).re := by
    rw [star_smul, star_star, smul_dotProduct, dotProduct_smul, smul_smul,
      omega3_mul_conj, one_smul]
  have hscC : (star (omega3 • (EC *ᵥ x)) ⬝ᵥ (omega3 • (EC *ᵥ x))).re =
      (star (EC *ᵥ x) ⬝ᵥ (EC *ᵥ x)).re := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul,
      conj_omega3_mul, one_smul]
  rw [hscB] at h2
  rw [hscC] at h3
  have hE_quad : ∀ (E : Matrix n n ℂ) (u v : n → ℂ),
      star (E *ᵥ u) ⬝ᵥ (E *ᵥ v) = star u ⬝ᵥ ((Eᴴ * E) *ᵥ v) := by
    intro E u v
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hcross :
      (star (EA *ᵥ w) ⬝ᵥ (EA *ᵥ x)).re
        + (star (EB *ᵥ w) ⬝ᵥ ((star omega3) • (EB *ᵥ x))).re
        + (star (EC *ᵥ w) ⬝ᵥ (omega3 • (EC *ᵥ x))).re = (star w ⬝ᵥ w).re := by
    have ha : star (EA *ᵥ w) ⬝ᵥ (EA *ᵥ x) = star w ⬝ᵥ ((EAᴴ * EA) *ᵥ x) := hE_quad EA w x
    have hb : star (EB *ᵥ w) ⬝ᵥ ((star omega3) • (EB *ᵥ x)) =
        star w ⬝ᵥ (((star omega3) • (EBᴴ * EB)) *ᵥ x) := by
      rw [dotProduct_smul, hE_quad EB w x, Matrix.smul_mulVec, dotProduct_smul]
    have hc : star (EC *ᵥ w) ⬝ᵥ (omega3 • (EC *ᵥ x)) =
        star w ⬝ᵥ ((omega3 • (ECᴴ * EC)) *ᵥ x) := by
      rw [dotProduct_smul, hE_quad EC w x, Matrix.smul_mulVec, dotProduct_smul]
    rw [ha, hb, hc, ← Complex.add_re, ← Complex.add_re, ← dotProduct_add, ← dotProduct_add,
      ← Matrix.add_mulVec, ← Matrix.add_mulVec, ← hTh]
  have hbound : ∀ v : n → ℂ,
      (star (EA *ᵥ v) ⬝ᵥ (EA *ᵥ v)).re
        + (star (EB *ᵥ v) ⬝ᵥ (EB *ᵥ v)).re
        + (star (EC *ᵥ v) ⬝ᵥ (EC *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
    intro v
    have hv := (Complex.le_def.mp (hsum.dotProduct_mulVec_nonneg v)).1
    simp only [Complex.zero_re] at hv
    have hrew :
        star v ⬝ᵥ ((1 - (EAᴴ * EA + EBᴴ * EB + ECᴴ * EC)) *ᵥ v) =
          star v ⬝ᵥ v - (star (EA *ᵥ v) ⬝ᵥ (EA *ᵥ v)
            + star (EB *ᵥ v) ⬝ᵥ (EB *ᵥ v) + star (EC *ᵥ v) ⬝ᵥ (EC *ᵥ v)) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
        Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
        hE_quad EA v v, hE_quad EB v v, hE_quad EC v v]
    rw [hrew, Complex.sub_re, Complex.add_re, Complex.add_re] at hv
    linarith
  have hbw := hbound w
  have hbx := hbound x
  have hgoal :
      (star x ⬝ᵥ ((1 - T * Tᴴ) *ᵥ x)).re = (star x ⬝ᵥ x).re - (star w ⬝ᵥ w).re := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    have hTT : star x ⬝ᵥ ((T * Tᴴ) *ᵥ x) = star w ⬝ᵥ w := by
      show star x ⬝ᵥ ((T * Tᴴ) *ᵥ x) = star (Tᴴ *ᵥ x) ⬝ᵥ (Tᴴ *ᵥ x)
      rw [hE_quad Tᴴ x x, Matrix.conjTranspose_conjTranspose]
    rw [hTT]
  simp only [Complex.zero_re]
  rw [hgoal]
  linarith

/-- **Theorem 2 (Sharp `8/9` 3-Matrix Non-Commutative Trinomial Theorem, All `d ≥ 1`).**
For any finite `n`, Hermitian `R` (`S = R² = A + B + C`), and PSD matrices
`A = R (EAᴴ EA) R`, `B = R (EBᴴ EB) R`, `C = R (ECᴴ EC) R` with `EAᴴ EA + EBᴴ EB + ECᴴ EC ≤ 1`:
`(8/9) Re tr((A + B + C)⁴) ≤ ∑_{a+b+c=4} C(4; a, b, c) Re tr(Aᵃ Bᵇ Cᶜ)`. -/
theorem noncommutative_trinomial_eight_ninths [DecidableEq n]
    {R : Matrix n n ℂ} (hR : R.IsHermitian)
    (EA EB EC : Matrix n n ℂ)
    (hsum : (1 - (EAᴴ * EA + EBᴴ * EB + ECᴴ * EC)).PosSemidef)
    (hABC : R * (EAᴴ * EA) * R + R * (EBᴴ * EB) * R + R * (ECᴴ * EC) * R = R * R) :
    let A := R * (EAᴴ * EA) * R
    let B := R * (EBᴴ * EB) * R
    let C := R * (ECᴴ * EC) * R
    (8 / 9 : ℝ) * (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re ≤
      trinomialQuarticSum A B C := by
  intro A B C
  have hA : A.IsHermitian := by
    show (R * (EAᴴ * EA) * R)ᴴ = R * (EAᴴ * EA) * R
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR.eq, Matrix.mul_assoc]
  have hB : B.IsHermitian := by
    show (R * (EBᴴ * EB) * R)ᴴ = R * (EBᴴ * EB) * R
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR.eq, Matrix.mul_assoc]
  have hC : C.IsHermitian := by
    show (R * (ECᴴ * EC) * R)ᴴ = R * (ECᴴ * EC) * R
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR.eq, Matrix.mul_assoc]
  set T := EAᴴ * EA + omega3 • (EBᴴ * EB) + (star omega3) • (ECᴴ * EC)
  have hT : (1 - T * Tᴴ).PosSemidef := psd_povm_root_of_unity_contraction EA EB EC hsum
  have hW_eq : R * T * R = A + omega3 • B + (star omega3) • C := by
    simp only [T, A, B, C, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hpara := contraction_self_commutator_parallelogram hR hT
  dsimp only at hpara
  have hnn : 0 ≤ frobSq (R * R * (R * R) - (R * T * R)ᴴ * (R * T * R) - (R * T * R) * (R * T * R)ᴴ) :=
    frobSq_nonneg _
  have hW_comm := (root_of_unity_self_commutator hA hB hC).2
  rw [← hW_eq] at hW_comm
  have hgram := commutator_gram_quartic_identity hA hB hC
  dsimp only at hgram
  have hthird := commutator_gram_third_bound (A * B - B * A) (B * C - C * B) (C * A - A * C)
  have hS4 :
      (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re =
        (((R * R) * (R * R) * (R * R) * (R * R)).trace).re := by
    rw [show A + B + C = R * R from hABC]
  rw [hS4] at hgram ⊢
  linarith

/-- Sharpness of Theorem 2: the `2×2` qubit Mercedes-Benz POVM
`A_r = (1/3)(I₂ + u_r · σ)` achieves exact equality `trinomialQuarticSum = 16/9 = (8/9) * 2`. -/
theorem mercedes_benz_povm_sharpness :
    let A0 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 3 : ℂ) • !![1, 1; 1, 1]
    let A1 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 3 : ℂ) • !![1, star omega3; omega3, 1]
    let A2 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 3 : ℂ) • !![1, omega3; star omega3, 1]
    A0 + A1 + A2 = 1 ∧
      (((A0 + A1 + A2) * (A0 + A1 + A2) * (A0 + A1 + A2) * (A0 + A1 + A2)).trace).re = 2 ∧
      trinomialQuarticSum A0 A1 A2 = 16 / 9 := by
  intro A0 A1 A2
  have hsum_w : (1 : ℂ) + omega3 + star omega3 = 0 := by
    apply Complex.ext
    · simp [omega3]; ring
    · simp [omega3]
  have hsum_w' : (1 : ℂ) + star omega3 + omega3 = 0 := by
    rw [add_right_comm]; exact hsum_w
  have hw0 : (1 : ℂ) + omega3 + (starRingEnd ℂ) omega3 = 0 := by
    rw [← Complex.star_def]; exact hsum_w
  have hw_diff : omega3 - (starRingEnd ℂ) omega3 = Complex.I * (Real.sqrt 3 : ℂ) := by
    rw [← Complex.star_def]; exact omega3_sub_conj
  have hA_sum : A0 + A1 + A2 = 1 := by
    dsimp only [A0, A1, A2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    all_goals first | (norm_num; done) | linear_combination (1 / 3 : ℂ) * hw0
  have htrS4 :
      (((A0 + A1 + A2) * (A0 + A1 + A2) * (A0 + A1 + A2) * (A0 + A1 + A2)).trace).re = 2 := by
    rw [hA_sum]
    simp [Matrix.trace, Matrix.diag]
  have hthird_conj : star (1 / 3 : ℂ) = (1 / 3 : ℂ) := by norm_num
  have hA0h : A0.IsHermitian := by
    show A0ᴴ = A0; dsimp only [A0]
    rw [Matrix.conjTranspose_smul, hthird_conj]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose]
  have hA1h : A1.IsHermitian := by
    show A1ᴴ = A1; dsimp only [A1]
    rw [Matrix.conjTranspose_smul, hthird_conj]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose]
  have hA2h : A2.IsHermitian := by
    show A2ᴴ = A2; dsimp only [A2]
    rw [Matrix.conjTranspose_smul, hthird_conj]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose]
  -- Use the commutator-Gram identity: X = Y = Z = (i √3 / 9) σ_z!
  have hgram := commutator_gram_quartic_identity hA0h hA1h hA2h
  dsimp only at hgram
  rw [htrS4] at hgram
  have hX : A0 * A1 - A1 * A0 = ((Complex.I * (Real.sqrt 3 : ℂ)) / 9) • !![1, 0; 0, -1] := by
    dsimp only [A0, A1]
    ext i j; fin_cases i <;> fin_cases j
    · simp; linear_combination (1 / 9 : ℂ) * hw_diff
    · simp; ring
    · simp; ring
    · simp; linear_combination -(1 / 9 : ℂ) * hw_diff
  have hY : A1 * A2 - A2 * A1 = ((Complex.I * (Real.sqrt 3 : ℂ)) / 9) • !![1, 0; 0, -1] := by
    have hsq_diff : ((starRingEnd ℂ) omega3) ^ 2 - omega3 ^ 2 = Complex.I * (Real.sqrt 3 : ℂ) := by
      have h1 : (starRingEnd ℂ) omega3 * (starRingEnd ℂ) omega3 = omega3 := by
        rw [← Complex.star_def]
        calc star omega3 * star omega3 = star (omega3 * omega3) := by rw [star_mul']
        _ = star (star omega3) := by rw [omega3_sq]
        _ = omega3 := star_star _
      rw [sq, sq, h1, omega3_sq, omega3_sub_conj]
    dsimp only [A1, A2]
    ext i j; fin_cases i <;> fin_cases j
    · simp; linear_combination (1 / 9 : ℂ) * hsq_diff
    · simp; ring
    · simp; ring
    · simp; linear_combination -(1 / 9 : ℂ) * hsq_diff
  have hZ : A2 * A0 - A0 * A2 = ((Complex.I * (Real.sqrt 3 : ℂ)) / 9) • !![1, 0; 0, -1] := by
    dsimp only [A2, A0]
    ext i j; fin_cases i <;> fin_cases j
    · simp; linear_combination (1 / 9 : ℂ) * hw_diff
    · simp; ring
    · simp; ring
    · simp; linear_combination -(1 / 9 : ℂ) * hw_diff
  have hdiag_frob : ∀ (c : ℂ),
      frobSq (c • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)) = 2 * (star c * c).re := by
    intro c
    unfold frobSq
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
    have htr : ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![1, 0; 0, -1]).trace = 2 := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two]
      norm_num
    rw [htr, smul_eq_mul]
    simp [mul_comm]
  have hcoef9 : (star ((Complex.I * (Real.sqrt 3 : ℂ)) / 9) * ((Complex.I * (Real.sqrt 3 : ℂ)) / 9)).re = 1 / 27 := by
    have h3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hc : star ((Complex.I * (Real.sqrt 3 : ℂ)) / 9) * ((Complex.I * (Real.sqrt 3 : ℂ)) / 9) = (1 / 27 : ℂ) := by
      rw [Complex.star_def, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      calc
        (-Complex.I * (Real.sqrt 3 : ℂ)) / 9 * (Complex.I * (Real.sqrt 3 : ℂ) / 9)
            = ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) * (-(Complex.I * Complex.I)) / 81 := by ring
        _ = 3 * (-(-1)) / 81 := by rw [h3, Complex.I_mul_I]
        _ = 1 / 27 := by norm_num
    rw [hc]; norm_num
  have hcoef3 : (star ((Complex.I * (Real.sqrt 3 : ℂ)) / 3) * ((Complex.I * (Real.sqrt 3 : ℂ)) / 3)).re = 1 / 3 := by
    have h3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hc : star ((Complex.I * (Real.sqrt 3 : ℂ)) / 3) * ((Complex.I * (Real.sqrt 3 : ℂ)) / 3) = (1 / 3 : ℂ) := by
      rw [Complex.star_def, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      calc
        (-Complex.I * (Real.sqrt 3 : ℂ)) / 3 * (Complex.I * (Real.sqrt 3 : ℂ) / 3)
            = ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) * (-(Complex.I * Complex.I)) / 9 := by ring
        _ = 3 * (-(-1)) / 9 := by rw [h3, Complex.I_mul_I]
        _ = 1 / 3 := by norm_num
    rw [hc]; norm_num
  have hfX : frobSq (A0 * A1 - A1 * A0) = 2 / 27 := by
    rw [hX, hdiag_frob, hcoef9]; norm_num
  have hfY : frobSq (A1 * A2 - A2 * A1) = 2 / 27 := by rw [hY, ← hX]; exact hfX
  have hfZ : frobSq (A2 * A0 - A0 * A2) = 2 / 27 := by rw [hZ, ← hX]; exact hfX
  have hfSum : frobSq ((A0 * A1 - A1 * A0) + (A1 * A2 - A2 * A1) + (A2 * A0 - A0 * A2)) = 2 / 3 := by
    rw [hX, hY, hZ]
    have hcomb :
        ((Complex.I * (Real.sqrt 3 : ℂ)) / 9) • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)
        + ((Complex.I * (Real.sqrt 3 : ℂ)) / 9) • !![1, 0; 0, -1]
        + ((Complex.I * (Real.sqrt 3 : ℂ)) / 9) • !![1, 0; 0, -1] =
        ((Complex.I * (Real.sqrt 3 : ℂ)) / 3) • !![1, 0; 0, -1] := by
      rw [← add_smul, ← add_smul]; congr 1; ring
    rw [hcomb, hdiag_frob, hcoef3]; norm_num
  refine ⟨hA_sum, htrS4, ?_⟩
  linarith

/-- Concrete `2×2` integer PSD witness disproving constant `1` in 3-matrix quartic trinomial:
`A = diag(2,0)`, `B = [[1,1],[1,1]]`, `C = [[1,-1],[-1,3]]` satisfy `A, B, C ≥ 0`,
`tr((A+B+C)⁴) = 512`, and `trinomialQuarticSum A B C = 488` (exact integer gap `-24`). -/
theorem integer_psd_trinomial_violation :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 1]
    let C : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; -1, 3]
    A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧
      (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re = 512 ∧
      trinomialQuarticSum A B C = 488 := by
  intro A B C
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hconj2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have hA_psd : A.PosSemidef := by
    let MA : Matrix (Fin 2) (Fin 2) ℂ := !![(Real.sqrt 2 : ℂ), 0; 0, 0]
    have hEq : A = MAᴴ * MA := by
      dsimp only [A, MA]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two, hsq2]
    rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self MA
  have hB_psd : B.PosSemidef := by
    let MB : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0]
    have hEq : B = MBᴴ * MB := by
      dsimp only [B, MB]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two]
    rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self MB
  have hC_psd : C.PosSemidef := by
    let MC : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; 0, (Real.sqrt 2 : ℂ)]
    have hEq : C = MCᴴ * MC := by
      dsimp only [C, MC]
      ext i j; (fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two, hsq2]); norm_num
    rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self MC
  have hS : A + B + C = (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp only [A, B, C]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have htr512 : (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re = 512 := by
    rw [hS]; simp [Matrix.trace, Matrix.diag]; norm_num
  have hgram := commutator_gram_quartic_identity hA_psd.isHermitian hB_psd.isHermitian hC_psd.isHermitian
  dsimp only at hgram
  rw [htr512] at hgram
  have hX : A * B - B * A = !![0, 2; -2, 0] := by
    dsimp only [A, B]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hY : B * C - C * B = !![0, 2; -2, 0] := by
    dsimp only [B, C]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hZ : C * A - A * C = !![0, 2; -2, 0] := by
    dsimp only [C, A]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hf : frobSq (!![0, 2; -2, 0] : Matrix (Fin 2) (Fin 2) ℂ) = 8 := by
    simp [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two]
    norm_num
  have hfSum : frobSq ((A * B - B * A) + (B * C - C * B) + (C * A - A * C)) = 72 := by
    rw [hX, hY, hZ]
    simp [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two]
    norm_num
  rw [hfSum, hX, hY, hZ, hf] at hgram
  refine ⟨hA_psd, hB_psd, hC_psd, htr512, ?_⟩
  linarith

/-- Exact algebraic collapse of the `m`-gon qubit POVM orbit sum
`-3m(m-2) + 3m(m-1)(1 - c²) - 3m(1 + c²) = -3 m² c²` (`c = cot(π/m)`), yielding relative
deficit `(3 / m²) cot²(π / m)`. -/
theorem mgon_deficit_algebraic_identity (m c : ℝ) :
    -3 * m * (m - 2) + 3 * m * (m - 1) * (1 - c ^ 2) - 3 * m * (1 + c ^ 2) = -3 * m ^ 2 * c ^ 2 := by
  ring

end NonCommutativeTrinomial

/-! ## Part 3: Theorem 3 — Exact `d = 2` Operator-Lift, Full Zhang Conj. 5.5 Resolution, & `f⁽⁴⁾ > 0` Counterexample -/

section QubitOperatorLiftAndZhangConj55

/-- Even and odd parts of `t ↦ f(c + t)` around the mean trace center `c`. -/
noncomputable def fEven (f : ℝ → ℝ) (c t : ℝ) : ℝ := (f (c + t) + f (c - t)) / 2
noncomputable def fOdd (f : ℝ → ℝ) (c t : ℝ) : ℝ := (f (c + t) - f (c - t)) / 2

/-- **Theorem 3(a) (Exact `d = 2` Operator-Lift Spectrum).**
For arbitrary `f : ℝ → ℝ` and arbitrary `A, B ∈ H₂` parameterized in their common Bloch plane
`A = c_A I + α σ_z`, `B = c_B I + β (cosθ σ_z + sinθ σ_x)` (`cosθ² + sinθ² = 1`),
the symmetric operator lift `R_f(A, B) = (1/2) ∑_{i,j} f(λ_i + μ_j)(P_i Q_j + Q_j P_i)`
satisfies exact trace `2(p f_e(α+β) + q f_e(α-β))` and
`(R_f - center • I)² = (p f_o(α+β)² + q f_o(α-β)²) • I`,
establishing `λ_{1,2}(R_f(A, B)) = (p f_e(α+β) + q f_e(α-β)) ± √(p f_o(α+β)² + q f_o(α-β)²)`. -/
theorem qubit_operator_lift_trace_and_bloch_norm (f : ℝ → ℝ)
    (cA cB α β cosθ sinθ : ℝ) (hcs : cosθ ^ 2 + sinθ ^ 2 = 1) :
    let P_p : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let P_m : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let Q_p : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / 2 : ℝ) • !![1 + cosθ, sinθ; sinθ, 1 - cosθ]
    let Q_m : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / 2 : ℝ) • !![1 - cosθ, -sinθ; -sinθ, 1 + cosθ]
    let R_f :=
      (f ((cA + α) + (cB + β)) / 2) • (P_p * Q_p + Q_p * P_p)
      + (f ((cA + α) + (cB - β)) / 2) • (P_p * Q_m + Q_m * P_p)
      + (f ((cA - α) + (cB + β)) / 2) • (P_m * Q_p + Q_p * P_m)
      + (f ((cA - α) + (cB - β)) / 2) • (P_m * Q_m + Q_m * P_m)
    let c := cA + cB
    let p := (1 + cosθ) / 2
    let q := (1 - cosθ) / 2
    let center := p * fEven f c (α + β) + q * fEven f c (α - β)
    let radSq := p * (fOdd f c (α + β)) ^ 2 + q * (fOdd f c (α - β)) ^ 2
    R_f.trace = 2 * center ∧
      (R_f - center • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (R_f - center • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = radSq • 1 := by
  intro P_p P_m Q_p Q_m R_f c p q center radSq
  have heq1 : (cA + α) + (cB + β) = c + (α + β) := by ring
  have heq2 : (cA + α) + (cB - β) = c + (α - β) := by ring
  have heq3 : (cA - α) + (cB + β) = c - (α - β) := by ring
  have heq4 : (cA - α) + (cB - β) = c - (α + β) := by ring
  set v1 := f (c + (α + β))
  set v2 := f (c + (α - β))
  set v3 := f (c - (α - β))
  set v4 := f (c - (α + β))
  have hRf_eq : R_f = !![(1 + cosθ) / 2 * v1 + (1 - cosθ) / 2 * v2,
        sinθ / 4 * (v1 - v2 + v3 - v4);
      sinθ / 4 * (v1 - v2 + v3 - v4),
        (1 - cosθ) / 2 * v3 + (1 + cosθ) / 2 * v4] := by
    dsimp only [R_f, P_p, P_m, Q_p, Q_m]
    rw [heq1, heq2, heq3, heq4]
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp; ring
  have hcenter : center = ((1 + cosθ) * (v1 + v4) + (1 - cosθ) * (v2 + v3)) / 4 := by
    dsimp only [center, p, q, fEven]; ring
  have hradSq : radSq = ((1 + cosθ) * (v1 - v4) ^ 2 + (1 - cosθ) * (v2 - v3) ^ 2) / 8 := by
    dsimp only [radSq, p, q, fOdd]; ring
  refine ⟨?_, ?_⟩
  · rw [hRf_eq, hcenter]
    simp [Matrix.trace, Matrix.diag]; ring
  · rw [hRf_eq, hcenter, hradSq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination ((v1 - v2 + v3 - v4) ^ 2 / 16) * hcs | ring

/-- Elementary convexity of `u ↦ uᵐ` on `[0, ∞)` for every `m : ℕ` (strict for `m ≥ 2`, `p, q > 0`, `x ≠ y`). -/
lemma pow_convex_combo_le (m : ℕ) {p q x y : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p * x + q * y) ^ m ≤ p * x ^ m + q * y ^ m := by
  induction m with
  | zero => simp [hpq]
  | succ k ih =>
    have hnonneg : 0 ≤ p * x + q * y := by positivity
    have hmul : (p * x + q * y) ^ (k + 1) ≤ (p * x + q * y) * (p * x ^ k + q * y ^ k) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih hnonneg
    have hcheb : (p * x + q * y) * (p * x ^ k + q * y ^ k) ≤ p * x ^ (k + 1) + q * y ^ (k + 1) := by
      have hdiff :
          p * x ^ (k + 1) + q * y ^ (k + 1) - (p * x + q * y) * (p * x ^ k + q * y ^ k) =
            p * q * (x - y) * (x ^ k - y ^ k) := by
        have hp1 : p * (1 - p) = p * q := by nlinarith
        have hq1 : q * (1 - q) = p * q := by nlinarith
        calc
          p * x ^ (k + 1) + q * y ^ (k + 1) - (p * x + q * y) * (p * x ^ k + q * y ^ k)
              = p * (1 - p) * x ^ (k + 1) + q * (1 - q) * y ^ (k + 1)
                - p * q * (x * y ^ k + y * x ^ k) := by ring
          _ = p * q * x ^ (k + 1) + p * q * y ^ (k + 1) - p * q * (x * y ^ k + y * x ^ k) := by
              rw [hp1, hq1]
          _ = p * q * (x - y) * (x ^ k - y ^ k) := by ring
      have hmono : 0 ≤ (x - y) * (x ^ k - y ^ k) := by
        rcases le_total x y with hxy | hyx
        · have hpk : x ^ k ≤ y ^ k := pow_le_pow_left₀ hx hxy k
          nlinarith
        · have hpk : y ^ k ≤ x ^ k := pow_le_pow_left₀ hy hyx k
          nlinarith
      nlinarith [mul_nonneg (mul_nonneg hp hq) hmono]
    linarith

lemma pow_convex_combo_lt {m : ℕ} (hm : 2 ≤ m) {p q x y : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : x ≠ y) :
    (p * x + q * y) ^ m < p * x ^ m + q * y ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h1 : (p * x + q * y) ^ (k + 1) ≤ p * x ^ (k + 1) + q * y ^ (k + 1) :=
    pow_convex_combo_le (k + 1) (le_of_lt hp) (le_of_lt hq) hpq hx hy
  have hnonneg : 0 ≤ p * x + q * y := by positivity
  have hmul : (p * x + q * y) ^ (k + 2) ≤ (p * x + q * y) * (p * x ^ (k + 1) + q * y ^ (k + 1)) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left h1 hnonneg
  have hdiff :
      p * x ^ (k + 2) + q * y ^ (k + 2) - (p * x + q * y) * (p * x ^ (k + 1) + q * y ^ (k + 1)) =
        p * q * (x - y) * (x ^ (k + 1) - y ^ (k + 1)) := by
    have hp1 : p * (1 - p) = p * q := by nlinarith
    have hq1 : q * (1 - q) = p * q := by nlinarith
    calc
      p * x ^ (k + 2) + q * y ^ (k + 2) - (p * x + q * y) * (p * x ^ (k + 1) + q * y ^ (k + 1))
          = p * (1 - p) * x ^ (k + 2) + q * (1 - q) * y ^ (k + 2)
            - p * q * (x * y ^ (k + 1) + y * x ^ (k + 1)) := by ring
      _ = p * q * x ^ (k + 2) + p * q * y ^ (k + 2)
          - p * q * (x * y ^ (k + 1) + y * x ^ (k + 1)) := by rw [hp1, hq1]
      _ = p * q * (x - y) * (x ^ (k + 1) - y ^ (k + 1)) := by ring
  have hpos : 0 < (x - y) * (x ^ (k + 1) - y ^ (k + 1)) := by
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · have hlt : x ^ (k + 1) < y ^ (k + 1) := pow_lt_pow_left₀ hxy hx (Nat.succ_ne_zero k)
      nlinarith
    · have hlt : y ^ (k + 1) < x ^ (k + 1) := pow_lt_pow_left₀ hyx hy (Nat.succ_ne_zero k)
      nlinarith
  have hstrict : 0 < p * q * (x - y) * (x ^ (k + 1) - y ^ (k + 1)) := by
    have hpq_pos : 0 < p * q := mul_pos hp hq
    nlinarith
  linarith

/-- Even/odd binomial expansions of `(c + t)^k ± (c - t)^k`. -/
lemma fEven_pow_eq (k : ℕ) (c t : ℝ) :
    fEven (fun x => x ^ k) c t =
      ∑ j ∈ Finset.range (k + 1),
        if Even j then (Nat.choose k j : ℝ) * c ^ (k - j) * (t ^ 2) ^ (j / 2) else 0 := by
  unfold fEven
  dsimp only
  rw [add_comm c t, add_pow, sub_eq_add_neg, add_comm c (-t), add_pow]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    have hneg : (-t) ^ (m + m) = t ^ (m + m) := by
      rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
    have hdiv : (m + m) / 2 = m := by omega
    rw [ite_eq_left hev, hneg, hdiv]
    have ht2 : t ^ (m + m) = (t ^ 2) ^ m := by rw [← two_mul, pow_mul]
    rw [ht2]
    ring
  · have hodd : ¬ Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
    have hneg : (-t) ^ (2 * m + 1) = -(t ^ (2 * m + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    rw [ite_eq_right hodd, hneg]
    ring

lemma fOdd_pow_eq (k : ℕ) (c t : ℝ) :
    fOdd (fun x => x ^ k) c t =
      t * ∑ j ∈ Finset.range (k + 1),
        if Odd j then (Nat.choose k j : ℝ) * c ^ (k - j) * (t ^ 2) ^ (j / 2) else 0 := by
  unfold fOdd
  dsimp only
  rw [add_comm c t, add_pow, sub_eq_add_neg c t, add_comm c (-t), add_pow,
    ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hnot : ¬ Odd (m + m) := by
      rw [Nat.not_odd_iff_even]; exact ⟨m, rfl⟩
    have hneg : (-t) ^ (m + m) = t ^ (m + m) := by
      rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
    rw [ite_eq_right hnot, hneg]
    ring
  · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hneg : (-t) ^ (2 * m + 1) = -(t ^ (2 * m + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [ite_eq_left hodd, hneg, hdiv]
    have ht2 : t ^ (2 * m + 1) = (t ^ 2) ^ m * t := by rw [pow_succ, pow_mul]
    rw [ht2]
    ring

/-- Helper: nonnegative polynomial `u ↦ u * (∑ a_j u^{e_j})²` is convex on `[0, ∞)`. -/
private lemma sq_sum_nonneg_poly_convex {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (e : ι → ℕ) (ha : ∀ j ∈ s, 0 ≤ a j)
    {p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (p * x + q * y) * (∑ j ∈ s, a j * (p * x + q * y) ^ (e j)) ^ 2 ≤
      p * (x * (∑ j ∈ s, a j * x ^ (e j)) ^ 2) +
        q * (y * (∑ j ∈ s, a j * y ^ (e j)) ^ 2) := by
  set u := p * x + q * y
  have expand : ∀ z : ℝ,
      z * (∑ j ∈ s, a j * z ^ (e j)) ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, (a i * a j) * z ^ (e i + e j + 1) := by
    intro z
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, pow_add]
    ring
  rw [expand u, expand x, expand y, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hcoef : 0 ≤ a i * a j := mul_nonneg (ha i hi) (ha j hj)
  have hpow := pow_convex_combo_le (e i + e j + 1) hp hq hpq hx hy
  nlinarith

/-- **Theorem 3(a) — Resolution of Zhang Conjecture 5.5 at `d = 2` (All Even `k = 2n ≥ 0`).**
For every even `k = 2n ≥ 0`, every `c ∈ ℝ` (including negative trace!), and every `α, β ≥ 0`,
`p, q ≥ 0` with `p + q = 1`, setting `r = √(p(α+β)² + q(α-β)²)`, BOTH weak majorization
inequalities hold:
- trace: `f_e(r) ≤ p f_e(α+β) + q f_e(α-β)`,
- top eigenvalue: `f_e(r) + |f_o(r)| ≤ p f_e(α+β) + q f_e(α-β) + √(p f_o(α+β)² + q f_o(α-β)²)`. -/
theorem zhang_conj55_d2_even_all_k (n : ℕ) (c α β p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    let f := fun x : ℝ => x ^ (2 * n)
    let r := Real.sqrt (p * (α + β) ^ 2 + q * (α - β) ^ 2)
    fEven f c r ≤ p * fEven f c (α + β) + q * fEven f c (α - β) ∧
      fEven f c r + |fOdd f c r| ≤
        p * fEven f c (α + β) + q * fEven f c (α - β) +
          Real.sqrt (p * (fOdd f c (α + β)) ^ 2 + q * (fOdd f c (α - β)) ^ 2) := by
  intro f r
  set x := (α + β) ^ 2
  set y := (α - β) ^ 2
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  have hr2 : r ^ 2 = p * x + q * y := Real.sq_sqrt (by positivity)
  have htrace : fEven f c r ≤ p * fEven f c (α + β) + q * fEven f c (α - β) := by
    simp only [f, fEven_pow_eq, hr2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hev : Even j
    · rw [ite_eq_left hev, ite_eq_left hev, ite_eq_left hev]
      have hsub_ev : Even (2 * n - j) := by
        rcases hev with ⟨m, rfl⟩
        have hle : m + m ≤ 2 * n := by
          have := Finset.mem_range.mp hj; omega
        exact ⟨n - m, by omega⟩
      have hc_nn : 0 ≤ c ^ (2 * n - j) := hsub_ev.pow_nonneg c
      have hcoef : 0 ≤ (Nat.choose (2 * n) j : ℝ) * c ^ (2 * n - j) :=
        mul_nonneg (Nat.cast_nonneg _) hc_nn
      have hpow := pow_convex_combo_le (j / 2) hp hq hpq hx hy
      nlinarith
    · simp [hev]
  have hodd_sq : (fOdd f c r) ^ 2 ≤ p * (fOdd f c (α + β)) ^ 2 + q * (fOdd f c (α - β)) ^ 2 := by
    -- Pull out factor `c` from each odd-j term: `c^(2n - j) = c * c^(2n - j - 1)` with even exponent!
    have hfactor : ∀ t : ℝ,
        (fOdd f c t) ^ 2 =
          c ^ 2 * (t ^ 2 * (∑ j ∈ Finset.range (2 * n + 1),
            (if Odd j then (Nat.choose (2 * n) j : ℝ) * c ^ (2 * n - j - 1) else 0) *
              (t ^ 2) ^ (j / 2)) ^ 2) := by
      intro t
      rw [fOdd_pow_eq]
      have hsum :
          (∑ j ∈ Finset.range (2 * n + 1),
            if Odd j then (Nat.choose (2 * n) j : ℝ) * c ^ (2 * n - j) * (t ^ 2) ^ (j / 2) else 0) =
          c * ∑ j ∈ Finset.range (2 * n + 1),
            (if Odd j then (Nat.choose (2 * n) j : ℝ) * c ^ (2 * n - j - 1) else 0) *
              (t ^ 2) ^ (j / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        by_cases hodd : Odd j
        · rw [ite_eq_left hodd, ite_eq_left hodd]
          have hj_lt : j < 2 * n := by
            have hle : j ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rcases hodd with ⟨m, rfl⟩; omega
          have hexp : 2 * n - j = (2 * n - j - 1) + 1 := by omega
          conv_lhs => rw [hexp, pow_succ]
          ring
        · simp [hodd]
      rw [hsum]
      ring
    rw [hfactor r, hfactor (α + β), hfactor (α - β), hr2]
    have ha : ∀ j ∈ Finset.range (2 * n + 1),
        0 ≤ (if Odd j then (Nat.choose (2 * n) j : ℝ) * c ^ (2 * n - j - 1) else 0) := by
      intro j hj
      by_cases hodd : Odd j
      · rw [ite_eq_left hodd]
        have hev : Even (2 * n - j - 1) := by
          have hle : j ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rcases hodd with ⟨m, rfl⟩
          exact ⟨n - m - 1, by omega⟩
        exact mul_nonneg (Nat.cast_nonneg _) (hev.pow_nonneg c)
      · simp [hodd]
    have hconv := sq_sum_nonneg_poly_convex (Finset.range (2 * n + 1))
      (fun j => if Odd j then (Nat.choose (2 * n) j : ℝ) * c ^ (2 * n - j - 1) else 0)
      (fun j => j / 2) ha hp hq hpq hx hy
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    nlinarith
  have hrad : |fOdd f c r| ≤ Real.sqrt (p * (fOdd f c (α + β)) ^ 2 + q * (fOdd f c (α - β)) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hodd_sq
  exact ⟨htrace, by linarith⟩

/-- **Theorem 3(a) — Zhang Conjecture 5.5 at `d = 2` (Odd `k = 2n + 1`, Nonnegative Trace `c ≥ 0`).** -/
theorem zhang_conj55_d2_odd_nonneg_trace (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (α β p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    let f := fun x : ℝ => x ^ (2 * n + 1)
    let r := Real.sqrt (p * (α + β) ^ 2 + q * (α - β) ^ 2)
    fEven f c r ≤ p * fEven f c (α + β) + q * fEven f c (α - β) ∧
      fEven f c r + |fOdd f c r| ≤
        p * fEven f c (α + β) + q * fEven f c (α - β) +
          Real.sqrt (p * (fOdd f c (α + β)) ^ 2 + q * (fOdd f c (α - β)) ^ 2) := by
  intro f r
  set x := (α + β) ^ 2
  set y := (α - β) ^ 2
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  have hr2 : r ^ 2 = p * x + q * y := Real.sq_sqrt (by positivity)
  have htrace : fEven f c r ≤ p * fEven f c (α + β) + q * fEven f c (α - β) := by
    simp only [f, fEven_pow_eq, hr2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hev : Even j
    · rw [ite_eq_left hev, ite_eq_left hev, ite_eq_left hev]
      have hcoef : 0 ≤ (Nat.choose (2 * n + 1) j : ℝ) * c ^ (2 * n + 1 - j) :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hc _)
      have hpow := pow_convex_combo_le (j / 2) hp hq hpq hx hy
      nlinarith
    · simp [hev]
  have hodd_sq : (fOdd f c r) ^ 2 ≤ p * (fOdd f c (α + β)) ^ 2 + q * (fOdd f c (α - β)) ^ 2 := by
    have hfactor : ∀ t : ℝ,
        (fOdd f c t) ^ 2 =
          t ^ 2 * (∑ j ∈ Finset.range (2 * n + 2),
            (if Odd j then (Nat.choose (2 * n + 1) j : ℝ) * c ^ (2 * n + 1 - j) else 0) *
              (t ^ 2) ^ (j / 2)) ^ 2 := by
      intro t
      rw [fOdd_pow_eq]
      have hsum :
          (∑ j ∈ Finset.range (2 * n + 2),
            if Odd j then (Nat.choose (2 * n + 1) j : ℝ) * c ^ (2 * n + 1 - j) * (t ^ 2) ^ (j / 2) else 0) =
          ∑ j ∈ Finset.range (2 * n + 2),
            (if Odd j then (Nat.choose (2 * n + 1) j : ℝ) * c ^ (2 * n + 1 - j) else 0) *
              (t ^ 2) ^ (j / 2) := by
        refine Finset.sum_congr rfl fun j _ => by by_cases hodd : Odd j <;> simp [hodd]
      rw [hsum]; ring
    rw [hfactor r, hfactor (α + β), hfactor (α - β), hr2]
    have ha : ∀ j ∈ Finset.range (2 * n + 2),
        0 ≤ (if Odd j then (Nat.choose (2 * n + 1) j : ℝ) * c ^ (2 * n + 1 - j) else 0) := by
      intro j _
      by_cases hodd : Odd j
      · rw [ite_eq_left hodd]; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hc _)
      · simp [hodd]
    exact sq_sum_nonneg_poly_convex (Finset.range (2 * n + 2))
      (fun j => if Odd j then (Nat.choose (2 * n + 1) j : ℝ) * c ^ (2 * n + 1 - j) else 0)
      (fun j => j / 2) ha hp hq hpq hx hy
  have hrad : |fOdd f c r| ≤ Real.sqrt (p * (fOdd f c (α + β)) ^ 2 + q * (fOdd f c (α - β)) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hodd_sq
  exact ⟨htrace, by linarith⟩

/-- **Theorem 3(a) — Complete Refutation of Zhang Conjecture 5.5 at `d = 2` for All Odd `k ≥ 5` with `tr(A+B) < 0`.**
For every `n ≥ 2` (`k = 2n + 1 ≥ 5`), every `c < 0`, and every non-commuting pair
(`α > 0`, `β > 0`, `p > 0`, `q > 0`, `p + q = 1`), strict trace failure holds:
`p f_e(α + β) + q f_e(α - β) < f_e(r)`. -/
theorem zhang_conj55_d2_odd_neg_trace_strict_fail {n : ℕ} (hn : 2 ≤ n)
    {c α β p q : ℝ} (hc : c < 0) (hα : 0 < α) (hβ : 0 < β)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    let f := fun x : ℝ => x ^ (2 * n + 1)
    let r := Real.sqrt (p * (α + β) ^ 2 + q * (α - β) ^ 2)
    p * fEven f c (α + β) + q * fEven f c (α - β) < fEven f c r := by
  intro f r
  set x := (α + β) ^ 2
  set y := (α - β) ^ 2
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  have hne : x ≠ y := by
    have hdiff : x - y = 4 * α * β := by ring
    nlinarith
  have hr2 : r ^ 2 = p * x + q * y := Real.sq_sqrt (by positivity)
  simp only [f, fEven_pow_eq, hr2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum ?_ ?_
  · intro j hj
    by_cases hev : Even j
    · rw [ite_eq_left hev, ite_eq_left hev, ite_eq_left hev]
      have hsub_odd : Odd (2 * n + 1 - j) := by
        have hle : j ≤ 2 * n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rcases hev with ⟨m, rfl⟩
        exact ⟨n - m, by omega⟩
      have hc_neg : c ^ (2 * n + 1 - j) < 0 := hsub_odd.pow_neg hc
      have hcoef : (Nat.choose (2 * n + 1) j : ℝ) * c ^ (2 * n + 1 - j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_lt hc_neg)
      have hpow := pow_convex_combo_le (j / 2) (le_of_lt hp) (le_of_lt hq) hpq hx hy
      nlinarith
    · simp [hev]
  · refine ⟨4, Finset.mem_range.mpr (by omega), ?_⟩
    have hev4 : Even 4 := ⟨2, rfl⟩
    rw [ite_eq_left hev4, ite_eq_left hev4, ite_eq_left hev4]
    have hsub_odd : Odd (2 * n + 1 - 4) := ⟨n - 2, by omega⟩
    have hc_neg : c ^ (2 * n + 1 - 4) < 0 := hsub_odd.pow_neg hc
    have hch_pos : (0 : ℝ) < (Nat.choose (2 * n + 1) 4 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 4 ≤ 2 * n + 1)
    have hcoef_neg : (Nat.choose (2 * n + 1) 4 : ℝ) * c ^ (2 * n + 1 - 4) < 0 :=
      mul_neg_of_pos_of_neg hch_pos hc_neg
    have hpow_lt : (p * x + q * y) ^ 2 < p * x ^ 2 + q * y ^ 2 :=
      pow_convex_combo_lt (le_refl 2) hp hq hpq hx hy hne
    nlinarith

/-- **Theorem 3(d) (`f⁽⁴⁾ > 0` Separation of Kumar–Meka Thm. 9 from Weak Majorization).**
For `f(x) = x³ - 10x + (1/100) x⁴` (`f⁽⁴⁾(x) = 6/25 > 0` everywhere), at `c = 0`, `α = β = 1`,
`p = q = 1/2` (`A = σ_z`, `B = σ_x`), the trace inequality holds (`tr(R_f) = 4/25 > 2/25 = tr(f(A+B))`),
yet the top eigenvalue violates weak majorization (`λ₁(R_f) = 2/25 + 6√2 < 1/25 + 8√2 = λ₁(f(A+B))`). -/
theorem f_fourth_pos_separates_km9_from_weak_maj :
    let f : ℝ → ℝ := fun x => x ^ 3 - 10 * x + (1 / 100 : ℝ) * x ^ 4
    let r := Real.sqrt 2
    let tr_fH := 2 * fEven f 0 r
    let tr_Rf := 2 * ((1 / 2 : ℝ) * fEven f 0 2 + (1 / 2 : ℝ) * fEven f 0 0)
    let lam1_fH := fEven f 0 r + |fOdd f 0 r|
    let lam1_Rf :=
      ((1 / 2 : ℝ) * fEven f 0 2 + (1 / 2 : ℝ) * fEven f 0 0) +
        Real.sqrt ((1 / 2 : ℝ) * (fOdd f 0 2) ^ 2 + (1 / 2 : ℝ) * (fOdd f 0 0) ^ 2)
    tr_fH = 2 / 25 ∧ tr_Rf = 4 / 25 ∧ tr_fH < tr_Rf ∧
      lam1_fH = 1 / 25 + 8 * Real.sqrt 2 ∧ lam1_Rf = 2 / 25 + 6 * Real.sqrt 2 ∧
      lam1_Rf < lam1_fH := by
  intro f r tr_fH tr_Rf lam1_fH lam1_Rf
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hfe_r : fEven f 0 r = 1 / 25 := by
    simp only [fEven, f, r, zero_add, zero_sub]
    have h4 : Real.sqrt 2 ^ 4 = 4 := by
      calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hs2]; norm_num
    have hneg4 : (-Real.sqrt 2) ^ 4 = 4 := by rw [Even.neg_pow ⟨2, rfl⟩, h4]
    have hneg3 : (-Real.sqrt 2) ^ 3 = -(Real.sqrt 2 ^ 3) := by ring
    rw [h4, hneg4, hneg3]; ring
  have hfo_r : fOdd f 0 r = -8 * Real.sqrt 2 := by
    simp only [fOdd, f, r, zero_add, zero_sub]
    have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hs2]
    have hneg3 : (-Real.sqrt 2) ^ 3 = -(Real.sqrt 2 ^ 3) := by ring
    have hneg4 : (-Real.sqrt 2) ^ 4 = Real.sqrt 2 ^ 4 := Even.neg_pow ⟨2, rfl⟩ _
    rw [hneg3, hneg4, h3]; ring
  have hfe_2 : fEven f 0 2 = 4 / 25 := by simp [fEven, f]; norm_num
  have hfe_0 : fEven f 0 0 = 0 := by simp [fEven, f]
  have hfo_2 : fOdd f 0 2 = -12 := by simp [fOdd, f]; norm_num
  have hfo_0 : fOdd f 0 0 = 0 := by simp [fOdd, f]
  have hsqrt72 : Real.sqrt ((1 / 2 : ℝ) * (-12) ^ 2 + (1 / 2 : ℝ) * 0 ^ 2) = 6 * Real.sqrt 2 := by
    have h72 : (1 / 2 : ℝ) * (-12) ^ 2 + (1 / 2 : ℝ) * 0 ^ 2 = 6 ^ 2 * 2 := by norm_num
    rw [h72, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have habs : |-8 * Real.sqrt 2| = 8 * Real.sqrt 2 := by
    rw [abs_of_neg (by linarith)]; ring
  have hlam_fH : lam1_fH = 1 / 25 + 8 * Real.sqrt 2 := by
    show fEven f 0 r + |fOdd f 0 r| = _
    rw [hfe_r, hfo_r, habs]
  have hlam_Rf : lam1_Rf = 2 / 25 + 6 * Real.sqrt 2 := by
    show ((1 / 2 : ℝ) * fEven f 0 2 + (1 / 2 : ℝ) * fEven f 0 0) +
      Real.sqrt ((1 / 2 : ℝ) * (fOdd f 0 2) ^ 2 + (1 / 2 : ℝ) * (fOdd f 0 0) ^ 2) = _
    rw [hfe_2, hfe_0, hfo_2, hfo_0, hsqrt72]; ring
  have hgt : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by show 2 * fEven f 0 r = _; rw [hfe_r]; ring,
    by show 2 * ((1 / 2 : ℝ) * fEven f 0 2 + (1 / 2 : ℝ) * fEven f 0 0) = _; rw [hfe_2, hfe_0]; ring,
    ?_, hlam_fH, hlam_Rf, ?_⟩
  · show 2 * fEven f 0 r < 2 * ((1 / 2 : ℝ) * fEven f 0 2 + (1 / 2 : ℝ) * fEven f 0 0)
    rw [hfe_r, hfe_2, hfe_0]; norm_num
  · rw [hlam_fH, hlam_Rf]; linarith

end QubitOperatorLiftAndZhangConj55

/-! ## Part 4: Theorem 4 — Exact Rational `3×3` SPD Refutation of Zhang Prop. 5.1 & Thm. 5.3 -/

section ZhangProp51Refutation

/-- Symmetric binomial power operator `R_k(A, B) = (1/2) ∑_{p=0}^k C(k, p) (Aᵖ B^{k-p} + B^{k-p} Aᵖ)`. -/
def symmBinomialOp {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℚ) (k : ℕ) : Matrix m m ℚ :=
  (1 / 2 : ℚ) • ∑ p ∈ Finset.range (k + 1),
    (Nat.choose k p : ℚ) • (A ^ p * B ^ (k - p) + B ^ (k - p) * A ^ p)

private lemma symmBinomialOp_five {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℚ) :
    let A2 := A * A; let A3 := A2 * A; let A4 := A3 * A; let A5 := A4 * A
    let B2 := B * B; let B3 := B2 * B; let B4 := B3 * B; let B5 := B4 * B
    symmBinomialOp A B 5 =
      (1 / 2 : ℚ) • ((B5 + B5) + (5 : ℚ) • (A * B4 + B4 * A) + (10 : ℚ) • (A2 * B3 + B3 * A2)
        + (10 : ℚ) • (A3 * B2 + B2 * A3) + (5 : ℚ) • (A4 * B + B * A4) + (A5 + A5)) := by
  intro A2 A3 A4 A5 B2 B3 B4 B5
  have hp2 : ∀ M : Matrix m m ℚ, M ^ 2 = M * M := fun M => by simp [pow_succ]
  have hp3 : ∀ M : Matrix m m ℚ, M ^ 3 = M * M * M := fun M => by simp [pow_succ]
  have hp4 : ∀ M : Matrix m m ℚ, M ^ 4 = M * M * M * M := fun M => by simp [pow_succ]
  have hp5 : ∀ M : Matrix m m ℚ, M ^ 5 = M * M * M * M * M := fun M => by simp [pow_succ]
  simp only [symmBinomialOp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [hp2, hp3, hp4, hp5, pow_zero, pow_one, one_mul, mul_one, A2, A3, A4, A5, B2, B3, B4, B5]
  norm_num [Nat.choose]

private lemma symmBinomialOp_six {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℚ) :
    let A2 := A * A; let A3 := A2 * A; let A4 := A3 * A; let A5 := A4 * A; let A6 := A5 * A
    let B2 := B * B; let B3 := B2 * B; let B4 := B3 * B; let B5 := B4 * B; let B6 := B5 * B
    symmBinomialOp A B 6 =
      (1 / 2 : ℚ) • ((B6 + B6) + (6 : ℚ) • (A * B5 + B5 * A) + (15 : ℚ) • (A2 * B4 + B4 * A2)
        + (20 : ℚ) • (A3 * B3 + B3 * A3) + (15 : ℚ) • (A4 * B2 + B2 * A4)
        + (6 : ℚ) • (A5 * B + B * A5) + (A6 + A6)) := by
  intro A2 A3 A4 A5 A6 B2 B3 B4 B5 B6
  have hp2 : ∀ M : Matrix m m ℚ, M ^ 2 = M * M := fun M => by simp [pow_succ]
  have hp3 : ∀ M : Matrix m m ℚ, M ^ 3 = M * M * M := fun M => by simp [pow_succ]
  have hp4 : ∀ M : Matrix m m ℚ, M ^ 4 = M * M * M * M := fun M => by simp [pow_succ]
  have hp5 : ∀ M : Matrix m m ℚ, M ^ 5 = M * M * M * M * M := fun M => by simp [pow_succ]
  have hp6 : ∀ M : Matrix m m ℚ, M ^ 6 = M * M * M * M * M * M := fun M => by simp [pow_succ]
  simp only [symmBinomialOp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [hp2, hp3, hp4, hp5, hp6, pow_zero, pow_one, one_mul, mul_one,
    A2, A3, A4, A5, A6, B2, B3, B4, B5, B6]
  norm_num [Nat.choose]

/-- **Exact Degenerate-Top Mechanism Killing Zhang Proposition 5.1 & Theorem 5.3 for `k = 5, 6`.**
For any tridiagonal symmetric `3×3` matrix `A` and `B = H - A` with `H = diag(h₁, h₁, h₃)`:
`(R₅ - H⁵)_{0,0} = -6 a² b² (h₁ - h₃)` and `(R₆ - H⁶)_{0,0} = -2 a² b² (h₁ - h₃)(13 h₁ + 5 h₃)`,
strictly negative for all `a, b ≠ 0`, `h₁ > h₃` (and `13 h₁ + 5 h₃ > 0`, e.g. `h₁ > h₃ ≥ 0`, for `D₆`),
independent of diagonal entries `a₁₁, a₂₂, a₃₃`. -/
theorem tridiagonal_degenerate_top_d5_d6 (h1 h3 a11 a22 a33 a b : ℚ) :
    let H : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![h1, h1, h3]
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![a11, a, 0; a, a22, b; 0, b, a33]
    let B : Matrix (Fin 3) (Fin 3) ℚ := H - A
    (symmBinomialOp A B 5 - H ^ 5) 0 0 = -6 * a ^ 2 * b ^ 2 * (h1 - h3) ∧
      (symmBinomialOp A B 6 - H ^ 6) 0 0 = -2 * a ^ 2 * b ^ 2 * (h1 - h3) * (13 * h1 + 5 * h3) := by
  intro H A B
  have hH5 : (H ^ 5) 0 0 = h1 ^ 5 := by
    dsimp only [H]; rw [Matrix.diagonal_pow]; simp
  have hH6 : (H ^ 6) 0 0 = h1 ^ 6 := by
    dsimp only [H]; rw [Matrix.diagonal_pow]; simp
  have hB : B = !![h1 - a11, -a, 0; -a, h1 - a22, -b; 0, -b, h3 - a33] := by
    dsimp only [B, H, A]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  refine ⟨?_, ?_⟩
  · rw [Matrix.sub_apply, hH5, symmBinomialOp_five, hB]
    dsimp only [A]
    simp
    ring
  · rw [Matrix.sub_apply, hH6, symmBinomialOp_six, hB]
    dsimp only [A]
    simp
    ring

/-- **Theorem 4 (Exact Rational `3×3` Strictly SPD Simple-Spectrum Refutation of Zhang Prop. 5.1 & Thm. 5.3).**
For `A = [[3,1,0],[1,3,1],[0,1,1]]` and `B = [[3,-1,0],[-1,149/50,-1],[0,-1,1]]`:
1. Both `A` and `B` are strictly positive definite (`∀ x ≠ 0, xᵀ A x > 0` and `xᵀ B x > 0`).
2. `H = A + B = diag(6, 299/50, 2)` has strictly positive simple spectrum `6 > 299/50 > 2 > 0`,
   so `E_{k,1} = e₀ e₀ᵀ` is the unique top spectral projection of `H^k` for every `k ≥ 1`.
3. `Tr(E_{5,1}(R₅ - H⁵)) = -145562/15625 < 0` and `Tr(E_{6,1}(R₆ - H⁶)) = -649928561/1250000 < 0`. -/
theorem zhang_prop51_3x3_spd_refutation_k5_k6 :
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![3, 1, 0; 1, 3, 1; 0, 1, 1]
    let B : Matrix (Fin 3) (Fin 3) ℚ := !![3, -1, 0; -1, 149 / 50, -1; 0, -1, 1]
    let H : Matrix (Fin 3) (Fin 3) ℚ := A + B
    (∀ x : Fin 3 → ℚ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) ∧
      (∀ x : Fin 3 → ℚ, x ≠ 0 → 0 < x ⬝ᵥ (B *ᵥ x)) ∧
      H = Matrix.diagonal ![6, 299 / 50, 2] ∧
      (symmBinomialOp A B 5 - H ^ 5) 0 0 = -145562 / 15625 ∧
      (symmBinomialOp A B 6 - H ^ 6) 0 0 = -649928561 / 1250000 := by
  intro A B H
  have hA_pd : ∀ x : Fin 3 → ℚ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x) := by
    intro x hx
    have hqf : x ⬝ᵥ (A *ᵥ x) =
        3 * (x 0 + x 1 / 3) ^ 2 + (8 / 3 : ℚ) * (x 1 + 3 * x 2 / 8) ^ 2 + (5 / 8 : ℚ) * x 2 ^ 2 := by
      simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
    rw [hqf]
    by_contra hle
    push Not at hle
    have h0 : x 0 + x 1 / 3 = 0 := by nlinarith [sq_nonneg (x 0 + x 1 / 3), sq_nonneg (x 1 + 3 * x 2 / 8), sq_nonneg (x 2)]
    have h1 : x 1 + 3 * x 2 / 8 = 0 := by nlinarith [sq_nonneg (x 0 + x 1 / 3), sq_nonneg (x 1 + 3 * x 2 / 8), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0 + x 1 / 3), sq_nonneg (x 1 + 3 * x 2 / 8), sq_nonneg (x 2)]
    apply hx; ext i
    match i with
    | 0 => simp only [Pi.zero_apply]; linarith
    | 1 => simp only [Pi.zero_apply]; linarith
    | 2 => simp only [Pi.zero_apply]; linarith
  have hB_pd : ∀ x : Fin 3 → ℚ, x ≠ 0 → 0 < x ⬝ᵥ (B *ᵥ x) := by
    intro x hx
    have hqf : x ⬝ᵥ (B *ᵥ x) =
        3 * (x 0 - x 1 / 3) ^ 2 + (397 / 150 : ℚ) * (x 1 - 150 * x 2 / 397) ^ 2 +
          (247 / 397 : ℚ) * x 2 ^ 2 := by
      simp [B, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
    rw [hqf]
    by_contra hle
    push Not at hle
    have h0 : x 0 - x 1 / 3 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1 / 3), sq_nonneg (x 1 - 150 * x 2 / 397), sq_nonneg (x 2)]
    have h1 : x 1 - 150 * x 2 / 397 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1 / 3), sq_nonneg (x 1 - 150 * x 2 / 397), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1 / 3), sq_nonneg (x 1 - 150 * x 2 / 397), sq_nonneg (x 2)]
    apply hx; ext i
    match i with
    | 0 => simp only [Pi.zero_apply]; linarith
    | 1 => simp only [Pi.zero_apply]; linarith
    | 2 => simp only [Pi.zero_apply]; linarith
  have hH : H = Matrix.diagonal ![6, 299 / 50, 2] := by
    dsimp only [H, A, B]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> norm_num
  have hH5 : (H ^ 5) 0 0 = 6 ^ 5 := by rw [hH, Matrix.diagonal_pow]; simp
  have hH6 : (H ^ 6) 0 0 = 6 ^ 6 := by rw [hH, Matrix.diagonal_pow]; simp
  have hd5 : (symmBinomialOp A B 5 - H ^ 5) 0 0 = -145562 / 15625 := by
    rw [Matrix.sub_apply, hH5, symmBinomialOp_five]
    dsimp only [A, B]
    simp
    norm_num
  have hd6 : (symmBinomialOp A B 6 - H ^ 6) 0 0 = -649928561 / 1250000 := by
    rw [Matrix.sub_apply, hH6, symmBinomialOp_six]
    dsimp only [A, B]
    simp
    norm_num
  exact ⟨hA_pd, hB_pd, hH, hd5, hd6⟩

end ZhangProp51Refutation

/-! ## Part 5: Concrete Non-Vacuity `example` Witnesses -/

/-- Witness 1: Theorem 1 sharpness (`S = I₂, T = E₁₂`) achieves `2 + 0 = 2`. -/
example :
    let R : Matrix (Fin 2) (Fin 2) ℂ := 1
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let S := R * R
    let W := R * T * R
    let P := Wᴴ * W
    let Q := W * Wᴴ
    frobSq (P - Q) + frobSq (S * S - P - Q) = ((S * S * S * S).trace).re := by
  have h := contraction_parallelogram_sharp_witness
  dsimp only at h ⊢
  linarith [h.1, h.2.1, h.2.2]

/-- Witness 2: Theorem 2 integer PSD triple violates naive `1.0` trinomial (`488 < 512`)
while satisfying the sharp `8/9` lower bound (`488 ≥ (8/9) * 512`). -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 1]
    let C : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; -1, 3]
    (8 / 9 : ℝ) * (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re ≤
        trinomialQuarticSum A B C ∧
      trinomialQuarticSum A B C <
        (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re := by
  have h := integer_psd_trinomial_violation
  dsimp only at h ⊢
  rcases h with ⟨_, _, _, h512, h488⟩
  rw [h512, h488]
  constructor <;> norm_num

/-- Witness 3: Theorem 3 odd `k = 5` strict trace failure at `c = -1, α = β = 1, p = q = 1/2`. -/
example :
    let f := fun x : ℝ => x ^ (2 * 2 + 1)
    let r := Real.sqrt ((1 / 2 : ℝ) * (1 + 1) ^ 2 + (1 / 2 : ℝ) * (1 - 1) ^ 2)
    (1 / 2 : ℝ) * fEven f (-1) (1 + 1) + (1 / 2 : ℝ) * fEven f (-1) (1 - 1) < fEven f (-1) r :=
  zhang_conj55_d2_odd_neg_trace_strict_fail (le_refl 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Witness 4: Theorem 4 `3×3` SPD refutation gives strictly negative `E_{5,1}` and `E_{6,1}` gaps. -/
example :
    let A : Matrix (Fin 3) (Fin 3) ℚ := !![3, 1, 0; 1, 3, 1; 0, 1, 1]
    let B : Matrix (Fin 3) (Fin 3) ℚ := !![3, -1, 0; -1, 149 / 50, -1; 0, -1, 1]
    let H : Matrix (Fin 3) (Fin 3) ℚ := A + B
    (symmBinomialOp A B 5 - H ^ 5) 0 0 < 0 ∧ (symmBinomialOp A B 6 - H ^ 6) 0 0 < 0 := by
  have h := zhang_prop51_3x3_spd_refutation_k5_k6
  dsimp only at h ⊢
  rcases h with ⟨_, _, _, h5, h6⟩
  rw [h5, h6]
  constructor <;> norm_num

end MatrixInequalities
