import Solution

/-!
# Headline Five-Minute Referee Showcase (`Headline.lean`)

Five self-contained headline corollaries stated **directly in raw Mathlib primitives**
(`Matrix.PosSemidef`, `Matrix.IsHermitian`, `Matrix.PosDef`, `Matrix.trace`, `Real.sqrt`,
`IsHermitian.eigenvalues₀`) with zero custom wrapper definitions in the theorem statements,
so any external auditor can verify the paper's flagship theorems in five minutes without
even opening `Defs.lean`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace MatrixInequalities.Headline

/-- **Headline Theorem 1 (Sharp Noncommutative Matrix Trinomial `8/9` Bound):**
For every `n` and every triple of complex PSD matrices `A, B, C : Matrix n n ℂ`,
`(8/9) Re tr((A + B + C)⁴) ≤ ∑_{a+b+c=4} C(4; a, b, c) Re tr(A^a B^b C^c)`. -/
theorem elementary_trinomial_eight_ninths {n : Type*} [Fintype n] [DecidableEq n]
    {A B C : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    (8 / 9 : ℝ) * (((A + B + C) * (A + B + C) * (A + B + C) * (A + B + C)).trace).re ≤
      ((A * A * A * A).trace).re + ((B * B * B * B).trace).re + ((C * C * C * C).trace).re
      + 4 * ((A * A * A * B).trace).re + 4 * ((A * B * B * B).trace).re
      + 4 * ((A * A * A * C).trace).re + 4 * ((A * C * C * C).trace).re
      + 4 * ((B * B * B * C).trace).re + 4 * ((B * C * C * C).trace).re
      + 6 * ((A * A * B * B).trace).re + 6 * ((A * A * C * C).trace).re + 6 * ((B * B * C * C).trace).re
      + 12 * ((A * A * B * C).trace).re + 12 * ((A * B * B * C).trace).re + 12 * ((A * B * C * C).trace).re :=
  MatrixInequalities.noncommutative_trinomial_eight_ninths_psd hA hB hC

/-- **Headline Theorem 2 (Exact Sharp Sextic Jordan-Split NC-SOS Constant `c₃* = (73 - 13√13)/54`):**
For every `n`, every PSD matrix `A : Matrix n n ℂ`, and every Hermitian matrix `B : Matrix n n ℂ`,
`((73 - 13√13)/54) Re tr(A⁶) ≤ Re tr(((A + iB)³)ᴴ (A + iB)³)`, with exact attainment on `2 × 2`. -/
theorem elementary_sextic_jordan_exact_c3star :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ},
      A.PosSemidef → B.IsHermitian →
      let A3 := A * A * A
      let V := A + Complex.I • B
      ((73 - 13 * Real.sqrt 13) / 54 : ℝ) * ((A3 * A3).trace).re ≤
        (((V * V * V)ᴴ * (V * V * V)).trace).re) ∧
    (∃ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      A.PosSemidef ∧ B.IsHermitian ∧ A ≠ 0 ∧
      let A3 := A * A * A
      let V := A + Complex.I • B
      (((V * V * V)ᴴ * (V * V * V)).trace).re =
        ((73 - 13 * Real.sqrt 13) / 54 : ℝ) * ((A3 * A3).trace).re) := by
  refine ⟨fun hA hB => MatrixInequalities.sextic_jordan_exact_c3star_inequality hA hB, ?_⟩
  have hw := MatrixInequalities.sextic_c3star_2x2_sharpness_witness
  dsimp only at hw
  refine ⟨!![1, 0; 0, 0],
    !![0, (Real.sqrt ((Real.sqrt 13 - 1) / 6) : ℂ); (Real.sqrt ((Real.sqrt 13 - 1) / 6) : ℂ), 0],
    hw.1, hw.2.1, ?_, hw.2.2⟩
  intro h0
  have h00 := congrFun (congrFun h0 0) 0
  simp at h00

/-- **Headline Theorem 3 (All-Dimension Octic `831/10000` & Decic `69/10000` NC-SOS Bounds + Unconstrained `n = 3 < 2` Separation):**
(i) For every `n`, every PSD `A : Matrix n n ℂ`, and every Hermitian `B : Matrix n n ℂ`:
`(831/10000) Re tr(A⁸) ≤ ‖(A + iB)⁴‖_F²` and `(69/10000) Re tr(A¹⁰) ≤ ‖(A + iB)⁵‖_F²`.
(ii) Unconstrained dimension drop at `r = 4`: every nonzero `2 × 2` PSD `A` and arbitrary `2 × 2`
Hermitian `B` satisfy `(877/10000) Re tr(A⁸) < ‖(A + iB)⁴‖_F²`, whereas an explicit `3 × 3`
PSD/Hermitian pair achieves `‖(A + iB)⁴‖_F² < (832/10000) Re tr(A⁸)`. -/
theorem elementary_octic_jordan_and_decic_unsplit :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ},
      A.PosSemidef → B.IsHermitian →
      let V := A + Complex.I • B
      let A2 := A * A
      let A4 := A2 * A2
      let A5 := A4 * A
      (831 / 10000 : ℝ) * ((A4 * A4).trace).re ≤
        ((((V * V) * (V * V))ᴴ * ((V * V) * (V * V))).trace).re ∧
      (69 / 10000 : ℝ) * ((A5 * A5).trace).re ≤
        ((((V * V) * (V * V) * V)ᴴ * ((V * V) * (V * V) * V)).trace).re) ∧
    (∀ {A B : Matrix (Fin 2) (Fin 2) ℂ},
      A.PosSemidef → A ≠ 0 → B.IsHermitian →
      let V := A + Complex.I • B
      let A4 := (A * A) * (A * A)
      (877 / 10000 : ℝ) * ((A4 * A4).trace).re <
        ((((V * V) * (V * V))ᴴ * ((V * V) * (V * V))).trace).re) ∧
    (∃ (A B : Matrix (Fin 3) (Fin 3) ℂ),
      A.PosSemidef ∧ B.IsHermitian ∧
      let V := A + Complex.I • B
      let A4 := (A * A) * (A * A)
      ((((V * V) * (V * V))ᴴ * ((V * V) * (V * V))).trace).re <
        (832 / 10000 : ℝ) * ((A4 * A4).trace).re) := by
  refine ⟨fun hA hB => ⟨MatrixInequalities.octic_jordan_831_10000_inequality hA hB,
      MatrixInequalities.decic_unsplit_69_10000_inequality hA hB⟩,
    fun hA hAne hB => MatrixInequalities.octic_2x2_lower_bound hA hAne hB, ?_⟩
  have hw := MatrixInequalities.octic_3x3_matrix_upper_witness
  dsimp only at hw
  exact ⟨_, _, hw.1, hw.2.1, hw.2.2.2.2⟩

/-- **Supporting Lemma Showcase (All-Order Nilpotent Real-Part Barrier & Sharpness — Lemma 10):**
For every `r ≥ 1` and every `n × n` nilpotent matrix `U^r = 0` with `1 + U + Uᴴ ≥ 0`,
we have `1 + U + Uᴴ ≤ r · I`, and the constant `r` is attained for every `r ≥ 1`. -/
theorem elementary_nilpotent_barrier_all_r :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} {U : Matrix n n ℂ},
      U ^ r = 0 → (1 + U + Uᴴ).PosSemidef →
      ((r : ℂ) • (1 : Matrix n n ℂ) - (1 + U + Uᴴ)).PosSemidef) ∧
    (∀ (r : ℕ), 1 ≤ r →
      ∃ U : Matrix (Fin r) (Fin r) ℂ,
        U ^ r = 0 ∧ (1 + U + Uᴴ).PosSemidef ∧
        (1 + U + Uᴴ) *ᵥ (fun _ : Fin r => (1 : ℂ)) = (r : ℂ) • (fun _ : Fin r => (1 : ℂ))) :=
  ⟨fun hU hH => MatrixInequalities.nilpotent_real_part_barrier hU hH,
   fun r hr => ⟨MatrixInequalities.upperOnesMatrix r,
     MatrixInequalities.nilpotent_upper_ones_sharp_all_r hr⟩⟩

/-- **Headline Theorem 5 (Full `d = 2` Resolution of Zhang Conj. 5.5 & `3 × 3` SPD Higher-Degree Obstruction to Zhang Eq. (5.1)):**
(i) On `2 × 2` Hermitian matrices, `(A + B)^{2n} ≺_w R_{2n}(A, B)` unconditionally for all `n`,
and for noncommuting `A, B` (`A * B ≠ B * A`) and all odd `2n + 1 ≥ 5`, `(A + B)^{2n+1} ≺_w R_{2n+1}(A, B) ↔ Re tr(A + B) ≥ 0`
(commuting pairs give equality at every degree).
(ii) On `3 × 3` strictly positive definite matrices, there exist explicit `A, B > 0` with simple-spectrum
`A + B = diag(6, 299/50, 2)` for which `R_k(A, B) - (A + B)^k` (`k = 5, 6`) admits NO double-commutator-plus-SOS
decomposition of the higher-degree Zhang eq. (5.1) template (Prop. 5.1 / Thm. 5.3), without contradicting the `k = 3, 4` results. -/
theorem elementary_zhang_conj55_d2_and_refutation :
    (∀ {A B : Matrix (Fin 2) (Fin 2) ℂ}, A.IsHermitian → B.IsHermitian → ∀ (n : ℕ),
      let R2n : Matrix (Fin 2) (Fin 2) ℂ :=
        (1 / 2 : ℂ) • ∑ p ∈ Finset.range (2 * n + 1),
          ((Nat.choose (2 * n) p : ℕ) : ℂ) • (A ^ p * B ^ (2 * n - p) + B ^ (2 * n - p) * A ^ p)
      ∃ (hH : ((A + B) ^ (2 * n)).IsHermitian) (hR : R2n.IsHermitian),
      hH.eigenvalues₀ 0 ≤ hR.eigenvalues₀ 0 ∧
        hH.eigenvalues₀ 0 + hH.eigenvalues₀ 1 ≤ hR.eigenvalues₀ 0 + hR.eigenvalues₀ 1) ∧
    (∀ {A B : Matrix (Fin 2) (Fin 2) ℂ}, A.IsHermitian → B.IsHermitian →
      A * B ≠ B * A → ∀ (n : ℕ), 2 ≤ n →
      let R2n1 : Matrix (Fin 2) (Fin 2) ℂ :=
        (1 / 2 : ℂ) • ∑ p ∈ Finset.range (2 * n + 1 + 1),
          ((Nat.choose (2 * n + 1) p : ℕ) : ℂ) •
            (A ^ p * B ^ (2 * n + 1 - p) + B ^ (2 * n + 1 - p) * A ^ p)
      ∃ (hH : ((A + B) ^ (2 * n + 1)).IsHermitian) (hR : R2n1.IsHermitian),
      (hH.eigenvalues₀ 0 ≤ hR.eigenvalues₀ 0 ∧
        hH.eigenvalues₀ 0 + hH.eigenvalues₀ 1 ≤ hR.eigenvalues₀ 0 + hR.eigenvalues₀ 1) ↔
        0 ≤ ((A + B).trace).re) ∧
    (∃ (A B : Matrix (Fin 3) (Fin 3) ℂ),
      A.PosDef ∧ B.PosDef ∧
      A + B = Matrix.diagonal ![(6 : ℂ), (299 / 50 : ℂ), 2] ∧
      ∀ (m l : ℕ) (c : Fin m → ℝ) (_hc : ∀ j, 0 ≤ c j)
        (f : Fin m → ℝ → ℝ) (_hf : ∀ j, Monotone (f j))
        (W : Fin l → Matrix (Fin 3) (Fin 3) ℂ),
        let X : Matrix (Fin 3) (Fin 3) ℂ := A - B
        let R5 : Matrix (Fin 3) (Fin 3) ℂ :=
          (1 / 2 : ℂ) • ∑ p ∈ Finset.range (5 + 1),
            ((Nat.choose 5 p : ℕ) : ℂ) • (A ^ p * B ^ (5 - p) + B ^ (5 - p) * A ^ p)
        let R6 : Matrix (Fin 3) (Fin 3) ℂ :=
          (1 / 2 : ℂ) • ∑ p ∈ Finset.range (6 + 1),
            ((Nat.choose 6 p : ℕ) : ℂ) • (A ^ p * B ^ (6 - p) + B ^ (6 - p) * A ^ p)
        let decomp : Matrix (Fin 3) (Fin 3) ℂ :=
          (∑ j : Fin m, (c j : ℂ) •
            let Fj : Matrix (Fin 3) (Fin 3) ℂ :=
              Matrix.diagonal ![(f j 6 : ℂ), (f j (299 / 50) : ℂ), (f j 2 : ℂ)]
            (X * (X * Fj - Fj * X) - (X * Fj - Fj * X) * X))
          + ∑ q : Fin l, (W q)ᴴ * W q
        decomp ≠ R5 - (A + B) ^ 5 ∧
        decomp ≠ R6 - (A + B) ^ 6) := by
  refine ⟨fun hA hB n => MatrixInequalities.zhang_conj55_d2_even_matrix hA hB n,
    fun hA hB hnc _n hn =>
      MatrixInequalities.zhang_conj55_d2_odd_iff_matrix hA hB hnc hn, ?_⟩
  have h := MatrixInequalities.zhang_thm53_commutator_sos_nonexistence_k5_k6
  dsimp only at h
  exact ⟨!![3, 1, 0; 1, 3, 1; 0, 1, 1], !![3, -1, 0; -1, (149 / 50 : ℂ), -1; 0, -1, 1],
    h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩

end MatrixInequalities.Headline
