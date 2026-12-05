import Mathlib.Tactic
import MatrixInequalities.Defs
import MatrixInequalities.LibF.MatrixExpLieTrotter

/-!
# Proof-Free Theorem Specification — Pillar 3: Exponential & Zhang Majorization
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder
open MatrixInequalities.LibF

universe u

namespace MatrixInequalities

section DyadicSandwichStatements

theorem opNorm_psd_sandwich_pow_two_pow_le {m : Type u} [Fintype m] [DecidableEq m] (r : ℕ) :
    ∀ {U V : Matrix m m ℂ}, U.IsHermitian → V.PosSemidef →
      ‖matToCLM (U * V * U)‖ ^ (2 ^ r) ≤
        ‖matToCLM (U ^ (2 ^ r) * V ^ (2 ^ r) * U ^ (2 ^ r))‖ := by
  sorry

end DyadicSandwichStatements

theorem thompson_exp_log_majorization {d k : ℕ} (hkd : k ≤ d)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (hAB : (matrixExp (A + B)).IsHermitian)
      (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian),
      ∏ j : Fin k, hAB.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ≤
        ∏ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) := by
  sorry

theorem thompson_exp_det_eq {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (hAB : (matrixExp (A + B)).IsHermitian)
      (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian),
      ∏ j : Fin d, hAB.eigenvalues₀ (j.cast (Fintype.card_fin d).symm) =
        ∏ j : Fin d, hMid.eigenvalues₀ (j.cast (Fintype.card_fin d).symm) := by
  sorry

theorem thompson_exp_rpow_weak_majorization {d k : ℕ} (hkd : k ≤ d) {p : ℝ} (hp : 0 < p)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (hAB : (matrixExp (A + B)).IsHermitian)
      (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian),
      ∑ j : Fin k, hAB.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ^ p ≤
        ∑ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ^ p := by
  sorry

theorem thompson_exp_weak_majorization {d k : ℕ} (hkd : k ≤ d)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (hAB : (matrixExp (A + B)).IsHermitian)
      (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian),
      ∑ j : Fin k, hAB.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ≤
        ∑ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) := by
  sorry

theorem exp_product_real_part_majorization {d k : ℕ} (hkd : k ≤ d)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian)
      (hRe : ((2 : ℂ)⁻¹ • (matrixExp A * matrixExp B + matrixExp B * matrixExp A)).IsHermitian),
      ∑ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ≤
        ∑ j : Fin k, hRe.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) := by
  sorry

theorem all_dim_exp_majorization_chain {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (hAB : (matrixExp (A + B)).IsHermitian)
      (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian)
      (hRe : ((2 : ℂ)⁻¹ • (matrixExp A * matrixExp B + matrixExp B * matrixExp A)).IsHermitian),
      (∀ (k : ℕ) (hkd : k ≤ d),
        ∏ j : Fin k, hAB.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ≤
          ∏ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm)) ∧
      (∏ j : Fin d, hAB.eigenvalues₀ (j.cast (Fintype.card_fin d).symm) =
        ∏ j : Fin d, hMid.eigenvalues₀ (j.cast (Fintype.card_fin d).symm)) ∧
      (∀ (k : ℕ) (hkd : k ≤ d),
        ∑ j : Fin k, hAB.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ≤
          ∑ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ∧
        ∑ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ≤
          ∑ j : Fin k, hRe.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm)) ∧
      ((matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).trace).re =
        (((2 : ℂ)⁻¹ • (matrixExp A * matrixExp B + matrixExp B * matrixExp A)).trace).re := by
  sorry

theorem zhang_conj55_d2_even_matrix {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (n : ℕ) :
    ∃ (hH : ((A + B) ^ (2 * n)).IsHermitian)
      (hR : (symmBinomialOpC A B (2 * n)).IsHermitian),
      weakMaj2 hH hR := by
  sorry

theorem zhang_conj55_d2_odd_iff_matrix {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hnc : A * B ≠ B * A)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ (hH : ((A + B) ^ (2 * n + 1)).IsHermitian)
      (hR : (symmBinomialOpC A B (2 * n + 1)).IsHermitian),
      weakMaj2 hH hR ↔ 0 ≤ ((A + B).trace).re := by
  sorry

theorem f_fourth_pos_separates_km9_from_weak_maj_matrix :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let fH : Matrix (Fin 2) (Fin 2) ℂ := (A + B) ^ 3 - (10 : ℂ) • (A + B) + ((1 / 100 : ℝ) : ℂ) • (A + B) ^ 4
    let Rf : Matrix (Fin 2) (Fin 2) ℂ :=
      symmBinomialOpC A B 3 - (10 : ℂ) • symmBinomialOpC A B 1 + ((1 / 100 : ℝ) : ℂ) • symmBinomialOpC A B 4
    ∃ (hfH : fH.IsHermitian) (hRf : Rf.IsHermitian),
      (fH.trace).re < (Rf.trace).re ∧ hRf.eigenvalues₀ 0 < hfH.eigenvalues₀ 0 := by
  sorry

theorem zhang_lemma23_top_proj_nonneg {n : Type u} [Fintype n] [DecidableEq n]
    {F X E : Matrix n n ℂ} (hF : F.IsHermitian) (hX : X.IsHermitian)
    (hE : E.IsHermitian) (hE2 : E * E = E) {lam : ℝ}
    (hFE : F * E = (lam : ℂ) • E) (hle : ((lam : ℂ) • 1 - F).PosSemidef) :
    0 ≤ ((E * (X * (X * F - F * X) - (X * F - F * X) * X)).trace).re := by
  sorry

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
  sorry

end MatrixInequalities
