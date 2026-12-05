import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic
import MatrixInequalities.Defs

/-!
# All-Order Nilpotent Real-Part Barrier 

Certifies the all-order nilpotent real-part barrier:

- `nilpotent_real_part_barrier`: For every finite index type `n`, every `r : ℕ`, and every
  `U : Matrix n n ℂ` with `U ^ r = 0` and `H := 1 + U + Uᴴ ≥ 0`, we have `H ≤ r • 1` in the
  Loewner order (`((r : ℂ) • 1 - H).PosSemidef`), proving exact `m = 2` blindness of `r ≥ 2`.
- `nilpotent_upper_ones_sharp_r2_r3`: Exact sharpness on the `2 × 2` and `3 × 3` strictly
  upper-ones nilpotent blocks (`U_r ^ r = 0` and `H_r *ᵥ 1 = r • 1`).
-/

open scoped Matrix BigOperators ComplexOrder

universe u

namespace MatrixInequalities

/-! ## Part 1: Theorem 1 — All-Order Nilpotent Real-Part Barrier (`U^r = 0 ⇒ H ≤ r I`) -/

section NilpotentBarrier

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma sum_dotProduct_fin {ι : Type*} (s : Finset ι) (f : ι → n → ℂ) (v : n → ℂ) :
    (∑ k ∈ s, f k) ⬝ᵥ v = ∑ k ∈ s, (f k ⬝ᵥ v) := by
  simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

omit [DecidableEq n] in
private lemma dotProduct_sum_fin {ι : Type*} (s : Finset ι) (v : n → ℂ) (f : ι → n → ℂ) :
    v ⬝ᵥ (∑ k ∈ s, f k) = ∑ k ∈ s, (v ⬝ᵥ f k) := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq n] in
private lemma star_dotProduct_eq (u v : n → ℂ) :
    star (u ⬝ᵥ v) = star v ⬝ᵥ star u := by
  simp only [dotProduct, star_sum, star_mul, mul_comm, Pi.star_apply]

omit [DecidableEq n] in
/-- Convexity / Cauchy–Schwarz inequality for the quadratic form of any PSD matrix:
`Re ⟨∑_k x_k, H (∑_k x_k)⟩ ≤ r * ∑_k Re ⟨x_k, H x_k⟩`. -/
lemma posSemidef_quad_sum_le {H : Matrix n n ℂ} (hH : H.PosSemidef) {r : ℕ}
    (x : Fin r → n → ℂ) :
    (star (∑ k, x k) ⬝ᵥ (H *ᵥ (∑ k, x k))).re ≤
      (r : ℝ) * ∑ k, (star (x k) ⬝ᵥ (H *ᵥ x k)).re := by
  have hnonneg : ∀ j k : Fin r,
      0 ≤ (star (x j - x k) ⬝ᵥ (H *ᵥ (x j - x k))).re := fun j k =>
    (Complex.le_def.mp (hH.dotProduct_mulVec_nonneg (x j - x k))).1
  have hsum_nonneg :
      0 ≤ ∑ j : Fin r, ∑ k : Fin r, (star (x j - x k) ⬝ᵥ (H *ᵥ (x j - x k))).re :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hnonneg j k
  have hexpand : ∀ j k : Fin r,
      (star (x j - x k) ⬝ᵥ (H *ᵥ (x j - x k))).re =
        (star (x j) ⬝ᵥ (H *ᵥ x j)).re + (star (x k) ⬝ᵥ (H *ᵥ x k)).re
          - (star (x j) ⬝ᵥ (H *ᵥ x k)).re - (star (x k) ⬝ᵥ (H *ᵥ x j)).re := by
    intro j k
    have h1 : star (x j - x k) ⬝ᵥ (H *ᵥ (x j - x k)) =
        star (x j) ⬝ᵥ (H *ᵥ x j) + star (x k) ⬝ᵥ (H *ᵥ x k)
          - star (x j) ⬝ᵥ (H *ᵥ x k) - star (x k) ⬝ᵥ (H *ᵥ x j) := by
      simp only [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
      ring
    rw [h1]
    simp only [Complex.sub_re, Complex.add_re]
  have hbilin :
      (star (∑ k, x k) ⬝ᵥ (H *ᵥ (∑ k, x k))).re =
        ∑ j : Fin r, ∑ k : Fin r, (star (x j) ⬝ᵥ (H *ᵥ x k)).re := by
    have h1 : star (∑ k, x k) ⬝ᵥ (H *ᵥ (∑ k, x k)) =
        ∑ j : Fin r, ∑ k : Fin r, star (x j) ⬝ᵥ (H *ᵥ x k) := by
      rw [star_sum, Matrix.mulVec_sum, sum_dotProduct_fin]
      refine Finset.sum_congr rfl fun j _ => dotProduct_sum_fin _ _ _
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Complex.re_sum _ _
  have hid :
      ∑ j : Fin r, ∑ k : Fin r, (star (x j - x k) ⬝ᵥ (H *ᵥ (x j - x k))).re =
        2 * ((r : ℝ) * ∑ k, (star (x k) ⬝ᵥ (H *ᵥ x k)).re) -
          2 * (star (∑ k, x k) ⬝ᵥ (H *ᵥ (∑ k, x k))).re := by
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ _j : Fin r, ∑ k : Fin r, (star (x k) ⬝ᵥ (H *ᵥ x k)).re) =
        (r : ℝ) * ∑ k : Fin r, (star (x k) ⬝ᵥ (H *ᵥ x k)).re := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hs2 : (∑ j : Fin r, ∑ _k : Fin r, (star (x j) ⬝ᵥ (H *ᵥ x j)).re) =
        (r : ℝ) * ∑ j : Fin r, (star (x j) ⬝ᵥ (H *ᵥ x j)).re := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hs3 : (∑ j : Fin r, ∑ k : Fin r, (star (x k) ⬝ᵥ (H *ᵥ x j)).re) =
        ∑ j : Fin r, ∑ k : Fin r, (star (x j) ⬝ᵥ (H *ᵥ x k)).re := Finset.sum_comm
    rw [hs1, hs2, hs3, hbilin]
    ring
  linarith

/-- **All-Order Nilpotent Real-Part Barrier:**
For every `r : ℕ` and every `U : Matrix n n ℂ` with `U ^ r = 0`, if `H = 1 + U + Uᴴ ≥ 0`
then `r • 1 - H ≥ 0` in the Loewner order. Proved via the orthogonal kernel-flag
decomposition `0 = ker(U⁰) ⊆ ker(U¹) ⊆ ⋯ ⊆ ker(Uʳ) = ℂⁿ`. -/
theorem nilpotent_real_part_barrier {n : Type u} [Fintype n] [DecidableEq n] {r : ℕ} {U : Matrix n n ℂ}
    (hUr : U ^ r = 0) (hH : (1 + U + Uᴴ).PosSemidef) :
    ((r : ℂ) • (1 : Matrix n n ℂ) - (1 + U + Uᴴ)).PosSemidef := by
  let H : Matrix n n ℂ := 1 + U + Uᴴ
  have hH_herm : H.IsHermitian := hH.isHermitian
  have hDiff_herm : ((r : ℂ) • (1 : Matrix n n ℂ) - H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hH_herm.eq]
    simp
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hDiff_herm, fun v => ?_⟩
  let linU : ℕ → (EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) := fun k =>
    { toFun := fun w => WithLp.toLp 2 ((U ^ k) *ᵥ (WithLp.ofLp w))
      map_add' := fun a b => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c a => by ext i; simp [Matrix.mulVec_smul] }
  let V : ℕ → Submodule ℂ (EuclideanSpace ℂ n) := fun k => LinearMap.ker (linU k)
  have hV_mono : ∀ {a b : ℕ}, a ≤ b → V a ≤ V b := by
    intro a b hab w hw
    change WithLp.toLp 2 ((U ^ b) *ᵥ WithLp.ofLp w) = 0
    have hwa : (U ^ a) *ᵥ WithLp.ofLp w = 0 := by
      have := congrArg WithLp.ofLp hw
      simpa [linU] using this
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [add_comm, pow_add, ← Matrix.mulVec_mulVec, hwa, Matrix.mulVec_zero]
    rfl
  have hV_zero : V 0 = ⊥ := by
    ext w; simp [V, linU, pow_zero]
  have hV_top : V r = ⊤ := by
    ext w; simp [V, linU, hUr]
  have hU_map : ∀ (k : ℕ) (w : EuclideanSpace ℂ n), w ∈ V (k + 1) →
      WithLp.toLp 2 (U *ᵥ WithLp.ofLp w) ∈ V k := by
    intro k w hw
    change WithLp.toLp 2 ((U ^ k) *ᵥ (U *ᵥ WithLp.ofLp w)) = 0
    have hwk : (U ^ (k + 1)) *ᵥ WithLp.ofLp w = 0 := by
      have := congrArg WithLp.ofLp hw
      simpa [linU] using this
    rw [Matrix.mulVec_mulVec, ← pow_succ, hwk]
    rfl
  let vE : EuclideanSpace ℂ n := WithLp.toLp 2 v
  let p : ℕ → EuclideanSpace ℂ n := fun k => ((V k).orthogonalProjectionOnto vE : EuclideanSpace ℂ n)
  have hp_mem : ∀ k, p k ∈ V k := fun k => ((V k).orthogonalProjectionOnto vE).2
  have hp_zero : p 0 = 0 := by
    have h := hp_mem 0
    rw [hV_zero] at h
    exact h
  have hp_top : p r = vE := by
    have hsub : vE ∈ V r := by rw [hV_top]; trivial
    exact congrArg Subtype.val ((V r).orthogonalProjectionOnto_mem_subspace_eq_self ⟨vE, hsub⟩)
  have hp_orth : ∀ (k : ℕ) (u : EuclideanSpace ℂ n), u ∈ V k →
      inner ℂ u (vE - p k) = 0 := by
    intro k u hu
    have hmem : vE - p k ∈ (V k)ᗮ := Submodule.sub_starProjection_mem_orthogonal vE
    exact hmem u hu
  let xE : Fin r → EuclideanSpace ℂ n := fun k => p (k.1 + 1) - p k.1
  let x : Fin r → (n → ℂ) := fun k => WithLp.ofLp (xE k)
  have hsum_xE : ∑ k : Fin r, xE k = vE := by
    have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (p (k + 1) - p k) = p m - p 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; abel
    rw [Fin.sum_univ_eq_sum_range (fun k => p (k + 1) - p k) r, htel r, hp_top, hp_zero, sub_zero]
  have hsum_x : ∑ k : Fin r, x k = v := by
    have h1 := congrArg WithLp.ofLp hsum_xE
    simpa [x, vE] using h1
  have hxE_mem : ∀ k : Fin r, xE k ∈ V (k.1 + 1) := fun k =>
    Submodule.sub_mem _ (hp_mem (k.1 + 1)) (hV_mono (Nat.le_succ k.1) (hp_mem k.1))
  have hxE_orth : ∀ (k : Fin r) (u : EuclideanSpace ℂ n), u ∈ V k.1 →
      inner ℂ u (xE k) = 0 := by
    intro k u hu
    have h1 : inner ℂ u (vE - p k.1) = 0 := hp_orth k.1 u hu
    have h2 : inner ℂ u (vE - p (k.1 + 1)) = 0 :=
      hp_orth (k.1 + 1) u (hV_mono (Nat.le_succ k.1) hu)
    have h3 : xE k = (vE - p k.1) - (vE - p (k.1 + 1)) := by
      show p (k.1 + 1) - p k.1 = (vE - p k.1) - (vE - p (k.1 + 1))
      abel
    rw [h3, inner_sub_right, h1, h2, sub_zero]
  have hxE_pair_orth : ∀ j k : Fin r, j ≠ k → inner ℂ (xE j) (xE k) = 0 := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact hxE_orth k (xE j) (hV_mono (Nat.succ_le_of_lt hlt) (hxE_mem j))
    · exact inner_eq_zero_symm.mp
        (hxE_orth j (xE k) (hV_mono (Nat.succ_le_of_lt hgt) (hxE_mem k)))
  have hinner_eq : ∀ a b : EuclideanSpace ℂ n,
      inner ℂ a b = star (WithLp.ofLp a) ⬝ᵥ WithLp.ofLp b := by
    intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hx_U_zero : ∀ k : Fin r, star (x k) ⬝ᵥ (U *ᵥ x k) = 0 := by
    intro k
    have hmem : WithLp.toLp 2 (U *ᵥ x k) ∈ V k.1 := hU_map k.1 (xE k) (hxE_mem k)
    have h0 := hxE_orth k (WithLp.toLp 2 (U *ᵥ x k)) hmem
    have hsym := inner_eq_zero_symm.mp h0
    rw [hinner_eq] at hsym
    exact hsym
  have hx_Uh_zero : ∀ k : Fin r, star (x k) ⬝ᵥ (Uᴴ *ᵥ x k) = 0 := by
    intro k
    have h1 : star (x k) ⬝ᵥ (Uᴴ *ᵥ x k) = star (star (x k) ⬝ᵥ (U *ᵥ x k)) := by
      rw [star_dotProduct_eq, star_star, Matrix.dotProduct_mulVec]
      have h2 : star (U *ᵥ x k) = star (x k) ᵥ* Uᴴ := by
        ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, mul_comm]
      rw [h2, ← Matrix.dotProduct_mulVec]
    rw [h1, hx_U_zero k, star_zero]
  have hx_H : ∀ k : Fin r, star (x k) ⬝ᵥ (H *ᵥ x k) = star (x k) ⬝ᵥ x k := by
    intro k
    simp only [H, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
      hx_U_zero k, hx_Uh_zero k, add_zero]
  have hpyth : ∑ k : Fin r, (star (x k) ⬝ᵥ x k).re = (star v ⬝ᵥ v).re := by
    have h1 : star v ⬝ᵥ v = ∑ j : Fin r, ∑ k : Fin r, star (x j) ⬝ᵥ x k := by
      rw [← hsum_x, star_sum, sum_dotProduct_fin]
      refine Finset.sum_congr rfl fun j _ => dotProduct_sum_fin _ _ _
    have h2 : ∑ j : Fin r, ∑ k : Fin r, star (x j) ⬝ᵥ x k =
        ∑ k : Fin r, star (x k) ⬝ᵥ x k := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · intro k _ hkj
        rw [← hinner_eq (xE j) (xE k)]
        exact hxE_pair_orth j k (Ne.symm hkj)
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [h1, h2, Complex.re_sum]
  have hcs := posSemidef_quad_sum_le hH x
  rw [hsum_x] at hcs
  have hcs' : (star v ⬝ᵥ (H *ᵥ v)).re ≤ (r : ℝ) * (star v ⬝ᵥ v).re := by
    change (star v ⬝ᵥ (H *ᵥ v)).re ≤ (r : ℝ) * ∑ k, (star (x k) ⬝ᵥ (H *ᵥ x k)).re at hcs
    simpa only [hx_H, hpyth] using hcs
  have hquad_real : (star v ⬝ᵥ (((r : ℂ) • (1 : Matrix n n ℂ) - H) *ᵥ v)).im = 0 := by
    have hconj : star (star v ⬝ᵥ (((r : ℂ) • (1 : Matrix n n ℂ) - H) *ᵥ v)) =
        star v ⬝ᵥ (((r : ℂ) • (1 : Matrix n n ℂ) - H) *ᵥ v) := by
      rw [star_dotProduct_eq, star_star]
      have h2 : star (((r : ℂ) • (1 : Matrix n n ℂ) - H) *ᵥ v) =
          star v ᵥ* ((r : ℂ) • (1 : Matrix n n ℂ) - H)ᴴ := by
        ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, mul_comm]
      rw [h2, hDiff_herm.eq, Matrix.dotProduct_mulVec]
    exact Complex.conj_eq_iff_im.mp hconj
  have hquad_re : 0 ≤ (star v ⬝ᵥ (((r : ℂ) • (1 : Matrix n n ℂ) - H) *ᵥ v)).re := by
    have heq : star v ⬝ᵥ (((r : ℂ) • (1 : Matrix n n ℂ) - H) *ᵥ v) =
        (r : ℂ) * (star v ⬝ᵥ v) - star v ⬝ᵥ (H *ᵥ v) := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
    rw [heq, Complex.sub_re, Complex.mul_re]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    linarith
  exact Complex.le_def.mpr ⟨by simpa using hquad_re, by simpa using hquad_real.symm⟩

/-- Concrete sharpness witness for Theorem 1 at `r = 2` and `r = 3`:
the `r × r` strictly upper-ones matrix `U_r` satisfies `U_r ^ r = 0`, `H_r = 1 + U_r + U_rᴴ`
is the all-ones matrix, and `H_r *ᵥ 1 = r • 1` (attaining `λ_max(H_r) = r`). -/
theorem nilpotent_upper_ones_sharp_r2_r3 :
    let U2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let U3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 1; 0, 0, 1; 0, 0, 0]
    U2 ^ 2 = 0 ∧ (1 + U2 + U2ᴴ) *ᵥ ![1, 1] = (2 : ℂ) • ![1, 1] ∧
    U3 ^ 3 = 0 ∧ (1 + U3 + U3ᴴ) *ᵥ ![1, 1, 1] = (3 : ℂ) • ![1, 1, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply]
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

end NilpotentBarrier

/-! ## Non-Vacuity Witness -/

example :
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 + U + Uᴴ)).PosSemidef := by
  intro U
  have hU2 : U ^ 2 = 0 := nilpotent_upper_ones_sharp_r2_r3.1
  have hH : (1 + U + Uᴴ).PosSemidef := by
    let v : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0]
    have heq : (1 + U + Uᴴ : Matrix (Fin 2) (Fin 2) ℂ) = vᴴ * v := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U, v, Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self v
  exact nilpotent_real_part_barrier hU2 hH

end MatrixInequalities
