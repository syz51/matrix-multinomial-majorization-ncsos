import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import MatrixInequalities.MultinomialCore

/-!
# Exact `23/48` Sextic NC-SOS Identity & Optimality 

Certifies Theorem 3 of :

1. `sextic_ncsos_23_48_exact_identity`: For every finite index type `n`, every Hermitian `R`
   (`A := R * R ≥ 0`), and every Hermitian `B`,
   `48 ‖(A + i B)³‖_F² = 23 Re tr(A⁶) + ‖5 A³ - 12 R B² R‖_F²`
   `  + 12 ‖A² B + B A² - 2 A B A - 2 B³‖_F² + 72 ‖A B A‖_F² + 192 ‖A R B R‖_F²`.
2. `sextic_ncsos_23_48_inequality`: Coordinate-free corollary `(23 / 48) Re tr(A⁶) ≤ ‖(A + i B)³‖_F²`
   for EVERY PSD `A : Matrix n n ℂ` and Hermitian `B : Matrix n n ℂ` (via spectral square root).
3. `sextic_ncsos_2x2_optimum_bounds`: Exact `2 × 2` optimum `c₃* = (73 - 13 √13) / 54`
   satisfies `23 / 48 < c₃* < 484 / 1000` (gap `< 1%`, specifically `0.968%`).
4. `sextic_indefinite_nilpotent_counterexample`: Exact `3 × 3` nilpotent `U₃` (`U₃³ = 0`)
   with indefinite real part `A = (U₃ + U₃ᴴ) / 2` (`Re tr(A⁶) = 33/32 > 0`), proving `A ≥ 0`
   is load-bearing.
-/

open scoped Matrix BigOperators ComplexOrder

namespace MatrixInequalities

section SexticNCSOS

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral square root of any PSD complex matrix `A : Matrix n n ℂ`. -/
lemma psdSqrt_isHermitian {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (psdSqrt hA).IsHermitian := by
  unfold psdSqrt Matrix.IsHermitian
  rw [Unitary.conjStarAlgAut_apply]
  have hdiag :
      (Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)))ᴴ =
        Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hdiag,
    show (star (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ))ᴴ =
      (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ) from star_star _,
    mul_assoc]
  rfl

lemma psdSqrt_mul_self {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    psdSqrt hA * psdSqrt hA = A := by
  unfold psdSqrt
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  have heig : ∀ i : n, 0 ≤ hA.isHermitian.eigenvalues i :=
    hA.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hA
  have hsq :
      (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ) *
        (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)) =
      (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    ext i
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (heig i)]
  rw [hsq, ← hA.isHermitian.spectral_theorem]

omit [DecidableEq n] in
/-- **Theorem 3a (1-Line Exact `23/48` Sextic NC-SOS Identity, `Matrix Analysis` / `C2.1`):**
For every Hermitian `R` (`A := R * R ≥ 0`) and every Hermitian `B`,
`48 ‖(A + i B)³‖_F² = 23 Re tr(A⁶) + ‖5 A³ - 12 R B² R‖_F²`
`  + 12 ‖A² B + B A² - 2 A B A - 2 B³‖_F² + 72 ‖A B A‖_F² + 192 ‖A R B R‖_F²`. -/
theorem sextic_ncsos_23_48_exact_identity {R B : Matrix n n ℂ}
    (hR : R.IsHermitian) (hB : B.IsHermitian) :
    let A := R * R
    let A2 := A * A
    let A3 := A2 * A
    let B2 := B * B
    let B3 := B2 * B
    let V := A + Complex.I • B
    48 * frobSq (V * V * V) =
      23 * ((A3 * A3).trace).re
      + frobSq ((5 : ℂ) • A3 - (12 : ℂ) • (R * B2 * R))
      + 12 * frobSq (A2 * B + B * A2 - (2 : ℂ) • (A * B * A) - (2 : ℂ) • B3)
      + 72 * frobSq (A * B * A)
      + 192 * frobSq (A * R * B * R) := by
  intro A A2 A3 B2 B3 V
  have hRh : Rᴴ = R := hR.eq
  have hBh : Bᴴ = B := hB.eq
  have hAh : Aᴴ = A := by simp [A, Matrix.conjTranspose_mul, hRh]
  have hA2h : A2ᴴ = A2 := by simp [A2, Matrix.conjTranspose_mul, hAh]
  have hA3h : A3ᴴ = A3 := by simp [A3, A2, Matrix.conjTranspose_mul, hAh, Matrix.mul_assoc]
  have hB2h : B2ᴴ = B2 := by simp [B2, Matrix.conjTranspose_mul, hBh]
  have hB3h : B3ᴴ = B3 := by simp [B3, B2, Matrix.conjTranspose_mul, hBh, Matrix.mul_assoc]
  let X : Matrix n n ℂ := A3 - A * B2 - B * A * B - B2 * A
  let Y : Matrix n n ℂ := A2 * B + A * B * A + B * A2 - B3
  have hXh : Xᴴ = X := by
    simp only [X, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hA3h, hAh, hBh, hB2h,
      Matrix.mul_assoc]
    abel
  have hYh : Yᴴ = Y := by
    simp only [Y, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      hA2h, hAh, hBh, hB3h, Matrix.mul_assoc]
    abel
  have hV3 : V * V * V = X + Complex.I • Y := by
    simp only [V, X, Y, A2, A3, B2, B3, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hV3h : (V * V * V)ᴴ = X - Complex.I • Y := by
    rw [hV3, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hXh, hYh]
    simp [sub_eq_add_neg]
  have hfrob_V3 : frobSq (V * V * V) = ((X * X).trace).re + ((Y * Y).trace).re := by
    unfold frobSq
    rw [hV3h, hV3]
    have hexp : (X - Complex.I • Y) * (X + Complex.I • Y) =
        X * X + Y * Y + Complex.I • (X * Y - Y * X) := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf
      simp [Complex.I_sq]
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_mul_comm X Y, sub_self, smul_zero, add_zero, Complex.add_re]
  let tA6 := ((A3 * A3).trace).re
  let tA4B2 := ((A2 * A2 * B2).trace).re
  let tA3BAB := ((A3 * B * A * B).trace).re
  let tAB2AB2 := ((A * B2 * A * B2).trace).re
  let tA2B4 := ((A2 * B2 * B2).trace).re
  let tAB3AB := ((A * B3 * A * B).trace).re
  let tA2BA2B := ((A2 * B * A2 * B).trace).re
  let tB6 := ((B3 * B3).trace).re
  have hcyc_A4B2 : ∀ M : Matrix n n ℂ,
      M = A3 * (A * B2) ∨ M = A3 * (B2 * A) ∨ M = (A * B2) * A3 ∨ M = (B2 * A) * A3 ∨
      M = (A2 * B) * (B * A2) ∨ M = (B * A2) * (A2 * B) →
      (M.trace).re = tA4B2 := by
    intro M hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [tA4B2, A3, A2, Matrix.mul_assoc]
    · calc
        ((A3 * (B2 * A)).trace).re = (((A3 * B2) * A).trace).re := by simp [Matrix.mul_assoc]
        _ = ((A * (A3 * B2)).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tA4B2 := by simp [tA4B2, A3, A2, Matrix.mul_assoc]
    · rw [Matrix.trace_mul_comm]; simp [tA4B2, A3, A2, Matrix.mul_assoc]
    · calc
        (((B2 * A) * A3).trace).re = ((B2 * (A * A3)).trace).re := by simp [Matrix.mul_assoc]
        _ = (((A * A3) * B2).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tA4B2 := by simp [tA4B2, A3, A2, Matrix.mul_assoc]
    · calc
        (((A2 * B) * (B * A2)).trace).re = (((A2 * B * B) * A2).trace).re := by
          simp [Matrix.mul_assoc]
        _ = ((A2 * (A2 * B * B)).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tA4B2 := by simp [tA4B2, B2, Matrix.mul_assoc]
    · calc
        (((B * A2) * (A2 * B)).trace).re = ((B * (A2 * A2 * B)).trace).re := by
          simp [Matrix.mul_assoc]
        _ = (((A2 * A2 * B) * B).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tA4B2 := by simp [tA4B2, B2, Matrix.mul_assoc]
  have hcyc_A3BAB : ∀ M : Matrix n n ℂ,
      M = A3 * (B * A * B) ∨ M = (B * A * B) * A3 ∨
      M = (A2 * B) * (A * B * A) ∨ M = (A * B * A) * (A2 * B) ∨
      M = (B * A2) * (A * B * A) ∨ M = (A * B * A) * (B * A2) →
      (M.trace).re = tA3BAB := by
    intro M hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [tA3BAB, Matrix.mul_assoc]
    · rw [Matrix.trace_mul_comm]; simp [tA3BAB, Matrix.mul_assoc]
    · calc
        (((A2 * B) * (A * B * A)).trace).re = (((A2 * B * A * B) * A).trace).re := by
          simp [Matrix.mul_assoc]
        _ = ((A * (A2 * B * A * B)).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tA3BAB := by simp [tA3BAB, A3, A2, Matrix.mul_assoc]
    · calc
        (((A * B * A) * (A2 * B)).trace).re = (((A * B) * (A3 * B)).trace).re := by
          simp [A3, A2, Matrix.mul_assoc]
        _ = (((A3 * B) * (A * B)).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tA3BAB := by simp [tA3BAB, Matrix.mul_assoc]
    · calc
        (((B * A2) * (A * B * A)).trace).re = ((B * (A3 * B * A)).trace).re := by
          simp [A3, A2, Matrix.mul_assoc]
        _ = (((A3 * B * A) * B).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tA3BAB := by simp [tA3BAB, Matrix.mul_assoc]
    · have h1 := (re_trace_conjTranspose ((A * B * A) * (B * A2))).symm
      rw [h1]
      simp only [Matrix.conjTranspose_mul, hAh, hBh, hA2h, Matrix.mul_assoc]
      calc
        ((A2 * (B * (A * (B * A)))).trace).re = (((A2 * B * A * B) * A).trace).re := by
          simp [Matrix.mul_assoc]
        _ = ((A * (A2 * B * A * B)).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tA3BAB := by simp [tA3BAB, A3, A2, Matrix.mul_assoc]
  have hcyc_AB2AB2 : ∀ M : Matrix n n ℂ,
      M = (A * B2) * (A * B2) ∨ M = (B2 * A) * (B2 * A) ∨ M = (B * A * B) * (B * A * B) →
      (M.trace).re = tAB2AB2 := by
    intro M hM
    rcases hM with rfl | rfl | rfl
    · simp [tAB2AB2, Matrix.mul_assoc]
    · calc
        (((B2 * A) * (B2 * A)).trace).re = ((B2 * (A * B2 * A)).trace).re := by
          simp [Matrix.mul_assoc]
        _ = (((A * B2 * A) * B2).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tAB2AB2 := by simp [tAB2AB2, Matrix.mul_assoc]
    · calc
        (((B * A * B) * (B * A * B)).trace).re = ((B * (A * B2 * A * B)).trace).re := by
          simp [B2, Matrix.mul_assoc]
        _ = (((A * B2 * A * B) * B).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tAB2AB2 := by simp [tAB2AB2, B2, Matrix.mul_assoc]
  have hcyc_A2B4 : ∀ M : Matrix n n ℂ,
      M = (A * B2) * (B2 * A) ∨ M = (B2 * A) * (A * B2) ∨
      M = (A2 * B) * B3 ∨ M = B3 * (A2 * B) ∨ M = (B * A2) * B3 ∨ M = B3 * (B * A2) →
      (M.trace).re = tA2B4 := by
    intro M hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl
    · calc
        (((A * B2) * (B2 * A)).trace).re = (((A * B2 * B2) * A).trace).re := by
          simp [Matrix.mul_assoc]
        _ = ((A * (A * B2 * B2)).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tA2B4 := by simp [tA2B4, A2, Matrix.mul_assoc]
    · calc
        (((B2 * A) * (A * B2)).trace).re = ((B2 * (A2 * B2)).trace).re := by
          simp [A2, Matrix.mul_assoc]
        _ = (((A2 * B2) * B2).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tA2B4 := by simp [tA2B4, Matrix.mul_assoc]
    · simp [tA2B4, B3, B2, Matrix.mul_assoc]
    · rw [Matrix.trace_mul_comm]; simp [tA2B4, B3, B2, Matrix.mul_assoc]
    · calc
        (((B * A2) * B3).trace).re = ((B * (A2 * B3)).trace).re := by simp [Matrix.mul_assoc]
        _ = (((A2 * B3) * B).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tA2B4 := by simp [tA2B4, B3, B2, Matrix.mul_assoc]
    · calc
        ((B3 * (B * A2)).trace).re = (((B3 * B) * A2).trace).re := by simp [Matrix.mul_assoc]
        _ = ((A2 * (B3 * B)).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tA2B4 := by simp [tA2B4, B3, B2, Matrix.mul_assoc]
  have hcyc_AB3AB : ∀ M : Matrix n n ℂ,
      M = (A * B2) * (B * A * B) ∨ M = (B * A * B) * (A * B2) ∨
      M = (B * A * B) * (B2 * A) ∨ M = (B2 * A) * (B * A * B) ∨
      M = (A * B * A) * B3 ∨ M = B3 * (A * B * A) →
      (M.trace).re = tAB3AB := by
    intro M hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [tAB3AB, B3, B2, Matrix.mul_assoc]
    · have h1 := (re_trace_conjTranspose ((B * A * B) * (A * B2))).symm
      rw [h1]; simp only [Matrix.conjTranspose_mul, hAh, hBh, hB2h, tAB3AB, B3, B2, Matrix.mul_assoc]
      calc
        ((B * (B * (A * (B * (A * B))))).trace).re =
            (((B * B) * (A * B * A * B)).trace).re := by simp [Matrix.mul_assoc]
        _ = (((A * B * A * B) * (B * B)).trace).re := by rw [Matrix.trace_mul_comm]
        _ = ((A * (B * (B * (B * (A * B))))).trace).re := by
          have h2 := (re_trace_conjTranspose ((A * B * A * B) * (B * B))).symm
          rw [h2]; simp only [Matrix.conjTranspose_mul, hAh, hBh, Matrix.mul_assoc]
          calc
            ((B * (B * (B * (A * (B * A))))).trace).re =
                (((B * B * B * A * B) * A).trace).re := by simp [Matrix.mul_assoc]
            _ = ((A * (B * B * B * A * B)).trace).re := by rw [Matrix.trace_mul_comm]
            _ = ((A * (B * (B * (B * (A * B))))).trace).re := by simp [Matrix.mul_assoc]
    · calc
        (((B * A * B) * (B2 * A)).trace).re = (((B * A * B * B2) * A).trace).re := by
          simp [Matrix.mul_assoc]
        _ = ((A * (B * A * B * B2)).trace).re := by rw [Matrix.trace_mul_comm]
        _ = (((A * (B * A * B * B2))ᴴ).trace).re := (re_trace_conjTranspose _).symm
        _ = tAB3AB := by
          simp only [Matrix.conjTranspose_mul, hAh, hBh, hB2h, tAB3AB, B3, B2, Matrix.mul_assoc]
          calc
            ((B * (B * (B * (A * (B * A))))).trace).re =
                (((B * B * B * A * B) * A).trace).re := by simp [Matrix.mul_assoc]
            _ = ((A * (B * B * B * A * B)).trace).re := by rw [Matrix.trace_mul_comm]
            _ = ((A * (B * (B * (B * (A * B))))).trace).re := by simp [Matrix.mul_assoc]
    · calc
        (((B2 * A) * (B * A * B)).trace).re = ((B2 * (A * B * A * B)).trace).re := by
          simp [Matrix.mul_assoc]
        _ = (((A * B * A * B) * B2).trace).re := by rw [Matrix.trace_mul_comm]
        _ = ((((A * B * A * B) * B2)ᴴ).trace).re := (re_trace_conjTranspose _).symm
        _ = tAB3AB := by
          simp only [Matrix.conjTranspose_mul, hAh, hBh, hB2h, tAB3AB, B3, B2, Matrix.mul_assoc]
          calc
            ((B * (B * (B * (A * (B * A))))).trace).re =
                (((B * B * B * A * B) * A).trace).re := by simp [Matrix.mul_assoc]
            _ = ((A * (B * B * B * A * B)).trace).re := by rw [Matrix.trace_mul_comm]
            _ = ((A * (B * (B * (B * (A * B))))).trace).re := by simp [Matrix.mul_assoc]
    · calc
        (((A * B * A) * B3).trace).re = ((A * (B * A * B3)).trace).re := by simp [Matrix.mul_assoc]
        _ = ((((A * (B * A * B3))ᴴ)).trace).re := (re_trace_conjTranspose _).symm
        _ = tAB3AB := by
          simp only [Matrix.conjTranspose_mul, hAh, hBh, hB3h, tAB3AB, Matrix.mul_assoc]
          calc
            ((B3 * (A * (B * A))).trace).re = (((B3 * A * B) * A).trace).re := by
              simp [Matrix.mul_assoc]
            _ = ((A * (B3 * A * B)).trace).re := by rw [Matrix.trace_mul_comm]
            _ = ((A * (B3 * (A * B))).trace).re := by simp [Matrix.mul_assoc]
    · calc
        ((B3 * (A * B * A)).trace).re = (((B3 * A * B) * A).trace).re := by simp [Matrix.mul_assoc]
        _ = ((A * (B3 * A * B)).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tAB3AB := by simp [tAB3AB, Matrix.mul_assoc]
  have hcyc_A2BA2B : ∀ M : Matrix n n ℂ,
      M = (A2 * B) * (A2 * B) ∨ M = (B * A2) * (B * A2) ∨ M = (A * B * A) * (A * B * A) →
      (M.trace).re = tA2BA2B := by
    intro M hM
    rcases hM with rfl | rfl | rfl
    · simp [tA2BA2B, Matrix.mul_assoc]
    · calc
        (((B * A2) * (B * A2)).trace).re = ((B * (A2 * B * A2)).trace).re := by
          simp [Matrix.mul_assoc]
        _ = (((A2 * B * A2) * B).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tA2BA2B := by simp [tA2BA2B, Matrix.mul_assoc]
    · calc
        (((A * B * A) * (A * B * A)).trace).re = (((A * B * A2 * B) * A).trace).re := by
          simp [A2, Matrix.mul_assoc]
        _ = ((A * (A * B * A2 * B)).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tA2BA2B := by simp [tA2BA2B, A2, Matrix.mul_assoc]
  have hXX : ((X * X).trace).re =
      tA6 - 4 * tA4B2 - 2 * tA3BAB + 3 * tAB2AB2 + 2 * tA2B4 + 4 * tAB3AB := by
    simp only [X, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hcyc_A4B2 _ (Or.inl rfl), hcyc_A4B2 _ (Or.inr <| Or.inl rfl),
      hcyc_A4B2 _ (Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A4B2 _ (Or.inr <| Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A3BAB _ (Or.inl rfl), hcyc_A3BAB _ (Or.inr <| Or.inl rfl),
      hcyc_AB2AB2 _ (Or.inl rfl), hcyc_AB2AB2 _ (Or.inr <| Or.inl rfl),
      hcyc_AB2AB2 _ (Or.inr <| Or.inr rfl),
      hcyc_A2B4 _ (Or.inl rfl), hcyc_A2B4 _ (Or.inr <| Or.inl rfl),
      hcyc_AB3AB _ (Or.inl rfl), hcyc_AB3AB _ (Or.inr <| Or.inl rfl),
      hcyc_AB3AB _ (Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_AB3AB _ (Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)]
    ring
  have hYY : ((Y * Y).trace).re =
      2 * tA4B2 + 3 * tA2BA2B + 4 * tA3BAB - 4 * tA2B4 - 2 * tAB3AB + tB6 := by
    simp only [Y, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
    rw [hcyc_A2BA2B _ (Or.inl rfl), hcyc_A2BA2B _ (Or.inr <| Or.inl rfl),
      hcyc_A2BA2B _ (Or.inr <| Or.inr rfl),
      hcyc_A4B2 _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A4B2 _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr rfl),
      hcyc_A3BAB _ (Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A3BAB _ (Or.inr <| Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A3BAB _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A3BAB _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr rfl),
      hcyc_A2B4 _ (Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A2B4 _ (Or.inr <| Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A2B4 _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A2B4 _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr rfl),
      hcyc_AB3AB _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_AB3AB _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr rfl)]
    ring
  have hT1 : frobSq ((5 : ℂ) • A3 - (12 : ℂ) • (R * B2 * R)) =
      25 * tA6 - 120 * tA4B2 + 144 * tAB2AB2 := by
    have hRB2Rh : (R * B2 * R)ᴴ = R * B2 * R := by
      simp [Matrix.conjTranspose_mul, hRh, hB2h, Matrix.mul_assoc]
    have hc1 : ((A3 * (R * B2 * R)).trace).re = tA4B2 := by
      calc
        ((A3 * (R * B2 * R)).trace).re = (((A3 * R * B2) * R).trace).re := by
          simp [Matrix.mul_assoc]
        _ = ((R * (A3 * R * B2)).trace).re := by rw [Matrix.trace_mul_comm]
        _ = tA4B2 := by simp [tA4B2, A3, A2, A, Matrix.mul_assoc]
    have hc2 : (((R * B2 * R) * A3).trace).re = tA4B2 := by
      rw [Matrix.trace_mul_comm]; exact hc1
    have hc3 : (((R * B2 * R) * (R * B2 * R)).trace).re = tAB2AB2 := by
      calc
        (((R * B2 * R) * (R * B2 * R)).trace).re = ((R * (B2 * A * B2 * R)).trace).re := by
          simp [A, Matrix.mul_assoc]
        _ = (((B2 * A * B2 * R) * R).trace).re := by rw [Matrix.trace_mul_comm]
        _ = (((B2 * A) * (B2 * A)).trace).re := by simp [A, Matrix.mul_assoc]
        _ = tAB2AB2 := hcyc_AB2AB2 _ (Or.inr <| Or.inl rfl)
    unfold frobSq
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      hA3h, hRB2Rh]
    simp only [Complex.star_def, Complex.conj_ofNat, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    rw [hc1, hc2, hc3]
    change 5 * (5 * tA6 - 12 * tA4B2) - 12 * (5 * tA4B2 - 12 * tAB2AB2) = _
    ring
  have hT2 : frobSq (A2 * B + B * A2 - (2 : ℂ) • (A * B * A) - (2 : ℂ) • B3) =
      2 * tA4B2 + 6 * tA2BA2B - 8 * tA3BAB - 8 * tA2B4 + 8 * tAB3AB + 4 * tB6 := by
    let T2 := A2 * B + B * A2 - (2 : ℂ) • (A * B * A) - (2 : ℂ) • B3
    have hT2h : T2ᴴ = T2 := by
      simp only [T2, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, hA2h, hAh, hBh, hB3h, Matrix.mul_assoc,
        Complex.star_def, Complex.conj_ofNat]
      abel
    unfold frobSq
    change ((T2ᴴ * T2).trace).re = _
    rw [hT2h]
    simp only [T2, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    rw [hcyc_A2BA2B _ (Or.inl rfl), hcyc_A2BA2B _ (Or.inr <| Or.inl rfl),
      hcyc_A2BA2B _ (Or.inr <| Or.inr rfl),
      hcyc_A4B2 _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A4B2 _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr rfl),
      hcyc_A3BAB _ (Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A3BAB _ (Or.inr <| Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A3BAB _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A3BAB _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr rfl),
      hcyc_A2B4 _ (Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A2B4 _ (Or.inr <| Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A2B4 _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_A2B4 _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr rfl),
      hcyc_AB3AB _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl),
      hcyc_AB3AB _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr rfl)]
    ring
  have hT3 : frobSq (A * B * A) = tA2BA2B := by
    unfold frobSq
    have h1 : (A * B * A)ᴴ = A * B * A := by
      simp [Matrix.conjTranspose_mul, hAh, hBh, Matrix.mul_assoc]
    rw [h1]
    exact hcyc_A2BA2B _ (Or.inr <| Or.inr rfl)
  have hT4 : frobSq (A * R * B * R) = tA3BAB := by
    unfold frobSq
    simp only [Matrix.conjTranspose_mul, hAh, hRh, hBh, Matrix.mul_assoc]
    calc
      ((R * (B * (R * (A * (A * (R * (B * R))))))).trace).re =
          ((R * (B * (R * A * A * R * B * R))).trace).re := by simp [Matrix.mul_assoc]
      _ = (((B * (R * A * A * R * B * R)) * R).trace).re := by rw [Matrix.trace_mul_comm]
      _ = ((B * (R * A2 * R * B * A)).trace).re := by simp [A2, A, Matrix.mul_assoc]
      _ = (((R * A2 * R * B * A) * B).trace).re := by rw [Matrix.trace_mul_comm]
      _ = ((R * (A2 * R * B * A * B)).trace).re := by simp [Matrix.mul_assoc]
      _ = (((A2 * R * B * A * B) * R).trace).re := by rw [Matrix.trace_mul_comm]
      _ = tA3BAB := by
        have hRA2R : R * A2 * R = A3 := by simp [A3, A2, A, Matrix.mul_assoc]
        calc
          (((A2 * R * B * A * B) * R).trace).re =
              ((A2 * (R * B * A * B * R)).trace).re := by simp [Matrix.mul_assoc]
          _ = (((R * B * A * B * R) * A2).trace).re := by rw [Matrix.trace_mul_comm]
          _ = (((R * B * A * B) * (R * A2)).trace).re := by simp [Matrix.mul_assoc]
          _ = (((R * A2) * (R * B * A * B)).trace).re := by rw [Matrix.trace_mul_comm]
          _ = (((R * A2 * R) * B * A * B).trace).re := by simp [Matrix.mul_assoc]
          _ = tA3BAB := by rw [hRA2R]
  rw [hfrob_V3, hXX, hYY, hT1, hT2, hT3, hT4]
  ring

/-- **Theorem 3b (Coordinate-Free `23/48` Sextic NC-SOS Inequality, `Matrix Analysis` / `C2.1`):**
For EVERY positive semidefinite `A` and Hermitian `B` in `Matrix n n ℂ`,
`(23 / 48) Re tr(A⁶) ≤ ‖(A + i B)³‖_F²`. -/
theorem sextic_ncsos_23_48_inequality {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    let A3 := A * A * A
    let V := A + Complex.I • B
    (23 / 48 : ℝ) * ((A3 * A3).trace).re ≤ frobSq (V * V * V) := by
  intro A3 V
  let R := psdSqrt hA
  have hR : R.IsHermitian := psdSqrt_isHermitian hA
  have hRR : R * R = A := psdSqrt_mul_self hA
  have hid := sextic_ncsos_23_48_exact_identity hR hB
  dsimp only at hid
  rw [hRR] at hid
  have h1 := frobSq_nonneg ((5 : ℂ) • A3 - (12 : ℂ) • (R * (B * B) * R))
  have h2 := frobSq_nonneg (A * A * B + B * (A * A) - (2 : ℂ) • (A * B * A) - (2 : ℂ) • (B * B * B))
  have h3 := frobSq_nonneg (A * B * A)
  have h4 := frobSq_nonneg (A * R * B * R)
  change (23 / 48 : ℝ) * ((A3 * A3).trace).re ≤ frobSq (V * V * V)
  linarith

/-- Exact `2 × 2` optimum bounds for `r = 3`: for `x_* = (√13 - 1) / 6`,
`c₃* = 1 - 2 x_* + x_*² + 2 x_*³ = (73 - 13 √13) / 54` satisfies `23 / 48 < c₃* < 484 / 1000`
(within `0.97%` of the exact `23 / 48` NC-SOS constant). -/
theorem sextic_ncsos_2x2_optimum_bounds :
    let xstar : ℝ := (Real.sqrt 13 - 1) / 6
    let c3star : ℝ := 1 - 2 * xstar + xstar ^ 2 + 2 * xstar ^ 3
    (23 / 48 : ℝ) < c3star ∧ c3star < (484 / 1000 : ℝ) ∧
    (c3star - (23 / 48 : ℝ)) / c3star < (1 / 100 : ℝ) := by
  intro xstar c3star
  have hs_lo : (360555 / 100000 : ℝ) < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs_hi : Real.sqrt 13 < (360556 / 100000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hclosed : c3star = (73 - 13 * Real.sqrt 13) / 54 := by
    dsimp only [c3star, xstar]
    nlinarith [h13]
  rw [hclosed]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Indefinite counterexample proving `A ≥ 0` is load-bearing in Theorem 3:
the `3 × 3` nilpotent upper-ones matrix `U₃` has `U₃³ = 0` (`‖U₃³‖_F² = 0`) while its
indefinite real part `A = (U₃ + U₃ᴴ)/2` (eigenvalues `1, -1/2, -1/2`) has `Re tr(A⁶) = 33/32 > 0`. -/
theorem sextic_indefinite_nilpotent_counterexample :
    let U3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 1; 0, 0, 1; 0, 0, 0]
    let A : Matrix (Fin 3) (Fin 3) ℂ := (1 / 2 : ℂ) • (U3 + U3ᴴ)
    let A3 := A * A * A
    frobSq (U3 * U3 * U3) = 0 ∧ ((A3 * A3).trace).re = (33 / 32 : ℝ) := by
  intro U3 A A3
  have hU3 : U3 * U3 * U3 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U3, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · simp [frobSq, hU3]
  · have hA_mat : A = !![0, (1 / 2 : ℂ), (1 / 2 : ℂ);
        (1 / 2 : ℂ), 0, (1 / 2 : ℂ);
        (1 / 2 : ℂ), (1 / 2 : ℂ), 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, U3]
    have hA3_val : A3 = !![(1 / 4 : ℂ), (3 / 8 : ℂ), (3 / 8 : ℂ);
        (3 / 8 : ℂ), (1 / 4 : ℂ), (3 / 8 : ℂ);
        (3 / 8 : ℂ), (3 / 8 : ℂ), (1 / 4 : ℂ)] := by
      dsimp only [A3]
      rw [hA_mat]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    rw [hA3_val]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num

end SexticNCSOS

/-! ## Non-Vacuity Witness -/

example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let A3 := A * A * A
    let V := A + Complex.I • B
    (23 / 48 : ℝ) * ((A3 * A3).trace).re ≤ frobSq (V * V * V) := by
  intro A B A3 V
  have hA : A.PosSemidef := by
    have heq : A = Matrix.diagonal ![(1 : ℂ), 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    rw [heq]
    apply Matrix.PosSemidef.diagonal
    intro i; fin_cases i <;> simp
  have hB : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  exact sextic_ncsos_23_48_inequality hA hB

end MatrixInequalities
