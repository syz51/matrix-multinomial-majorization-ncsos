import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import MatrixInequalities.SchattenCore

/-!
# 5-Line Shifted Quartic Parity-Cliff Bypass 

Certifies Theorem 2 of :

- `hermitian_complex_square_frobSq`: Exact Frobenius expansion
  `‖(A + i B)²‖_F² = Re tr(A⁴) + Re tr(B⁴) + 2 Re tr(A B A B)` for Hermitian `A, B`.
- `shifted_quartic_block_bypass` & `shifted_quartic_spectral_bypass`: For every Hermitian
  `A, B : Matrix n n ℂ` and `c : ℝ` with `A + c • 1 ≥ 0`,
  `∑ i, (λ_i(A))⁴ - 2 c² ∑ i, (max (λ_i(A)) 0)² ≤ ‖(A + i B)²‖_F²`.
- `shifted_quartic_sharpness_witness`: Exact saturation at `A = diag(3, -1/2)`,
  `B = [[0, √(3/2)], [√(3/2), 0]]` (`1225/16`, zero slack).
-/

open scoped Matrix BigOperators ComplexOrder

namespace MatrixInequalities

section ShiftedQuarticBypass

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Exact Frobenius expansion of `(A + i B)^2` for Hermitian `A, B`:
`‖(A + i B)²‖_F² = Re tr(A⁴) + Re tr(B⁴) + 2 Re tr(A B A B)`. -/
theorem hermitian_complex_square_frobSq {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    let V := A + Complex.I • B
    frobSq (V * V) = ((A * A * A * A).trace).re + ((B * B * B * B).trace).re +
      2 * ((A * B * A * B).trace).re := by
  intro V
  let X : Matrix n n ℂ := A * A - B * B
  let Y : Matrix n n ℂ := A * B + B * A
  have hAh : Aᴴ = A := hA.eq
  have hBh : Bᴴ = B := hB.eq
  have hXh : Xᴴ = X := by
    simp [X, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hAh, hBh]
  have hYh : Yᴴ = Y := by
    simp [Y, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hAh, hBh, add_comm]
  have hV2 : V * V = X + Complex.I • Y := by
    simp only [V, X, Y, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]; ring
  have hV2h : (V * V)ᴴ = X - Complex.I • Y := by
    rw [hV2, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hXh, hYh]
    simp [sub_eq_add_neg]
  have hfrob : frobSq (V * V) = ((X * X).trace).re + ((Y * Y).trace).re := by
    unfold frobSq
    rw [hV2h, hV2]
    have hexp : (X - Complex.I • Y) * (X + Complex.I • Y) =
        X * X + Y * Y + Complex.I • (X * Y - Y * X) := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf; simp [Complex.I_sq]
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_mul_comm X Y, sub_self, smul_zero, add_zero, Complex.add_re]
  rw [hfrob]
  have hX2 : (X * X).trace =
      (A * A * A * A).trace + (B * B * B * B).trace - 2 * (A * A * B * B).trace := by
    simp only [X, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    have hswap : (B * (B * (A * A))).trace = (A * (A * (B * B))).trace := by
      calc
        (B * (B * (A * A))).trace = ((B * B) * (A * A)).trace := by simp [Matrix.mul_assoc]
        _ = ((A * A) * (B * B)).trace := Matrix.trace_mul_comm (B * B) (A * A)
        _ = (A * (A * (B * B))).trace := by simp [Matrix.mul_assoc]
    rw [hswap]; ring
  have hY2 : (Y * Y).trace =
      2 * (A * A * B * B).trace + 2 * (A * B * A * B).trace := by
    simp only [Y, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.mul_assoc]
    have hc1 : (A * (B * (B * A))).trace = (A * (A * (B * B))).trace := by
      calc
        (A * (B * (B * A))).trace = ((A * B * B) * A).trace := by simp [Matrix.mul_assoc]
        _ = (A * (A * B * B)).trace := Matrix.trace_mul_comm (A * B * B) A
        _ = (A * (A * (B * B))).trace := by simp [Matrix.mul_assoc]
    have hc2 : (B * (A * (A * B))).trace = (A * (A * (B * B))).trace := by
      calc
        (B * (A * (A * B))).trace = (B * (A * A * B)).trace := by simp [Matrix.mul_assoc]
        _ = ((A * A * B) * B).trace := Matrix.trace_mul_comm B (A * A * B)
        _ = (A * (A * (B * B))).trace := by simp [Matrix.mul_assoc]
    have hc3 : (B * (A * (B * A))).trace = (A * (B * (A * B))).trace := by
      calc
        (B * (A * (B * A))).trace = ((B * A * B) * A).trace := by simp [Matrix.mul_assoc]
        _ = (A * (B * A * B)).trace := Matrix.trace_mul_comm (B * A * B) A
        _ = (A * (B * (A * B))).trace := by simp [Matrix.mul_assoc]
    rw [hc1, hc2, hc3]; ring
  rw [hX2, hY2]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]
  ring

private lemma block_trace_sq_ge {P B : Matrix n n ℂ}
    (hP : P.IsHermitian) (hP2 : P * P = P) (hB : B.IsHermitian) :
    let Q := 1 - P
    let M := P * B * Q * B * P
    2 * ((M * M).trace).re ≤ ((B * B * B * B).trace).re := by
  intro Q M
  have hPh : Pᴴ = P := hP.eq
  have hQh : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, hPh]
  have hBh : Bᴴ = B := hB.eq
  have hQ2 : Q * Q = Q := by
    show (1 - P) * (1 - P) = 1 - P
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP2]
    abel
  have hPQ : P * Q = 0 := by
    show P * (1 - P) = 0
    rw [Matrix.mul_sub, Matrix.mul_one, hP2, sub_self]
  have hQP : Q * P = 0 := by
    show (1 - P) * P = 0
    rw [Matrix.sub_mul, Matrix.one_mul, hP2, sub_self]
  let N : Matrix n n ℂ := Q * B * P * B * Q
  have hM_psd : M.PosSemidef := by
    have h1 : M = (Q * B * P)ᴴ * (Q * B * P) := by
      simp only [M, Matrix.conjTranspose_mul, hPh, hQh, hBh, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Q, hQ2]
    rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hN_psd : N.PosSemidef := by
    have h1 : N = (P * B * Q)ᴴ * (P * B * Q) := by
      simp only [N, Matrix.conjTranspose_mul, hPh, hQh, hBh, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P, hP2]
    rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have htrMN : (N * N).trace = (M * M).trace := by
    let X : Matrix n n ℂ := Q * B * P
    have hM_X : M = Xᴴ * X := by
      simp only [M, X, Matrix.conjTranspose_mul, hPh, hQh, hBh, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Q, hQ2]
    have hN_X : N = X * Xᴴ := by
      simp only [N, X, Matrix.conjTranspose_mul, hPh, hQh, hBh, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P, hP2]
    rw [hM_X, hN_X]
    calc
      (X * Xᴴ * (X * Xᴴ)).trace = (X * (Xᴴ * X * Xᴴ)).trace := by simp [Matrix.mul_assoc]
      _ = ((Xᴴ * X * Xᴴ) * X).trace := Matrix.trace_mul_comm _ _
      _ = (Xᴴ * X * (Xᴴ * X)).trace := by simp [Matrix.mul_assoc]
  -- Block decomposition of B²
  let B2 := B * B
  have hB2h : B2ᴴ = B2 := by simp [B2, Matrix.conjTranspose_mul, hBh]
  let B2PP := P * B2 * P
  let B2QQ := Q * B2 * Q
  let B2PQ := P * B2 * Q
  have hPQh : B2PQᴴ = Q * B2 * P := by
    simp [B2PQ, Matrix.conjTranspose_mul, hPh, hQh, hB2h, Matrix.mul_assoc]
  have hB2_decomp : B2 = (B2PP + B2QQ) + (B2PQ + B2PQᴴ) := by
    have h1 : P + Q = 1 := by simp [Q]
    rw [hPQh]
    calc
      B2 = (P + Q) * B2 * (P + Q) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
      _ = (B2PP + B2QQ) + (B2PQ + Q * B2 * P) := by
        simp only [B2PP, B2QQ, B2PQ, Matrix.add_mul, Matrix.mul_add]
        abel
  -- Trace of B² * B² splits orthogonally into diagonal blocks + 2 ‖B2PQ‖_F²
  have hsplit : ((B * B * B * B).trace).re =
      ((B2PP * B2PP).trace).re + ((B2QQ * B2QQ).trace).re + 2 * frobSq B2PQ := by
    have hz1 : B2PP * B2QQ = 0 := by
      calc B2PP * B2QQ = P * B2 * (P * Q) * B2 * Q := by simp [B2PP, B2QQ, Matrix.mul_assoc]
        _ = 0 := by rw [hPQ]; simp
    have hz2 : B2QQ * B2PP = 0 := by
      calc B2QQ * B2PP = Q * B2 * (Q * P) * B2 * P := by simp [B2PP, B2QQ, Matrix.mul_assoc]
        _ = 0 := by rw [hQP]; simp
    have hz3 : B2PP * B2PQᴴ = 0 := by
      rw [hPQh]
      calc B2PP * (Q * B2 * P) = P * B2 * (P * Q) * B2 * P := by simp [B2PP, Matrix.mul_assoc]
        _ = 0 := by rw [hPQ]; simp
    have hz4 : B2QQ * B2PQ = 0 := by
      calc B2QQ * B2PQ = Q * B2 * (Q * P) * B2 * Q := by simp [B2QQ, B2PQ, Matrix.mul_assoc]
        _ = 0 := by rw [hQP]; simp
    have hz5 : B2PQ * B2PQ = 0 := by
      calc B2PQ * B2PQ = P * B2 * (Q * P) * B2 * Q := by simp [B2PQ, Matrix.mul_assoc]
        _ = 0 := by rw [hQP]; simp
    have hz6 : B2PQᴴ * B2PQᴴ = 0 := by
      rw [hPQh]
      calc (Q * B2 * P) * (Q * B2 * P) = Q * B2 * (P * Q) * B2 * P := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hPQ]; simp
    have htz1 : (B2PP * B2PQ).trace = 0 := by
      calc
        (B2PP * B2PQ).trace = (P * (B2 * P * P * B2 * Q)).trace := by
          simp [B2PP, B2PQ, Matrix.mul_assoc]
        _ = ((B2 * P * P * B2 * Q) * P).trace := Matrix.trace_mul_comm _ _
        _ = (B2 * P * P * B2 * (Q * P)).trace := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hQP]; simp
    have htz2 : (B2QQ * B2PQᴴ).trace = 0 := by
      rw [hPQh]
      calc
        (B2QQ * (Q * B2 * P)).trace = (Q * (B2 * Q * Q * B2 * P)).trace := by
          simp [B2QQ, Matrix.mul_assoc]
        _ = ((B2 * Q * Q * B2 * P) * Q).trace := Matrix.trace_mul_comm _ _
        _ = (B2 * Q * Q * B2 * (P * Q)).trace := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hPQ]; simp
    have hDiagSq : ((B2PP + B2QQ) * (B2PP + B2QQ)).trace =
        (B2PP * B2PP).trace + (B2QQ * B2QQ).trace := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hz1, hz2]
      simp [Matrix.trace_add]
    have hOffSq : ((B2PQ + B2PQᴴ) * (B2PQ + B2PQᴴ)).trace = 2 * (B2PQᴴ * B2PQ).trace := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hz5, hz6,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_zero,
        Matrix.trace_mul_comm B2PQ B2PQᴴ]
      ring
    have hCross : ((B2PP + B2QQ) * (B2PQ + B2PQᴴ)).trace = 0 := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hz3, hz4,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_zero, htz1, htz2]
      ring
    have hB4_eq : B * B * B * B = B2 * B2 := by simp [B2, Matrix.mul_assoc]
    rw [hB4_eq]
    have htr : (B2 * B2).trace =
        (B2PP * B2PP).trace + (B2QQ * B2QQ).trace + 2 * (B2PQᴴ * B2PQ).trace := by
      have hexp : ∀ U V : Matrix n n ℂ, (U + V) * (U + V) = U * U + U * V + (V * U + V * V) := by
        intro U V; rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      rw [hB2_decomp, hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_mul_comm (B2PQ + B2PQᴴ) (B2PP + B2QQ), hDiagSq, hOffSq, hCross]
      ring
    rw [htr]
    unfold frobSq
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
  -- B2PP = (P B P)² + M and B2QQ = (Q B Q)² + N
  let BPP := P * B * P
  let BQQ := Q * B * Q
  have hB2PP_eq : B2PP = BPP * BPP + M := by
    have h1 : P + Q = 1 := by simp [Q]
    calc
      B2PP = P * B * 1 * B * P := by simp [B2PP, B2, Matrix.mul_assoc]
      _ = P * B * (P + Q) * B * P := by rw [h1]
      _ = P * B * P * B * P + M := by
        simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = BPP * BPP + M := by
        have : BPP * BPP = P * B * (P * P) * B * P := by simp [BPP, Matrix.mul_assoc]
        rw [this, hP2]
  have hB2QQ_eq : B2QQ = BQQ * BQQ + N := by
    have h1 : P + Q = 1 := by simp [Q]
    calc
      B2QQ = Q * B * 1 * B * Q := by simp [B2QQ, B2, Matrix.mul_assoc]
      _ = Q * B * (P + Q) * B * Q := by rw [h1]
      _ = N + Q * B * Q * B * Q := by
        simp only [N, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = BQQ * BQQ + N := by
        have : BQQ * BQQ = Q * B * (Q * Q) * B * Q := by simp [BQQ, Matrix.mul_assoc]
        rw [this, hQ2, add_comm]
  have hBPP_psd : (BPP * BPP).PosSemidef := by
    have h1 : BPPᴴ = BPP := by simp [BPP, Matrix.conjTranspose_mul, hPh, hBh, Matrix.mul_assoc]
    simpa [h1] using Matrix.posSemidef_conjTranspose_mul_self BPP
  have hBQQ_psd : (BQQ * BQQ).PosSemidef := by
    have h1 : BQQᴴ = BQQ := by simp [BQQ, Matrix.conjTranspose_mul, hQh, hBh, Matrix.mul_assoc]
    simpa [h1] using Matrix.posSemidef_conjTranspose_mul_self BQQ
  have hPP_ge : ((M * M).trace).re ≤ ((B2PP * B2PP).trace).re := by
    rw [hB2PP_eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    have h1 := re_trace_mul_posSemidef_nonneg hBPP_psd hBPP_psd
    have h2 := re_trace_mul_posSemidef_nonneg hBPP_psd hM_psd
    have h3 := re_trace_mul_posSemidef_nonneg hM_psd hBPP_psd
    linarith
  have hQQ_ge : ((N * N).trace).re ≤ ((B2QQ * B2QQ).trace).re := by
    rw [hB2QQ_eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    have h1 := re_trace_mul_posSemidef_nonneg hBQQ_psd hBQQ_psd
    have h2 := re_trace_mul_posSemidef_nonneg hBQQ_psd hN_psd
    have h3 := re_trace_mul_posSemidef_nonneg hN_psd hBQQ_psd
    linarith
  have hPQ_nn : 0 ≤ frobSq B2PQ := frobSq_nonneg B2PQ
  rw [hsplit]
  rw [htrMN] at hQQ_ge
  linarith

/-- **Theorem 2a (5-Line Shifted Quartic Bypass — Block-Split Form, `Matrix Analysis` / `C2.1`):**
Given Hermitian `A = A₊ - A₋` (`A₊ = R₊²`, `A₋ = R₋²`) supported on complementary orthogonal
projections `P, Q = 1 - P` with `0 ≤ A₋ ≤ c Q` (`c ≥ 0`), and any Hermitian `B`,
`Re tr(A⁴) - 2 c² Re tr(A₊²) ≤ ‖(A + i B)²‖_F²`. -/
theorem shifted_quartic_block_bypass {Rpos Rneg P B : Matrix n n ℂ} {c : ℝ}
    (hRpos : Rpos.IsHermitian) (hRneg : Rneg.IsHermitian)
    (hP : P.IsHermitian) (hP2 : P * P = P)
    (hPRpos : P * Rpos = Rpos)
    (hB : B.IsHermitian)
    (hAneg_le : ((c : ℂ) • (1 - P) - Rneg * Rneg).PosSemidef) :
    let Apos := Rpos * Rpos
    let Aneg := Rneg * Rneg
    let A := Apos - Aneg
    let V := A + Complex.I • B
    ((A * A * A * A).trace).re - 2 * c ^ 2 * ((Apos * Apos).trace).re ≤ frobSq (V * V) := by
  intro Apos Aneg A V
  let Q : Matrix n n ℂ := 1 - P
  have hPh : Pᴴ = P := hP.eq
  have hQh : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, hPh]
  have hRpos_h : Rposᴴ = Rpos := hRpos.eq
  have hRneg_h : Rnegᴴ = Rneg := hRneg.eq
  have hBh : Bᴴ = B := hB.eq
  have hApos_h : Aposᴴ = Apos := by simp [Apos, Matrix.conjTranspose_mul, hRpos_h]
  have hAneg_h : Anegᴴ = Aneg := by simp [Aneg, Matrix.conjTranspose_mul, hRneg_h]
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hApos_h, hAneg_h]
  have hRposP : Rpos * P = Rpos := by
    have := congrArg Matrix.conjTranspose hPRpos
    simpa [Matrix.conjTranspose_mul, hPh, hRpos_h] using this
  have hPApos : P * Apos = Apos := by simp [Apos, ← Matrix.mul_assoc, hPRpos]
  have hAposP : Apos * P = Apos := by simp [Apos, Matrix.mul_assoc, hRposP]
  rw [hermitian_complex_square_frobSq hA_herm hB]
  let M : Matrix n n ℂ := P * B * Q * B * P
  have hMh : Mᴴ = M := by
    simp [M, Matrix.conjTranspose_mul, hPh, hQh, hBh, Matrix.mul_assoc]
  have hB4 := block_trace_sq_ge hP hP2 hB
  -- Lower bound Re tr(A B A B) ≥ -2 c Re tr(Apos M)
  have hABAB : -2 * c * ((Apos * M).trace).re ≤ ((A * B * A * B).trace).re := by
    have hexp : (A * B * A * B).trace =
        (Apos * B * Apos * B).trace + (Aneg * B * Aneg * B).trace -
          2 * (Apos * B * Aneg * B).trace := by
      simp only [A, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
      have hcross : (Aneg * (B * (Apos * B))).trace = (Apos * (B * (Aneg * B))).trace := by
        calc
          (Aneg * (B * (Apos * B))).trace = ((Aneg * B) * (Apos * B)).trace := by
            simp [Matrix.mul_assoc]
          _ = ((Apos * B) * (Aneg * B)).trace := Matrix.trace_mul_comm _ _
          _ = (Apos * (B * (Aneg * B))).trace := by simp [Matrix.mul_assoc]
      rw [hcross]; ring
    have hpos_nn : 0 ≤ ((Apos * B * Apos * B).trace).re := by
      have h1 : (Apos * B * Apos * B).trace =
          ((Rpos * B * Rpos)ᴴ * (Rpos * B * Rpos)).trace := by
        simp only [Matrix.conjTranspose_mul, hRpos_h, hBh, Apos]
        calc
          (Rpos * Rpos * B * (Rpos * Rpos) * B).trace =
              (Rpos * (Rpos * B * Rpos * Rpos * B)).trace := by simp [Matrix.mul_assoc]
          _ = ((Rpos * B * Rpos * Rpos * B) * Rpos).trace := Matrix.trace_mul_comm _ _
          _ = (Rpos * (B * Rpos) * (Rpos * B * Rpos)).trace := by simp [Matrix.mul_assoc]
      rw [h1]; exact frobSq_nonneg (Rpos * B * Rpos)
    have hneg_nn : 0 ≤ ((Aneg * B * Aneg * B).trace).re := by
      have h1 : (Aneg * B * Aneg * B).trace =
          ((Rneg * B * Rneg)ᴴ * (Rneg * B * Rneg)).trace := by
        simp only [Matrix.conjTranspose_mul, hRneg_h, hBh, Aneg]
        calc
          (Rneg * Rneg * B * (Rneg * Rneg) * B).trace =
              (Rneg * (Rneg * B * Rneg * Rneg * B)).trace := by simp [Matrix.mul_assoc]
          _ = ((Rneg * B * Rneg * Rneg * B) * Rneg).trace := Matrix.trace_mul_comm _ _
          _ = (Rneg * (B * Rneg) * (Rneg * B * Rneg)).trace := by simp [Matrix.mul_assoc]
      rw [h1]; exact frobSq_nonneg (Rneg * B * Rneg)
    have hcross_le : ((Apos * B * Aneg * B).trace).re ≤ c * ((Apos * M).trace).re := by
      let W : Matrix n n ℂ := Rpos * B
      have hgap : (c : ℂ) * (Apos * M).trace - (Apos * B * Aneg * B).trace =
          (Wᴴ * W * ((c : ℂ) • Q - Aneg)).trace := by
        have hW : Wᴴ * W = B * Apos * B := by
          simp [W, Apos, Matrix.conjTranspose_mul, hRpos_h, hBh, Matrix.mul_assoc]
        have h1 : (Apos * M).trace = (B * Apos * B * Q).trace := by
          calc
            (Apos * M).trace = ((Apos * P) * B * Q * B * P).trace := by
              simp [M, Matrix.mul_assoc]
            _ = ((Apos * B * Q * B) * P).trace := by rw [hAposP]
            _ = (P * (Apos * B * Q * B)).trace := Matrix.trace_mul_comm _ P
            _ = ((P * Apos) * B * Q * B).trace := by simp [Matrix.mul_assoc]
            _ = ((Apos * B * Q) * B).trace := by rw [hPApos]
            _ = (B * (Apos * B * Q)).trace := Matrix.trace_mul_comm _ B
            _ = (B * Apos * B * Q).trace := by simp [Matrix.mul_assoc]
        have h2 : (Apos * B * Aneg * B).trace = (B * Apos * B * Aneg).trace := by
          calc
            (Apos * B * Aneg * B).trace = ((Apos * B * Aneg) * B).trace := rfl
            _ = (B * (Apos * B * Aneg)).trace := Matrix.trace_mul_comm _ B
            _ = (B * Apos * B * Aneg).trace := by simp [Matrix.mul_assoc]
        calc
          (c : ℂ) * (Apos * M).trace - (Apos * B * Aneg * B).trace =
              (c : ℂ) * (B * Apos * B * Q).trace - (B * Apos * B * Aneg).trace := by rw [h1, h2]
          _ = ((c : ℂ) • (B * Apos * B * Q) - B * Apos * B * Aneg).trace := by
            rw [Matrix.trace_sub, Matrix.trace_smul]; rfl
          _ = (Wᴴ * W * ((c : ℂ) • Q - Aneg)).trace := by
            rw [hW]; congr 1
            exact (by rw [Matrix.mul_sub, Matrix.mul_smul] :
              B * Apos * B * ((c : ℂ) • Q - Aneg) =
                (c : ℂ) • (B * Apos * B * Q) - B * Apos * B * Aneg).symm
      have hnn := re_trace_mul_posSemidef_nonneg
        (Matrix.posSemidef_conjTranspose_mul_self W) hAneg_le
      have hre := congrArg Complex.re hgap
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      linarith
    rw [hexp]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    linarith
  -- Complete the square 2 ‖M - c A₊‖_F² ≥ 0
  have hsq : 0 ≤ 2 * frobSq (M - (c : ℂ) • Apos) := by
    have := frobSq_nonneg (M - (c : ℂ) • Apos)
    linarith
  have hsq_exp : frobSq (M - (c : ℂ) • Apos) =
      ((M * M).trace).re - 2 * c * ((Apos * M).trace).re + c ^ 2 * ((Apos * Apos).trace).re := by
    unfold frobSq
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hMh, hApos_h]
    simp only [Complex.star_def, Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_mul_comm M Apos, smul_eq_mul, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hsq_exp] at hsq
  linarith

/-- **Theorem 2b (Coordinate-Free Shifted Quartic Spectral Bypass, `Matrix Analysis` / `C2.1`):**
For ANY Hermitian `A, B : Matrix n n ℂ` and `c : ℝ` with `A + c • 1 ≥ 0`,
`∑ i, (λ_i(A))⁴ - 2 c² ∑ i, (max (λ_i(A)) 0)² ≤ ‖(A + i B)²‖_F²`. -/
theorem shifted_quartic_spectral_bypass {A B : Matrix n n ℂ} {c : ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAc : (A + (c : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) :
    let ev := hA.eigenvalues
    let V := A + Complex.I • B
    (∑ i : n, ev i ^ 4) - 2 * c ^ 2 * (∑ i : n, (max (ev i) 0) ^ 2) ≤ frobSq (V * V) := by
  intro ev V
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUUh : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (ev i : ℂ))
  have hspec : A = U * D * Uᴴ := by
    simpa [U, D, ev, Matrix.star_eq_conjTranspose, Function.comp_def] using hA.spectral_theorem
  have hD_eq : Uᴴ * A * U = D := by
    rw [hspec]
    calc
      Uᴴ * (U * D * Uᴴ) * U = (Uᴴ * U) * D * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = D := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
  let B' : Matrix n n ℂ := Uᴴ * B * U
  have hB' : B'.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [B', Matrix.conjTranspose_mul, hB.eq, Matrix.mul_assoc]
  have hev_ge : ∀ i : n, 0 ≤ ev i + c := by
    have hDc : (D + (c : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
      have h1 : Uᴴ * (A + (c : ℂ) • 1) * U = D + (c : ℂ) • 1 := by
        rw [Matrix.mul_add, Matrix.add_mul, hD_eq, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hU_mul]
      rw [← h1]
      exact hAc.conjTranspose_mul_mul_same U
    intro i
    have hdiag := posSemidef_quad_re_nonneg hDc (Pi.single i 1)
    have hval : (star (Pi.single i (1 : ℂ)) ⬝ᵥ ((D + (c : ℂ) • 1) *ᵥ Pi.single i 1)).re =
        ev i + c := by
      simp [D, dotProduct, Pi.single_apply]
    linarith
  let Rpos : Matrix n n ℂ := Matrix.diagonal (fun i => (Real.sqrt (max (ev i) 0) : ℂ))
  let Rneg : Matrix n n ℂ := Matrix.diagonal (fun i => (Real.sqrt (max (-ev i) 0) : ℂ))
  let P : Matrix n n ℂ := Matrix.diagonal (fun i => if 0 < ev i then (1 : ℂ) else 0)
  have hRpos : Rpos.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]; congr 1
  have hRneg : Rneg.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]; congr 1
  have hP : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]; congr 1; ext i
    by_cases h : 0 < ev i <;> simp [h]
  have hP2 : P * P = P := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
    by_cases h : 0 < ev i <;> simp [h]
  have hPRpos : P * Rpos = Rpos := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
    by_cases h : 0 < ev i
    · simp [h]
    · have hle : ev i ≤ 0 := not_lt.mp h
      simp [h, max_eq_right hle]
  have hApos_diag : Rpos * Rpos = Matrix.diagonal (fun i => ((max (ev i) 0 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
    exact_mod_cast Real.mul_self_sqrt (le_max_right _ _)
  have hAneg_diag : Rneg * Rneg = Matrix.diagonal (fun i => ((max (-ev i) 0 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
    exact_mod_cast Real.mul_self_sqrt (le_max_right _ _)
  have hD_split : Rpos * Rpos - Rneg * Rneg = D := by
    rw [hApos_diag, hAneg_diag]
    ext i j; simp only [D, Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      norm_cast
      rcases le_total (ev i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · simp [hij]
  have hAneg_le : ((c : ℂ) • (1 - P) - Rneg * Rneg).PosSemidef := by
    have heq : (c : ℂ) • (1 - P) - Rneg * Rneg =
        Matrix.diagonal (fun i => ((if 0 < ev i then (0 : ℝ) else c + ev i) : ℂ)) := by
      rw [hAneg_diag]
      ext i j; simp only [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        by_cases h : 0 < ev i
        · simp [h, max_eq_right (show -ev i ≤ 0 by linarith)]
        · have hle : ev i ≤ 0 := not_lt.mp h
          simp only [h, ↓reduceIte, sub_zero, mul_one, max_eq_left (show 0 ≤ -ev i by linarith)]
          push_cast; ring
      · simp [hij]
    rw [heq]
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases h : 0 < ev i
    · simp [h]
    · simp only [h, ↓reduceIte, Pi.zero_apply]
      exact Complex.le_def.mpr ⟨by simpa using (by linarith [hev_ge i] : (0 : ℝ) ≤ c + ev i), by simp⟩
  have hblock := shifted_quartic_block_bypass hRpos hRneg hP hP2 hPRpos hB' hAneg_le
  have hfrob_eq : frobSq ((D + Complex.I • B') * (D + Complex.I • B')) = frobSq (V * V) := by
    have hV' : D + Complex.I • B' = Uᴴ * V * U := by
      simp [V, B', hD_eq, Matrix.mul_add, Matrix.add_mul]
    have hV'2 : (D + Complex.I • B') * (D + Complex.I • B') = Uᴴ * (V * V) * U := by
      rw [hV']
      calc
        Uᴴ * V * U * (Uᴴ * V * U) = Uᴴ * V * (U * Uᴴ) * V * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (V * V) * U := by rw [hUUh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    let M2 := V * V
    change frobSq ((D + Complex.I • B') * (D + Complex.I • B')) = frobSq M2
    rw [hV'2]
    unfold frobSq
    have hconj : (Uᴴ * M2 * U)ᴴ = Uᴴ * M2ᴴ * U := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hconj]
    have hprod : (Uᴴ * M2ᴴ * U) * (Uᴴ * M2 * U) = Uᴴ * (M2ᴴ * M2) * U := by
      calc
        Uᴴ * M2ᴴ * U * (Uᴴ * M2 * U) = Uᴴ * M2ᴴ * (U * Uᴴ) * M2 * U := by
          simp only [Matrix.mul_assoc]
        _ = Uᴴ * (M2ᴴ * M2) * U := by rw [hUUh, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod]
    have htr : (Uᴴ * (M2ᴴ * M2) * U).trace = (M2ᴴ * M2).trace := by
      rw [Matrix.trace_mul_comm _ U, ← Matrix.mul_assoc, hUUh, Matrix.one_mul]
    rw [htr]
  have htrD4 : (((D * D * D * D).trace).re) = ∑ i : n, ev i ^ 4 := by
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ((ev i : ℂ) * ev i * ev i * ev i).re = ev i ^ 4 := by norm_cast; ring
    simpa [mul_assoc] using this
  have htrApos2 : (((Rpos * Rpos) * (Rpos * Rpos)).trace).re =
      ∑ i : n, (max (ev i) 0) ^ 2 := by
    rw [hApos_diag]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_cast; ring
  have hblock' : ((D * D * D * D).trace).re -
      2 * c ^ 2 * (((Rpos * Rpos) * (Rpos * Rpos)).trace).re ≤
      frobSq ((D + Complex.I • B') * (D + Complex.I • B')) := by
    simpa only [hD_split] using hblock
  rw [htrD4, htrApos2, hfrob_eq] at hblock'
  exact hblock'

/-- Exact sharpness witness for Theorem 2 at `c = 1/2`, `A = diag(3, -1/2)`, `B = [[0, √(3/2)], [√(3/2), 0]]`:
`‖(A + i B)²‖_F² = 3⁴ + (-1/2)⁴ - 2(1/2)² 3² = 1225/16` (exact saturation, zero slack). -/
theorem shifted_quartic_sharpness_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![3, 0; 0, -(1 / 2 : ℂ)]
    let s : ℝ := Real.sqrt (3 / 2)
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, (s : ℂ); (s : ℂ), 0]
    let V := A + Complex.I • B
    frobSq (V * V) = (3 : ℝ) ^ 4 + (-(1 / 2 : ℝ)) ^ 4 - 2 * (1 / 2 : ℝ) ^ 2 * (3 : ℝ) ^ 2 := by
  intro A s B V
  have hs2 : s * s = 3 / 2 := Real.mul_self_sqrt (by norm_num)
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  rw [hermitian_complex_square_frobSq hA hB]
  have hA4 : ((A * A * A * A).trace).re = (3 : ℝ) ^ 4 + (-(1 / 2 : ℝ)) ^ 4 := by
    simp [A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hB4 : ((B * B * B * B).trace).re = 2 * (3 / 2 : ℝ) ^ 2 := by
    simp only [B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
    have hc : ((s : ℂ) * s * s * s + s * s * s * s).re = 2 * (s * s) * (s * s) := by
      norm_cast; ring
    rw [hc, hs2]; norm_num
  have hABAB : ((A * B * A * B).trace).re = 2 * (3 : ℝ) * (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) := by
    simp only [A, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
    have hc : ((3 : ℂ) * s * -(1 / 2 : ℂ) * s + -(1 / 2 : ℂ) * s * 3 * s).re =
        -(3 : ℝ) * (s * s) := by
      have : ((3 : ℂ) * s * -(1 / 2 : ℂ) * s + -(1 / 2 : ℂ) * s * 3 * s) =
          ((-(3 : ℝ) * (s * s) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hc, hs2]; norm_num
  rw [hA4, hB4, hABAB]; norm_num

end ShiftedQuarticBypass

/-! ## Non-Vacuity Witness -/

example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![3, 0; 0, -(1 / 2 : ℂ)]
    let s : ℝ := Real.sqrt (3 / 2)
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, (s : ℂ); (s : ℂ), 0]
    let V := A + Complex.I • B
    frobSq (V * V) = (1225 / 16 : ℝ) := by
  have h := shifted_quartic_sharpness_witness
  dsimp only at h ⊢
  linarith

end MatrixInequalities
