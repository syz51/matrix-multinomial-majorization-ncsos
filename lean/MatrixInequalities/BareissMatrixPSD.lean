import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import MatrixInequalities.SexticUnsplitNCSOS

/-!
# Spectral Jordan Decomposition & Fraction-Free Integer Bareiss Matrix-Gram PSD Engine 

Shared zero-`sorry`, zero-warning Lean 4 foundation for (`Matrix Analysis`, `matrix-inequalities`):

1. `hermitian_jordan_split`: Exact spectral Jordan decomposition `B = P - M` with `P, M ≥ 0`
   and `P * M = M * P = 0` for every finite-dimensional Hermitian matrix `B : Matrix n n ℂ`.
2. `bareissPosDef_gram_nonneg`: Fraction-free integer Bareiss Schur-complement soundness theorem
   certifying `0 ≤ ∑_{i, j} X_{i, j} Re tr(M_iᴴ * M_j)` for any symmetric integer matrix `X`
   passing `bareissPosDef 1 d X = true` and any complex matrices `M_i : Matrix n n ℂ`.
-/

open scoped Matrix BigOperators ComplexOrder

namespace MatrixInequalities

/-! ## Section 1: Frobenius Real Inner Product & Spectral Jordan Decomposition -/

section JordanAndFrob

variable {n : Type*} [Fintype n]

/-- Real part of Frobenius inner product `Re tr(Mᴴ * N)`. -/
noncomputable def reTrMul (M N : Matrix n n ℂ) : ℝ :=
  (Matrix.trace (Mᴴ * N)).re

lemma reTrMul_self (M : Matrix n n ℂ) : reTrMul M M = frobSq M := rfl

lemma reTrMul_symm (M N : Matrix n n ℂ) : reTrMul M N = reTrMul N M := by
  unfold reTrMul
  rw [← re_trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma reTrMul_zero_left (N : Matrix n n ℂ) : reTrMul (0 : Matrix n n ℂ) N = 0 := by
  simp [reTrMul]

lemma reTrMul_zero_right (M : Matrix n n ℂ) : reTrMul M (0 : Matrix n n ℂ) = 0 := by
  simp [reTrMul]

lemma reTrMul_add_left (M₁ M₂ N : Matrix n n ℂ) :
    reTrMul (M₁ + M₂) N = reTrMul M₁ N + reTrMul M₂ N := by
  simp [reTrMul, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

lemma reTrMul_add_right (M N₁ N₂ : Matrix n n ℂ) :
    reTrMul M (N₁ + N₂) = reTrMul M N₁ + reTrMul M N₂ := by
  simp [reTrMul, Matrix.mul_add, Matrix.trace_add]

lemma reTrMul_smul_real_left (c : ℝ) (M N : Matrix n n ℂ) :
    reTrMul ((c : ℂ) • M) N = c * reTrMul M N := by
  simp [reTrMul, Matrix.conjTranspose_smul, Matrix.trace_smul]

lemma reTrMul_smul_real_right (c : ℝ) (M N : Matrix n n ℂ) :
    reTrMul M ((c : ℂ) • N) = c * reTrMul M N := by
  simp [reTrMul, Matrix.trace_smul]

lemma frobSq_herm_add_I {X Y : Matrix n n ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    frobSq (X + Complex.I • Y) = frobSq X + frobSq Y := by
  unfold frobSq
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX, hY]
  have hstar : star Complex.I = -Complex.I := by simp
  rw [hstar, neg_smul]
  have hexp : (X + -(Complex.I • Y)) * (X + Complex.I • Y) =
      X * X + Y * Y + Complex.I • (X * Y - Y * X) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_mul_comm X Y, sub_self, smul_zero, add_zero, Complex.add_re]

/-- **Spectral Jordan Decomposition :**
Every Hermitian matrix `B : Matrix n n ℂ` splits as `B = P - M` with `P, M ≥ 0` and
`P * M = M * P = 0`. -/
theorem hermitian_jordan_split [DecidableEq n] {B : Matrix n n ℂ} (hB : B.IsHermitian) :
    ∃ P M : Matrix n n ℂ, P.PosSemidef ∧ M.PosSemidef ∧ P - M = B ∧ P * M = 0 ∧ M * P = 0 := by
  let U := hB.eigenvectorUnitary
  let ev := hB.eigenvalues
  let dp : n → ℂ := fun i => ((max (ev i) 0 : ℝ) : ℂ)
  let dm : n → ℂ := fun i => ((max (-ev i) 0 : ℝ) : ℂ)
  let P := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U (Matrix.diagonal dp)
  let M := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U (Matrix.diagonal dm)
  refine ⟨P, M, ?_, ?_, ?_, ?_, ?_⟩
  · have hdp : (Matrix.diagonal dp).PosSemidef := by
      apply Matrix.PosSemidef.diagonal
      intro i
      change (0 : ℂ) ≤ ((max (ev i) 0 : ℝ) : ℂ)
      exact_mod_cast le_max_right (ev i) 0
    simpa [P, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hdp.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  · have hdm : (Matrix.diagonal dm).PosSemidef := by
      apply Matrix.PosSemidef.diagonal
      intro i
      change (0 : ℂ) ≤ ((max (-ev i) 0 : ℝ) : ℂ)
      exact_mod_cast le_max_right (-ev i) 0
    simpa [M, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hdm.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  · dsimp only [P, M]
    rw [← map_sub]
    have hdiff : Matrix.diagonal dp - Matrix.diagonal dm = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, dp, dm, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal]
        have hr : max (ev i) 0 - max (-ev i) 0 = ev i := by
          rcases le_total (ev i) 0 with h | h
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        exact_mod_cast hr
      · simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij]
    rw [hdiff, ← hB.spectral_theorem]
  · dsimp only [P, M]
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have hzero : (fun i => dp i * dm i) = (fun _ => (0 : ℂ)) := by
      ext i
      simp only [dp, dm]
      rcases le_total (ev i) 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_right (show -ev i ≤ 0 by linarith)]; simp
    rw [hzero]; simp
  · dsimp only [P, M]
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have hzero : (fun i => dm i * dp i) = (fun _ => (0 : ℂ)) := by
      ext i
      simp only [dp, dm]
      rcases le_total (ev i) 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_right (show -ev i ≤ 0 by linarith)]; simp
    rw [hzero]; simp

end JordanAndFrob

/-! ## Section 2: Fraction-Free Integer Bareiss Schur-Complement PSD Soundness -/

section BareissPSD

/-- Integer linear combination `∑ c_k • M_k`. -/
def matLinCombInt {n : Type*} [Fintype n] : List ℤ → List (Matrix n n ℂ) → Matrix n n ℂ
  | [], _ => 0
  | _, [] => 0
  | c :: cs, M :: Ms => (c : ℂ) • M + matLinCombInt cs Ms

/-- Matrix Frobenius Gram quadratic form `∑_{i, j} X_{i, j} Re tr(M_iᴴ * M_j)`. -/
noncomputable def gramFormAux {n : Type*} [Fintype n]
    (Ms : List (Matrix n n ℂ)) : List (List ℤ) → List (Matrix n n ℂ) → ℝ
  | [], _ => 0
  | _, [] => 0
  | row :: rows, M :: Ms' => reTrMul M (matLinCombInt row Ms) + gramFormAux Ms rows Ms'

noncomputable def gramForm {n : Type*} [Fintype n]
    (X : List (List ℤ)) (Ms : List (Matrix n n ℂ)) : ℝ :=
  gramFormAux Ms X Ms

/-- Checked Bareiss row reduction: verifies exact divisibility `(a * c_ij - b_i * b_j) % prev == 0`
and symmetry `row_i[0] == b_i`. -/
def bareissRowCheck (prev a bi : ℤ) : List ℤ → List ℤ → Option (List ℤ)
  | [], [] => some []
  | bj :: bs, cij :: cs =>
    let num := a * cij - bi * bj
    if num % prev == 0 then
      match bareissRowCheck prev a bi bs cs with
      | none => none
      | some rest => some ((num / prev) :: rest)
    else none
  | _, _ => none

def bareissRowsCheck (prev a : ℤ) (b : List ℤ) : List ℤ → List (List ℤ) → Option (List (List ℤ))
  | [], [] => some []
  | bi :: bis, (c0 :: rest) :: rows =>
    if c0 == bi then
      match bareissRowCheck prev a bi b rest, bareissRowsCheck prev a b bis rows with
      | some r', some rs' => some (r' :: rs')
      | _, _ => none
    else none
  | _, _ => none

def bareissStep (prev : ℤ) : List (List ℤ) → Option (ℤ × List (List ℤ))
  | [] => some (prev, [])
  | (a :: b) :: rows =>
    if decide (0 < prev) && decide (0 < a) then
      match bareissRowsCheck prev a b b rows with
      | none => none
      | some m' => some (a, m')
    else none
  | [] :: _ => none

def bareissPosDef (prev : ℤ) : ℕ → List (List ℤ) → Bool
  | 0, [] => true
  | 0, _ => false
  | _, [] => true
  | k + 1, m =>
    match bareissStep prev m with
    | none => false
    | some (a, m') => bareissPosDef a k m'

private lemma bareissRowCheck_spec {n : Type*} [Fintype n]
    {prev a bi : ℤ} {b rest r' : List ℤ} {M : Matrix n n ℂ} {Mt : List (Matrix n n ℂ)}
    (h : bareissRowCheck prev a bi b rest = some r') :
    (a : ℝ) * reTrMul M (matLinCombInt rest Mt) -
      (bi : ℝ) * reTrMul M (matLinCombInt b Mt) =
      (prev : ℝ) * reTrMul M (matLinCombInt r' Mt) := by
  induction b generalizing rest r' Mt with
  | nil =>
    cases rest with
    | nil =>
      simp only [bareissRowCheck, Option.some.injEq] at h
      subst h; simp [matLinCombInt, reTrMul_zero_right]
    | cons _ _ => simp [bareissRowCheck] at h
  | cons bj bs ih =>
    cases rest with
    | nil => simp [bareissRowCheck] at h
    | cons cij cs =>
      simp only [bareissRowCheck] at h
      split at h
      · rename_i hmod
        cases hrec : bareissRowCheck prev a bi bs cs with
        | none => simp [hrec] at h
        | some rest' =>
          simp only [hrec, Option.some.injEq] at h
          subst h
          cases Mt with
          | nil => simp [matLinCombInt, reTrMul_zero_right]
          | cons N Ns =>
            have hdiv : prev * ((a * cij - bi * bj) / prev) = a * cij - bi * bj := by
              have hm : (a * cij - bi * bj) % prev = 0 := by simpa using hmod
              have hq := Int.mul_ediv_add_emod (a * cij - bi * bj) prev
              omega
            have hdivR : (prev : ℝ) * (((a * cij - bi * bj) / prev : ℤ) : ℝ) =
                (a : ℝ) * (cij : ℝ) - (bi : ℝ) * (bj : ℝ) := by exact_mod_cast hdiv
            have ih' := ih (Mt := Ns) hrec
            simp only [matLinCombInt, reTrMul_add_right]
            have h1 : reTrMul M ((cij : ℂ) • N) = (cij : ℝ) * reTrMul M N := by
              simpa using reTrMul_smul_real_right (cij : ℝ) M N
            have h2 : reTrMul M ((bj : ℂ) • N) = (bj : ℝ) * reTrMul M N := by
              simpa using reTrMul_smul_real_right (bj : ℝ) M N
            have h3 : reTrMul M ((((a * cij - bi * bj) / prev : ℤ) : ℂ) • N) =
                (((a * cij - bi * bj) / prev : ℤ) : ℝ) * reTrMul M N := by
              simpa using reTrMul_smul_real_right (((a * cij - bi * bj) / prev : ℤ) : ℝ) M N
            rw [h1, h2, h3]
            linear_combination ih' - hdivR * reTrMul M N
      · simp at h

private lemma bareissRowsCheck_spec {n : Type*} [Fintype n]
    {prev a : ℤ} {b bis : List ℤ} {rows m' : List (List ℤ)}
    {M0 : Matrix n n ℂ} {Mt Ms' : List (Matrix n n ℂ)}
    (h : bareissRowsCheck prev a b bis rows = some m') :
    (a : ℝ) * gramFormAux (M0 :: Mt) rows Ms' -
      (a : ℝ) * reTrMul (matLinCombInt bis Ms') M0 -
      reTrMul (matLinCombInt bis Ms') (matLinCombInt b Mt) =
      (prev : ℝ) * gramFormAux Mt m' Ms' := by
  induction bis generalizing rows m' Ms' with
  | nil =>
    cases rows with
    | nil =>
      simp only [bareissRowsCheck, Option.some.injEq] at h
      subst h; simp [gramFormAux, matLinCombInt, reTrMul_zero_left]
    | cons _ _ => simp [bareissRowsCheck] at h
  | cons bi bis ih =>
    cases rows with
    | nil => simp [bareissRowsCheck] at h
    | cons row rows =>
      cases row with
      | nil => simp [bareissRowsCheck] at h
      | cons c0 rest =>
        simp only [bareissRowsCheck] at h
        split at h
        · rename_i hc0
          have hc0_eq : c0 = bi := by simpa using hc0
          subst hc0_eq
          cases hr1 : bareissRowCheck prev a c0 b rest with
          | none => simp [hr1] at h
          | some r' =>
            cases hr2 : bareissRowsCheck prev a b bis rows with
            | none => simp [hr1, hr2] at h
            | some rs' =>
              simp only [hr1, hr2, Option.some.injEq] at h
              subst h
              cases Ms' with
              | nil => simp [gramFormAux, matLinCombInt, reTrMul_zero_left]
              | cons M Ms'' =>
                have hrow := bareissRowCheck_spec (M := M) (Mt := Mt) hr1
                have ih' := ih (Ms' := Ms'') hr2
                simp only [gramFormAux, matLinCombInt, reTrMul_add_left, reTrMul_add_right]
                have hm1 : reTrMul M ((c0 : ℂ) • M0) = (c0 : ℝ) * reTrMul M M0 := by
                  simpa using reTrMul_smul_real_right (c0 : ℝ) M M0
                have hm2 : reTrMul ((c0 : ℂ) • M) M0 = (c0 : ℝ) * reTrMul M M0 := by
                  simpa using reTrMul_smul_real_left (c0 : ℝ) M M0
                have hm3 : reTrMul ((c0 : ℂ) • M) (matLinCombInt b Mt) =
                    (c0 : ℝ) * reTrMul M (matLinCombInt b Mt) := by
                  simpa using reTrMul_smul_real_left (c0 : ℝ) M (matLinCombInt b Mt)
                rw [hm1, hm2, hm3]
                linarith
        · simp at h

/-- **Bareiss Schur-Complement PSD Soundness Theorem :**
If `bareissPosDef prev k X = true` with `0 < prev`, then `0 ≤ gramForm X Ms` for EVERY list of
complex matrices `Ms : List (Matrix n n ℂ)` of any dimension `n`. -/
theorem bareissPosDef_gram_nonneg {n : Type*} [Fintype n] :
    ∀ (k : ℕ) (prev : ℤ) (X : List (List ℤ)) (Ms : List (Matrix n n ℂ)),
    0 < prev → bareissPosDef prev k X = true → 0 ≤ gramForm X Ms
  | 0, prev, X, Ms, _, h => by
    cases X with
    | nil => simp [gramForm, gramFormAux]
    | cons _ _ => simp [bareissPosDef] at h
  | k + 1, prev, X, Ms, hprev, h => by
    cases X with
    | nil => simp [gramForm, gramFormAux]
    | cons row rows =>
      cases row with
      | nil => simp [bareissPosDef, bareissStep] at h
      | cons a b =>
        simp only [bareissPosDef, bareissStep] at h
        by_cases hpos : (decide (0 < prev) && decide (0 < a)) = true
        · simp only [hpos, ↓reduceIte] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
          have ha_pos : 0 < a := hpos.2
          cases hchk : bareissRowsCheck prev a b b rows with
          | none => simp [hchk] at h
          | some m' =>
            simp only [hchk] at h
            cases Ms with
            | nil => simp [gramForm, gramFormAux]
            | cons M0 Mt =>
              have hsub : 0 ≤ gramForm m' Mt :=
                bareissPosDef_gram_nonneg k a m' Mt ha_pos h
              have hspec := bareissRowsCheck_spec (M0 := M0) (Mt := Mt) (Ms' := Mt) hchk
              have hform : (a : ℝ) * gramForm ((a :: b) :: rows) (M0 :: Mt) =
                  frobSq ((a : ℂ) • M0 + matLinCombInt b Mt) + (prev : ℝ) * gramForm m' Mt := by
                have hfrob : frobSq ((a : ℂ) • M0 + matLinCombInt b Mt) =
                    (a : ℝ) * (a : ℝ) * reTrMul M0 M0 +
                    2 * (a : ℝ) * reTrMul M0 (matLinCombInt b Mt) +
                    reTrMul (matLinCombInt b Mt) (matLinCombInt b Mt) := by
                  rw [← reTrMul_self, reTrMul_add_left, reTrMul_add_right, reTrMul_add_right]
                  have h1 : reTrMul ((a : ℂ) • M0) ((a : ℂ) • M0) =
                      (a : ℝ) * (a : ℝ) * reTrMul M0 M0 := by
                    rw [show ((a : ℂ) • M0) = (((a : ℝ) : ℂ) • M0) by simp,
                      reTrMul_smul_real_left, reTrMul_smul_real_right]; ring
                  have h2 : reTrMul ((a : ℂ) • M0) (matLinCombInt b Mt) =
                      (a : ℝ) * reTrMul M0 (matLinCombInt b Mt) := by
                    simpa using reTrMul_smul_real_left (a : ℝ) M0 (matLinCombInt b Mt)
                  have h3 : reTrMul (matLinCombInt b Mt) ((a : ℂ) • M0) =
                      (a : ℝ) * reTrMul M0 (matLinCombInt b Mt) := by
                    rw [reTrMul_symm]; exact h2
                  rw [h1, h2, h3]; ring
                simp only [gramForm, gramFormAux, matLinCombInt, reTrMul_add_right] at hspec ⊢
                have h0 : reTrMul M0 ((a : ℂ) • M0) = (a : ℝ) * reTrMul M0 M0 := by
                  simpa using reTrMul_smul_real_right (a : ℝ) M0 M0
                have hsym : reTrMul (matLinCombInt b Mt) M0 = reTrMul M0 (matLinCombInt b Mt) :=
                  reTrMul_symm _ _
                rw [h0, hfrob]
                rw [hsym] at hspec
                linear_combination hspec
              have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
              have hpR : (0 : ℝ) < (prev : ℝ) := by exact_mod_cast hprev
              have hnn : 0 ≤ (a : ℝ) * gramForm ((a :: b) :: rows) (M0 :: Mt) := by
                rw [hform]
                exact add_nonneg (frobSq_nonneg _) (mul_nonneg (le_of_lt hpR) hsub)
              exact nonneg_of_mul_nonneg_right hnn haR
        · simp [hpos] at h

end BareissPSD

/-! ## Section 3: Non-Vacuity Witnesses -/

example : ∃ P M : Matrix (Fin 2) (Fin 2) ℂ,
    P.PosSemidef ∧ M.PosSemidef ∧ P - M = !![(1 : ℂ), 0; 0, -1] ∧ P * M = 0 ∧ M * P = 0 := by
  have hB : (!![(1 : ℂ), 0; 0, -1]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  exact hermitian_jordan_split hB

example : 0 ≤ gramForm [[(2 : ℤ), -1], [-1, 2]]
    [(1 : Matrix (Fin 2) (Fin 2) ℂ), !![(0 : ℂ), 1; 1, 0]] :=
  bareissPosDef_gram_nonneg 2 1 _ _ (by norm_num) (by decide)

end MatrixInequalities
