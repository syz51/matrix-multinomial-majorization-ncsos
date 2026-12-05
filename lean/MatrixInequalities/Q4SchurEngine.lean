import MatrixInequalities.NCSOSWordAlgebra

/-!
# Exact `ℤ[t]/(3 t⁴ + t² - 1)` Arithmetic & Rank-Revealing Schur-PSD Engine 

Shared exact-algebraic `ℚ(t)` (`3 t⁴ + t² - 1 = 0`) Gram-PSD and `Sym3` orbit-collection
engine supporting the exact all-`n` `c₃* = (73 - 13√13)/54` closure in `SexticJordanExactC3Star`.
-/

open scoped Matrix BigOperators ComplexOrder

namespace MatrixInequalities

structure Q4Int where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  deriving DecidableEq, Repr

namespace Q4Int

def zero : Q4Int := ⟨0, 0, 0, 0⟩
def ofInt (k : ℤ) : Q4Int := ⟨k, 0, 0, 0⟩
def add (a b : Q4Int) : Q4Int := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩
def sub (a b : Q4Int) : Q4Int := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩
def smul (k : ℤ) (a : Q4Int) : Q4Int := ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3⟩
def isZero (a : Q4Int) : Bool := a.c0 == 0 && a.c1 == 0 && a.c2 == 0 && a.c3 == 0
def divExact? (g : ℤ) (a : Q4Int) : Option Q4Int :=
  if decide (0 < g) && a.c0 % g == 0 && a.c1 % g == 0 && a.c2 % g == 0 && a.c3 % g == 0 then
    some ⟨a.c0 / g, a.c1 / g, a.c2 / g, a.c3 / g⟩
  else none

def mul9 (a b : Q4Int) : Q4Int :=
  let p0 := a.c0 * b.c0
  let p1 := a.c0 * b.c1 + a.c1 * b.c0
  let p2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let p3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let p4 := a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1
  let p5 := a.c2 * b.c3 + a.c3 * b.c2
  let p6 := a.c3 * b.c3
  ⟨9 * p0 + 3 * p4 - p6, 9 * p1 + 3 * p5, 9 * p2 - 3 * p4 + 4 * p6, 9 * p3 - 3 * p5⟩

noncomputable def eval (t : ℝ) (a : Q4Int) : ℝ :=
  (a.c0 : ℝ) + (a.c1 : ℝ) * t + (a.c2 : ℝ) * t ^ 2 + (a.c3 : ℝ) * t ^ 3

def isPosOn (tLo tHi D : ℤ) (a : Q4Int) : Bool :=
  let t1 := if decide (0 ≤ a.c1) then a.c1 * tLo else a.c1 * tHi
  let t2 := if decide (0 ≤ a.c2) then a.c2 * tLo * tLo else a.c2 * tHi * tHi
  let t3 := if decide (0 ≤ a.c3) then a.c3 * tLo * tLo * tLo else a.c3 * tHi * tHi * tHi
  decide (0 < a.c0 * D * D * D + t1 * D * D + t2 * D + t3)

lemma eval_ofInt (t : ℝ) (k : ℤ) : (ofInt k).eval t = (k : ℝ) := by simp [eval, ofInt]
lemma eval_add (t : ℝ) (a b : Q4Int) : (a.add b).eval t = a.eval t + b.eval t := by
  simp [eval, add]; ring
lemma eval_sub (t : ℝ) (a b : Q4Int) : (a.sub b).eval t = a.eval t - b.eval t := by
  simp [eval, sub]; ring
lemma eval_smul (t : ℝ) (k : ℤ) (a : Q4Int) : (a.smul k).eval t = (k : ℝ) * a.eval t := by
  simp [eval, smul]; ring
lemma eval_eq_zero_of_isZero {t : ℝ} {a : Q4Int} (h : a.isZero = true) : a.eval t = 0 := by
  simp only [isZero, Bool.and_eq_true, beq_iff_eq] at h
  simp [eval, h.1.1.1, h.1.1.2, h.1.2, h.2]
lemma eval_mul9 {t : ℝ} (ht : 3 * t ^ 4 + t ^ 2 - 1 = 0) (a b : Q4Int) :
    (a.mul9 b).eval t = 9 * a.eval t * b.eval t := by
  simp only [eval, mul9]; push_cast
  linear_combination (-3 * ((a.c1 : ℝ) * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    - 3 * ((a.c2 : ℝ) * b.c3 + a.c3 * b.c2) * t
    + (a.c3 : ℝ) * b.c3 * (1 - 3 * t ^ 2)) * ht

lemma eval_divExact {t : ℝ} {g : ℤ} {a a' : Q4Int} (h : a.divExact? g = some a') :
    0 < g ∧ (g : ℝ) * a'.eval t = a.eval t := by
  unfold divExact? at h
  by_cases hc : (decide (0 < g) && a.c0 % g == 0 && a.c1 % g == 0 && a.c2 % g == 0 && a.c3 % g == 0) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    have h0 : g * (a.c0 / g) = a.c0 := by have := Int.mul_ediv_add_emod a.c0 g; omega
    have h1 : g * (a.c1 / g) = a.c1 := by have := Int.mul_ediv_add_emod a.c1 g; omega
    have h2 : g * (a.c2 / g) = a.c2 := by have := Int.mul_ediv_add_emod a.c2 g; omega
    have h3 : g * (a.c3 / g) = a.c3 := by have := Int.mul_ediv_add_emod a.c3 g; omega
    have h0R : (g : ℝ) * ((a.c0 / g : ℤ) : ℝ) = (a.c0 : ℝ) := by exact_mod_cast h0
    have h1R : (g : ℝ) * ((a.c1 / g : ℤ) : ℝ) = (a.c1 : ℝ) := by exact_mod_cast h1
    have h2R : (g : ℝ) * ((a.c2 / g : ℤ) : ℝ) = (a.c2 : ℝ) := by exact_mod_cast h2
    have h3R : (g : ℝ) * ((a.c3 / g : ℤ) : ℝ) = (a.c3 : ℝ) := by exact_mod_cast h3
    refine ⟨hc.1.1.1.1, ?_⟩
    simp only [eval]; linear_combination h0R + h1R * t + h2R * t ^ 2 + h3R * t ^ 3
  · simp [hc] at h

lemma eval_pos_of_isPosOn {t : ℝ} {tLo tHi D : ℤ} {a : Q4Int}
    (hD : (0 : ℝ) < (D : ℝ)) (hLo0 : (0 : ℝ) ≤ (tLo : ℝ))
    (hLo : (tLo : ℝ) ≤ (D : ℝ) * t) (hHi : (D : ℝ) * t ≤ (tHi : ℝ))
    (hpos : a.isPosOn tLo tHi D = true) : 0 < a.eval t := by
  have hHi0 : (0 : ℝ) ≤ (tHi : ℝ) := by linarith
  have hD3 : (0 : ℝ) < (D : ℝ) ^ 3 := by positivity
  have hdt0 : 0 ≤ (D : ℝ) * t := by linarith
  have h1 : (if decide (0 ≤ a.c1) then (a.c1 : ℝ) * tLo else (a.c1 : ℝ) * tHi) ≤ (a.c1 : ℝ) * ((D : ℝ) * t) := by
    by_cases hc : 0 ≤ a.c1
    · simp only [hc, decide_true, ↓reduceIte]; have : (0 : ℝ) ≤ (a.c1 : ℝ) := by exact_mod_cast hc
      nlinarith
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      have : (a.c1 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
      nlinarith
  have h2 : (if decide (0 ≤ a.c2) then (a.c2 : ℝ) * tLo * tLo else (a.c2 : ℝ) * tHi * tHi) ≤ (a.c2 : ℝ) * ((D : ℝ) * t) ^ 2 := by
    have hsq_lo : (tLo : ℝ) * (tLo : ℝ) ≤ ((D : ℝ) * t) ^ 2 := by nlinarith
    have hsq_hi : ((D : ℝ) * t) ^ 2 ≤ (tHi : ℝ) * (tHi : ℝ) := by nlinarith
    by_cases hc : 0 ≤ a.c2
    · simp only [hc, decide_true, ↓reduceIte]; have : (0 : ℝ) ≤ (a.c2 : ℝ) := by exact_mod_cast hc
      nlinarith
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      have : (a.c2 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
      nlinarith
  have h3 : (if decide (0 ≤ a.c3) then (a.c3 : ℝ) * tLo * tLo * tLo else (a.c3 : ℝ) * tHi * tHi * tHi) ≤ (a.c3 : ℝ) * ((D : ℝ) * t) ^ 3 := by
    have hcu_lo : (tLo : ℝ) * tLo * tLo ≤ ((D : ℝ) * t) ^ 3 := by
      have hsq : (tLo : ℝ) * tLo ≤ ((D : ℝ) * t) ^ 2 := by nlinarith
      nlinarith
    have hcu_hi : ((D : ℝ) * t) ^ 3 ≤ (tHi : ℝ) * tHi * tHi := by
      have hsq : ((D : ℝ) * t) ^ 2 ≤ (tHi : ℝ) * tHi := by nlinarith
      nlinarith
    by_cases hc : 0 ≤ a.c3
    · simp only [hc, decide_true, ↓reduceIte]; have : (0 : ℝ) ≤ (a.c3 : ℝ) := by exact_mod_cast hc
      nlinarith
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      have : (a.c3 : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
      nlinarith
  unfold isPosOn at hpos
  simp only [decide_eq_true_eq] at hpos
  have hposR : (0 : ℝ) < (a.c0 : ℝ) * (D : ℝ) * (D : ℝ) * (D : ℝ) +
      (if decide (0 ≤ a.c1) then (a.c1 : ℝ) * tLo else (a.c1 : ℝ) * tHi) * (D : ℝ) * (D : ℝ) +
      (if decide (0 ≤ a.c2) then (a.c2 : ℝ) * tLo * tLo else (a.c2 : ℝ) * tHi * tHi) * (D : ℝ) +
      (if decide (0 ≤ a.c3) then (a.c3 : ℝ) * tLo * tLo * tLo else (a.c3 : ℝ) * tHi * tHi * tHi) := by
    have hcast : (0 : ℝ) < ((a.c0 * D * D * D +
        (if decide (0 ≤ a.c1) then a.c1 * tLo else a.c1 * tHi) * D * D +
        (if decide (0 ≤ a.c2) then a.c2 * tLo * tLo else a.c2 * tHi * tHi) * D +
        (if decide (0 ≤ a.c3) then a.c3 * tLo * tLo * tLo else a.c3 * tHi * tHi * tHi) : ℤ) : ℝ) := by
      exact Int.cast_pos.mpr (by simpa only [decide_eq_true_eq] using hpos)
    by_cases hc1 : 0 ≤ a.c1 <;> by_cases hc2 : 0 ≤ a.c2 <;> by_cases hc3 : 0 ≤ a.c3 <;>
      simp only [hc1, hc2, hc3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hcast ⊢ <;>
      push_cast at hcast <;> linarith
  have hscale : (D : ℝ) ^ 3 * a.eval t =
      (a.c0 : ℝ) * (D : ℝ) * (D : ℝ) * (D : ℝ) +
      ((a.c1 : ℝ) * ((D : ℝ) * t)) * (D : ℝ) * (D : ℝ) +
      ((a.c2 : ℝ) * ((D : ℝ) * t) ^ 2) * (D : ℝ) +
      (a.c3 : ℝ) * ((D : ℝ) * t) ^ 3 := by simp [eval]; ring
  have hD2 : (0 : ℝ) < (D : ℝ) * (D : ℝ) := by positivity
  have hmul : (0 : ℝ) < (D : ℝ) ^ 3 * a.eval t := by rw [hscale]; nlinarith
  exact pos_of_mul_pos_right hmul (le_of_lt hD3)

end Q4Int

section Q4GramPSD
variable {n : Type*} [Fintype n]

noncomputable def matLinCombQ4 (t : ℝ) : List Q4Int → List (Matrix n n ℂ) → Matrix n n ℂ
  | [], _ => 0
  | _, [] => 0
  | q :: qs, M :: Ms => ((q.eval t : ℝ) : ℂ) • M + matLinCombQ4 t qs Ms

noncomputable def gramFormQ4Aux (t : ℝ) (Ms : List (Matrix n n ℂ)) :
    List (List Q4Int) → List (Matrix n n ℂ) → ℝ
  | [], _ => 0
  | _, [] => 0
  | row :: rows, M :: Ms' => reTrMul M (matLinCombQ4 t row Ms) + gramFormQ4Aux t Ms rows Ms'

noncomputable def gramFormQ4 (t : ℝ) (X : List (List Q4Int)) (Ms : List (Matrix n n ℂ)) : ℝ :=
  gramFormQ4Aux t Ms X Ms

def q4MatAllZero (X : List (List Q4Int)) : Bool :=
  X.all (fun row => row.all Q4Int.isZero)

def q4SchurRow (g : ℤ) (a bi : Q4Int) : List Q4Int → List Q4Int → Option (List Q4Int)
  | [], [] => some []
  | bj :: bs, cij :: cs =>
    match ((a.mul9 cij).sub (bi.mul9 bj)).divExact? g, q4SchurRow g a bi bs cs with
    | some val, some rest => some (val :: rest)
    | _, _ => none
  | _, _ => none

def q4SchurRows (g : ℤ) (a : Q4Int) (b : List Q4Int) :
    List Q4Int → List (List Q4Int) → Option (List (List Q4Int))
  | [], [] => some []
  | bi :: bis, (c0 :: rest) :: rows =>
    if c0 == bi then
      match q4SchurRow g a bi b rest, q4SchurRows g a b bis rows with
      | some r', some rs' => some (r' :: rs')
      | _, _ => none
    else none
  | _, _ => none

def q4SchurPSD (tLo tHi D : ℤ) : List ℤ → List (List Q4Int) → Bool
  | [], X => q4MatAllZero X
  | g :: gs, (a :: b) :: rows =>
    if a.isPosOn tLo tHi D then
      match q4SchurRows g a b b rows with
      | none => false
      | some m' => q4SchurPSD tLo tHi D gs m'
    else false
  | _ :: _, _ => false

private lemma gramFormQ4_zero_of_allZero {t : ℝ} (X : List (List Q4Int)) (Ms : List (Matrix n n ℂ))
    (h : q4MatAllZero X = true) : gramFormQ4 t X Ms = 0 := by
  have hrow : ∀ (r : List Q4Int) (Ns : List (Matrix n n ℂ)), r.all Q4Int.isZero = true →
      matLinCombQ4 t r Ns = 0 := by
    intro r; induction r with
    | nil => intro Ns _; simp [matLinCombQ4]
    | cons q qs ih =>
      intro Ns hr; simp only [List.all_cons, Bool.and_eq_true] at hr
      cases Ns with
      | nil => simp [matLinCombQ4]
      | cons N Ns => simp [matLinCombQ4, Q4Int.eval_eq_zero_of_isZero hr.1, ih Ns hr.2]
  have haux : ∀ (rows : List (List Q4Int)) (Ms' : List (Matrix n n ℂ)),
      rows.all (fun row => row.all Q4Int.isZero) = true → gramFormQ4Aux t Ms rows Ms' = 0 := by
    intro rows; induction rows with
    | nil => intro Ms' _; simp [gramFormQ4Aux]
    | cons r rs ih =>
      intro Ms' hr; simp only [List.all_cons, Bool.and_eq_true] at hr
      cases Ms' with
      | nil => simp [gramFormQ4Aux]
      | cons M Ms'' => simp [gramFormQ4Aux, hrow r Ms hr.1, reTrMul_zero_right, ih Ms'' hr.2]
  exact haux X Ms h

private lemma q4SchurRow_spec {t : ℝ} (ht : 3 * t ^ 4 + t ^ 2 - 1 = 0)
    {g : ℤ} {a bi : Q4Int} {b rest r' : List Q4Int} {M : Matrix n n ℂ} {Mt : List (Matrix n n ℂ)}
    (h : q4SchurRow g a bi b rest = some r') :
    9 * a.eval t * reTrMul M (matLinCombQ4 t rest Mt) -
      9 * bi.eval t * reTrMul M (matLinCombQ4 t b Mt) =
      (g : ℝ) * reTrMul M (matLinCombQ4 t r' Mt) := by
  induction b generalizing rest r' Mt with
  | nil =>
    cases rest with
    | nil => simp only [q4SchurRow, Option.some.injEq] at h; subst h; simp [matLinCombQ4, reTrMul_zero_right]
    | cons _ _ => simp [q4SchurRow] at h
  | cons bj bs ih =>
    cases rest with
    | nil => simp [q4SchurRow] at h
    | cons cij cs =>
      simp only [q4SchurRow] at h
      cases hd : ((a.mul9 cij).sub (bi.mul9 bj)).divExact? g with
      | none => simp [hd] at h
      | some val =>
        cases hr : q4SchurRow g a bi bs cs with
        | none => simp [hd, hr] at h
        | some rs' =>
          simp only [hd, hr, Option.some.injEq] at h; subst h
          cases Mt with
          | nil => simp [matLinCombQ4, reTrMul_zero_right]
          | cons N Ns =>
            have hdiv := (Q4Int.eval_divExact (t := t) hd).2
            rw [Q4Int.eval_sub, Q4Int.eval_mul9 ht, Q4Int.eval_mul9 ht] at hdiv
            have ih' := ih (Mt := Ns) hr
            simp only [matLinCombQ4, reTrMul_add_right, reTrMul_smul_real_right]
            linear_combination ih' - hdiv * reTrMul M N

private lemma q4SchurRows_spec {t : ℝ} (ht : 3 * t ^ 4 + t ^ 2 - 1 = 0)
    {g : ℤ} {a : Q4Int} {b bis : List Q4Int} {rows m' : List (List Q4Int)}
    {M0 : Matrix n n ℂ} {Mt Ms' : List (Matrix n n ℂ)}
    (h : q4SchurRows g a b bis rows = some m') :
    9 * a.eval t * gramFormQ4Aux t (M0 :: Mt) rows Ms' -
      9 * a.eval t * reTrMul (matLinCombQ4 t bis Ms') M0 -
      9 * reTrMul (matLinCombQ4 t bis Ms') (matLinCombQ4 t b Mt) =
      (g : ℝ) * gramFormQ4Aux t Mt m' Ms' := by
  induction bis generalizing rows m' Ms' with
  | nil =>
    cases rows with
    | nil => simp only [q4SchurRows, Option.some.injEq] at h; subst h; simp [gramFormQ4Aux, matLinCombQ4, reTrMul_zero_left]
    | cons _ _ => simp [q4SchurRows] at h
  | cons bi bis ih =>
    cases rows with
    | nil => simp [q4SchurRows] at h
    | cons row rows =>
      cases row with
      | nil => simp [q4SchurRows] at h
      | cons c0 rest =>
        simp only [q4SchurRows] at h
        by_cases hc0 : c0 == bi
        · simp only [hc0, ↓reduceIte] at h
          have hc0_eq : c0 = bi := by simpa using hc0
          subst hc0_eq
          cases hr1 : q4SchurRow g a c0 b rest with
          | none => simp [hr1] at h
          | some r' =>
            cases hr2 : q4SchurRows g a b bis rows with
            | none => simp [hr1, hr2] at h
            | some rs' =>
              simp only [hr1, hr2, Option.some.injEq] at h; subst h
              cases Ms' with
              | nil => simp [gramFormQ4Aux, matLinCombQ4, reTrMul_zero_left]
              | cons M Ms'' =>
                have hrow := q4SchurRow_spec ht (M := M) (Mt := Mt) hr1
                have ih' := ih (Ms' := Ms'') hr2
                simp only [gramFormQ4Aux, matLinCombQ4, reTrMul_add_left, reTrMul_add_right,
                  reTrMul_smul_real_left, reTrMul_smul_real_right]
                linarith
        · simp [hc0] at h

theorem q4SchurPSD_gram_nonneg {t : ℝ} (ht : 3 * t ^ 4 + t ^ 2 - 1 = 0)
    {tLo tHi D : ℤ} (hD : (0 : ℝ) < (D : ℝ)) (hLo0 : (0 : ℝ) ≤ (tLo : ℝ))
    (hLo : (tLo : ℝ) ≤ (D : ℝ) * t) (hHi : (D : ℝ) * t ≤ (tHi : ℝ)) :
    ∀ (gs : List ℤ) (X : List (List Q4Int)) (Ms : List (Matrix n n ℂ)),
    gs.all (fun g => decide (0 < g)) = true →
    q4SchurPSD tLo tHi D gs X = true → 0 ≤ gramFormQ4 t X Ms
  | [], X, Ms, _, h => by rw [gramFormQ4_zero_of_allZero X Ms h]
  | _ :: _, [], _, _, h => by simp [q4SchurPSD] at h
  | _ :: _, [] :: _, _, _, h => by simp [q4SchurPSD] at h
  | g :: gs, (a :: b) :: rows, Ms, hgs, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hgs
    simp only [q4SchurPSD] at h
    by_cases ha : a.isPosOn tLo tHi D = true
    · simp only [ha, ↓reduceIte] at h
      cases hchk : q4SchurRows g a b b rows with
      | none => simp [hchk] at h
      | some m' =>
        simp only [hchk] at h
        cases Ms with
        | nil => simp [gramFormQ4, gramFormQ4Aux]
        | cons M0 Mt =>
          have hsub : 0 ≤ gramFormQ4 t m' Mt :=
            q4SchurPSD_gram_nonneg ht hD hLo0 hLo hHi gs m' Mt hgs.2 h
          have ha_pos : 0 < a.eval t := Q4Int.eval_pos_of_isPosOn hD hLo0 hLo hHi ha
          have hspec := q4SchurRows_spec ht (M0 := M0) (Mt := Mt) (Ms' := Mt) hchk
          have hform : 9 * a.eval t * gramFormQ4 t ((a :: b) :: rows) (M0 :: Mt) =
              9 * frobSq (((a.eval t : ℝ) : ℂ) • M0 + matLinCombQ4 t b Mt) +
                (g : ℝ) * gramFormQ4 t m' Mt := by
            have hfrob : frobSq (((a.eval t : ℝ) : ℂ) • M0 + matLinCombQ4 t b Mt) =
                a.eval t * a.eval t * reTrMul M0 M0 +
                2 * a.eval t * reTrMul M0 (matLinCombQ4 t b Mt) +
                reTrMul (matLinCombQ4 t b Mt) (matLinCombQ4 t b Mt) := by
              rw [← reTrMul_self, reTrMul_add_left, reTrMul_add_right, reTrMul_add_right,
                reTrMul_smul_real_left, reTrMul_smul_real_left, reTrMul_smul_real_right,
                reTrMul_smul_real_right, reTrMul_symm (matLinCombQ4 t b Mt) M0]; ring
            simp only [gramFormQ4, gramFormQ4Aux, matLinCombQ4, reTrMul_add_right,
              reTrMul_smul_real_right] at hspec ⊢
            rw [reTrMul_symm (matLinCombQ4 t b Mt) M0] at hspec
            rw [hfrob]; linear_combination hspec
          have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hgs.1
          have hnn : 0 ≤ (9 * a.eval t) * gramFormQ4 t ((a :: b) :: rows) (M0 :: Mt) := by
            rw [hform]; exact add_nonneg (mul_nonneg (by norm_num) (frobSq_nonneg _)) (mul_nonneg (le_of_lt hgR) hsub)
          exact nonneg_of_mul_nonneg_right hnn (by positivity)
    · simp [ha] at h

end Q4GramPSD

/-! ## Section 2: `Q4Int` Orbit Collection & Sextic `c₃*` Certificate Data -/

def assocAddQ4 {α : Type*} [DecidableEq α] (k : α) (v : Q4Int) : List (α × Q4Int) → List (α × Q4Int)
  | [] => if v.isZero then [] else [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k', v'.add v) :: rest
    else (k', v') :: assocAddQ4 k v rest

noncomputable def evalAssocQ4 {α : Type*} (t : ℝ) (f : α → ℝ) : List (α × Q4Int) → ℝ
  | [] => 0
  | (k, v) :: rest => v.eval t * f k + evalAssocQ4 t f rest

lemma evalAssocQ4_assocAddQ4 {α : Type*} [DecidableEq α] (t : ℝ) (f : α → ℝ) (k : α) (v : Q4Int) :
    ∀ acc : List (α × Q4Int),
    evalAssocQ4 t f (assocAddQ4 k v acc) = v.eval t * f k + evalAssocQ4 t f acc
  | [] => by
    simp only [assocAddQ4]
    by_cases hv : v.isZero = true
    · simp [hv, evalAssocQ4, Q4Int.eval_eq_zero_of_isZero hv]
    · simp [hv, evalAssocQ4]
  | (k', v') :: rest => by
    simp only [assocAddQ4]
    by_cases hk : k == k'
    · simp only [hk, ↓reduceIte, evalAssocQ4, Q4Int.eval_add]
      have heq : k = k' := by simpa using hk
      subst heq; ring
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalAssocQ4, evalAssocQ4_assocAddQ4 t f k v rest]; ring

lemma evalAssocQ4_zero_of_all_zero {α : Type*} (t : ℝ) (f : α → ℝ) :
    ∀ l : List (α × Q4Int), l.all (fun kv => kv.2.isZero) = true → evalAssocQ4 t f l = 0
  | [], _ => rfl
  | (_, v) :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [evalAssocQ4, Q4Int.eval_eq_zero_of_isZero h.1, evalAssocQ4_zero_of_all_zero t f rest h.2]

def addTermPolyQ4 (scale : Q4Int) (sandQ : Option Sym3) (c1 : ℤ) (w1 : List Sym3) :
    List (ℤ × List Sym3) → List (List Sym3 × Q4Int) → List (List Sym3 × Q4Int)
  | [], acc => acc
  | (c2, w2) :: qs, acc =>
    let w := match sandQ with
      | none => w1.reverse ++ w2
      | some sQ => sQ :: (w1.reverse ++ (.A :: w2))
    let acc' := match canonWord3 w with
      | none => acc
      | some cw => assocAddQ4 cw (scale.smul (c1 * c2)) acc
    addTermPolyQ4 scale sandQ c1 w1 qs acc'

def addPolyPairQ4 (scale : Q4Int) (sandQ : Option Sym3) :
    List (ℤ × List Sym3) → List (ℤ × List Sym3) → List (List Sym3 × Q4Int) → List (List Sym3 × Q4Int)
  | [], _, acc => acc
  | (c1, w1) :: ps, q, acc =>
    addPolyPairQ4 scale sandQ ps q (addTermPolyQ4 scale sandQ c1 w1 q acc)

def addGramRowQ4 (scale : ℤ) (sandQ : Option Sym3) (pi : List (ℤ × List Sym3)) :
    List Q4Int → List (List (ℤ × List Sym3)) → List (List Sym3 × Q4Int) → List (List Sym3 × Q4Int)
  | [], _, acc => acc
  | _, [], acc => acc
  | xij :: xs, pj :: pjs, acc =>
    addGramRowQ4 scale sandQ pi xs pjs (addPolyPairQ4 (xij.smul scale) sandQ pi pj acc)

def addGramBlockQ4Aux (scale : ℤ) (sandQ : Option Sym3) (basis : List (List (ℤ × List Sym3))) :
    List (List Q4Int) → List (List (ℤ × List Sym3)) → List (List Sym3 × Q4Int) → List (List Sym3 × Q4Int)
  | [], _, acc => acc
  | _, [], acc => acc
  | row :: rows, pi :: pis, acc =>
    addGramBlockQ4Aux scale sandQ basis rows pis (addGramRowQ4 scale sandQ pi row basis acc)

def addGramBlockQ4 (scale : ℤ) (sandQ : Option Sym3) (X : List (List Q4Int))
    (basis : List (List (ℤ × List Sym3))) (acc : List (List Sym3 × Q4Int)) : List (List Sym3 × Q4Int) :=
  addGramBlockQ4Aux scale sandQ basis X basis acc

section Q4OrbitBridge
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma evalAssocQ4_addTermPolyQ4 {t : ℝ} {R S A P M : Matrix n n ℂ}
    (hR : Rᴴ = R) (hS : Sᴴ = S) (hR2 : R * R = A)
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (hPM : P * M = 0) (hMP : M * P = 0)
    (scale : Q4Int) (sandQ : Option Sym3)
    (hS2 : ∀ sQ, sandQ = some sQ → S * S = evalSym3 A P M sQ) (c1 : ℤ) (w1 : List Sym3)
    (qs : List (ℤ × List Sym3)) (acc : List (List Sym3 × Q4Int)) :
    evalAssocQ4 t (trWord3 A P M) (addTermPolyQ4 scale sandQ c1 w1 qs acc) =
      evalAssocQ4 t (trWord3 A P M) acc +
        scale.eval t * (c1 : ℝ) *
          (match sandQ with
            | none => reTrMul (matWord3 A P M w1) (evalPoly3 A P M qs)
            | some _ => reTrMul (R * matWord3 A P M w1 * S) (R * evalPoly3 A P M qs * S)) := by
  induction qs generalizing acc with
  | nil => cases sandQ <;> simp [addTermPolyQ4, evalPoly3, reTrMul_zero_right]
  | cons cw2 qs ih =>
    rcases cw2 with ⟨c2, w2⟩
    simp only [addTermPolyQ4]
    rw [ih]
    cases sandQ with
    | none =>
      simp only [evalPoly3, reTrMul_add_right]
      have htr := trWord3_eq_canon3 hA hP hM hPM hMP (w1.reverse ++ w2)
      have hrm : reTrMul (matWord3 A P M w1) (matWord3 A P M w2) = trWord3 A P M (w1.reverse ++ w2) := by
        simp [reTrMul, trWord3, matWord3_append, matWord3_conjTranspose hA hP hM]
      have hsc : reTrMul (matWord3 A P M w1) ((c2 : ℂ) • matWord3 A P M w2) =
          (c2 : ℝ) * reTrMul (matWord3 A P M w1) (matWord3 A P M w2) := by
        simpa using reTrMul_smul_real_right (c2 : ℝ) (matWord3 A P M w1) (matWord3 A P M w2)
      cases hc : canonWord3 (w1.reverse ++ w2) with
      | none => rw [hc] at htr; rw [hsc, hrm, htr]; ring
      | some cw => rw [hc] at htr; rw [evalAssocQ4_assocAddQ4, Q4Int.eval_smul, hsc, hrm, htr]; push_cast; ring
    | some sQ =>
      simp only [evalPoly3, Matrix.mul_add, Matrix.add_mul, reTrMul_add_right]
      have htr := trWord3_eq_canon3 hA hP hM hPM hMP (sQ :: (w1.reverse ++ (.A :: w2)))
      have hrm : reTrMul (R * matWord3 A P M w1 * S) (R * matWord3 A P M w2 * S) =
          trWord3 A P M (sQ :: (w1.reverse ++ (.A :: w2))) := by
        unfold reTrMul trWord3
        have h1 : (R * matWord3 A P M w1 * S)ᴴ * (R * matWord3 A P M w2 * S) =
            ((S * matWord3 A P M w1.reverse * R) * (R * matWord3 A P M w2)) * S := by
          simp only [Matrix.conjTranspose_mul, hR, hS, matWord3_conjTranspose hA hP hM, Matrix.mul_assoc]
        rw [h1, Matrix.trace_mul_comm]
        have h2 : S * ((S * matWord3 A P M w1.reverse * R) * (R * matWord3 A P M w2)) =
            (S * S) * (matWord3 A P M w1.reverse * ((R * R) * matWord3 A P M w2)) := by
          simp only [Matrix.mul_assoc]
        rw [h2, hS2 sQ rfl, hR2]; simp only [matWord3, evalSym3, matWord3_append]
      have hsc : reTrMul (R * matWord3 A P M w1 * S) (R * ((c2 : ℂ) • matWord3 A P M w2) * S) =
          (c2 : ℝ) * reTrMul (R * matWord3 A P M w1 * S) (R * matWord3 A P M w2 * S) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        simpa using reTrMul_smul_real_right (c2 : ℝ) (R * matWord3 A P M w1 * S) (R * matWord3 A P M w2 * S)
      cases hc : canonWord3 (sQ :: (w1.reverse ++ (.A :: w2))) with
      | none => rw [hc] at htr; rw [hsc, hrm, htr]; ring
      | some cw => rw [hc] at htr; rw [evalAssocQ4_assocAddQ4, Q4Int.eval_smul, hsc, hrm, htr]; push_cast; ring

lemma evalAssocQ4_addPolyPairQ4 {t : ℝ} {R S A P M : Matrix n n ℂ}
    (hR : Rᴴ = R) (hS : Sᴴ = S) (hR2 : R * R = A)
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (hPM : P * M = 0) (hMP : M * P = 0)
    (scale : Q4Int) (sandQ : Option Sym3)
    (hS2 : ∀ sQ, sandQ = some sQ → S * S = evalSym3 A P M sQ)
    (p q : List (ℤ × List Sym3)) (acc : List (List Sym3 × Q4Int)) :
    evalAssocQ4 t (trWord3 A P M) (addPolyPairQ4 scale sandQ p q acc) =
      evalAssocQ4 t (trWord3 A P M) acc +
        scale.eval t * (match sandQ with
          | none => reTrMul (evalPoly3 A P M p) (evalPoly3 A P M q)
          | some _ => reTrMul (R * evalPoly3 A P M p * S) (R * evalPoly3 A P M q * S)) := by
  induction p generalizing acc with
  | nil => cases sandQ <;> simp [addPolyPairQ4, evalPoly3, reTrMul_zero_left]
  | cons cw1 ps ih =>
    rcases cw1 with ⟨c1, w1⟩
    simp only [addPolyPairQ4]
    rw [ih, evalAssocQ4_addTermPolyQ4 hR hS hR2 hA hP hM hPM hMP scale sandQ hS2 c1 w1 q]
    cases sandQ with
    | none =>
      simp only [evalPoly3, reTrMul_add_left]
      have hsc : reTrMul ((c1 : ℂ) • matWord3 A P M w1) (evalPoly3 A P M q) =
          (c1 : ℝ) * reTrMul (matWord3 A P M w1) (evalPoly3 A P M q) := by
        simpa using reTrMul_smul_real_left (c1 : ℝ) (matWord3 A P M w1) (evalPoly3 A P M q)
      rw [hsc]; ring
    | some _ =>
      simp only [evalPoly3, Matrix.mul_add, Matrix.add_mul, reTrMul_add_left]
      have hsc : reTrMul (R * ((c1 : ℂ) • matWord3 A P M w1) * S) (R * evalPoly3 A P M q * S) =
          (c1 : ℝ) * reTrMul (R * matWord3 A P M w1 * S) (R * evalPoly3 A P M q * S) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        simpa using reTrMul_smul_real_left (c1 : ℝ) (R * matWord3 A P M w1 * S) (R * evalPoly3 A P M q * S)
      rw [hsc]; ring

lemma evalAssocQ4_addGramBlockQ4 {t : ℝ} {R S A P M : Matrix n n ℂ}
    (hR : Rᴴ = R) (hS : Sᴴ = S) (hR2 : R * R = A)
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (hPM : P * M = 0) (hMP : M * P = 0)
    (scale : ℤ) (sandQ : Option Sym3)
    (hS2 : ∀ sQ, sandQ = some sQ → S * S = evalSym3 A P M sQ)
    (X : List (List Q4Int)) (basis : List (List (ℤ × List Sym3))) (acc : List (List Sym3 × Q4Int)) :
    let evalB : List (ℤ × List Sym3) → Matrix n n ℂ := fun p =>
      match sandQ with | none => evalPoly3 A P M p | some _ => R * evalPoly3 A P M p * S
    evalAssocQ4 t (trWord3 A P M) (addGramBlockQ4 scale sandQ X basis acc) =
      evalAssocQ4 t (trWord3 A P M) acc + (scale : ℝ) * gramFormQ4 t X (basis.map evalB) := by
  intro evalB
  have hrow : ∀ (pi : List (ℤ × List Sym3)) (row : List Q4Int) (bs : List (List (ℤ × List Sym3)))
      (a0 : List (List Sym3 × Q4Int)),
      evalAssocQ4 t (trWord3 A P M) (addGramRowQ4 scale sandQ pi row bs a0) =
        evalAssocQ4 t (trWord3 A P M) a0 +
          (scale : ℝ) * reTrMul (evalB pi) (matLinCombQ4 t row (bs.map evalB)) := by
    intro pi row; induction row with
    | nil => intro bs a0; simp [addGramRowQ4, matLinCombQ4, reTrMul_zero_right]
    | cons xij xs ihr =>
      intro bs a0; cases bs with
      | nil => simp [addGramRowQ4, matLinCombQ4, reTrMul_zero_right]
      | cons pj pjs =>
        simp only [addGramRowQ4, List.map_cons, matLinCombQ4, reTrMul_add_right, reTrMul_smul_real_right]
        rw [ihr, evalAssocQ4_addPolyPairQ4 hR hS hR2 hA hP hM hPM hMP _ _ hS2, Q4Int.eval_smul]
        cases sandQ <;> simp only [evalB] <;> ring
  have haux : ∀ (rows : List (List Q4Int)) (pis : List (List (ℤ × List Sym3))) (a0 : List (List Sym3 × Q4Int)),
      evalAssocQ4 t (trWord3 A P M) (addGramBlockQ4Aux scale sandQ basis rows pis a0) =
        evalAssocQ4 t (trWord3 A P M) a0 +
          (scale : ℝ) * gramFormQ4Aux t (basis.map evalB) rows (pis.map evalB) := by
    intro rows; induction rows with
    | nil => intro pis a0; simp [addGramBlockQ4Aux, gramFormQ4Aux]
    | cons row rs ih =>
      intro pis a0; cases pis with
      | nil => simp [addGramBlockQ4Aux, gramFormQ4Aux]
      | cons pi ps => simp only [addGramBlockQ4Aux, List.map_cons, gramFormQ4Aux]; rw [ih, hrow]; ring
  exact haux X basis acc

end Q4OrbitBridge

/-! ## Concrete Non-Vacuity Witness -/

example : Q4Int.isPosOn 65898 65899 100000 ⟨1, 0, 1, 0⟩ = true := by decide

end MatrixInequalities
