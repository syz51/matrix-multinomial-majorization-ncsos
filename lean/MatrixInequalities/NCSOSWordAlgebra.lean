import MatrixInequalities.BareissMatrixPSD

/-!
# Generic 2-Letter & 3-Letter Jordan Word-Trace Algebra & Orbit-Collection Engine 

Provides cyclic/reversal/`PM = MP = 0` canonicalization (`trWord2_eq_canon2`, `trWord3_eq_canon3`)
and orbit-table evaluation bridges (`evalAssocInt_addGramBlock2`, `evalAssocInt_addGramBlock3`)
reducing all-`n` NC-SOS matrix inequalities of arbitrary degree to kernel-verified integer checks.
-/

open scoped Matrix BigOperators ComplexOrder

namespace MatrixInequalities

/-! ## Section 1: 2-Letter (`Sym2`) & 3-Letter Jordan (`Sym3`) Word-Trace Canonicalizers -/

section WordAlgebras

/-- 2-letter alphabet for unsplit NC-SOS (`A ≥ 0`, `B = Bᴴ`). -/
inductive Sym2
  | A
  | B
  deriving DecidableEq, Repr

/-- 3-letter alphabet for Jordan-split NC-SOS (`A ≥ 0`, `B = P - M`, `P, M ≥ 0`, `P*M = M*P = 0`). -/
inductive Sym3
  | A
  | P
  | M
  deriving DecidableEq, Repr

def Sym2.toNat : Sym2 → ℕ | .A => 0 | .B => 1
def Sym3.toNat : Sym3 → ℕ | .A => 0 | .P => 1 | .M => 2
def Sym3.swap : Sym3 → Sym3 | .A => .A | .P => .M | .M => .P

def lexLe {α : Type*} (key : α → ℕ) : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if key x < key y then true
    else if key y < key x then false
    else lexLe key xs ys

def minWord {α : Type*} (key : α → ℕ) (w0 : List α) (cands : List (List α)) : List α :=
  cands.foldl (fun best w => if lexLe key w best then w else best) w0

def allDihedral {α : Type*} (w : List α) : List (List α) :=
  (List.range w.length).map (fun k => w.rotate k) ++
  (List.range w.length).map (fun k => w.reverse.rotate k)

def canonWord2 (w : List Sym2) : List Sym2 :=
  minWord Sym2.toNat w (allDihedral w)

def hasPM : List Sym3 → Bool
  | [] => false
  | [_] => false
  | .P :: .M :: _ => true
  | .M :: .P :: _ => true
  | _ :: xs => hasPM xs

def hasCycPM (w : List Sym3) : Bool :=
  hasPM w || hasPM (w.rotate 1)

def canonWord3 (w : List Sym3) : Option (List Sym3) :=
  if hasCycPM w then none else some (minWord Sym3.toNat w (allDihedral w))

variable {n : Type*} [Fintype n] [DecidableEq n]

def evalSym2 (A B : Matrix n n ℂ) : Sym2 → Matrix n n ℂ
  | .A => A
  | .B => B

def matWord2 (A B : Matrix n n ℂ) : List Sym2 → Matrix n n ℂ
  | [] => 1
  | s :: ws => evalSym2 A B s * matWord2 A B ws

noncomputable def trWord2 (A B : Matrix n n ℂ) (w : List Sym2) : ℝ :=
  (Matrix.trace (matWord2 A B w)).re

lemma matWord2_append (A B : Matrix n n ℂ) (u v : List Sym2) :
    matWord2 A B (u ++ v) = matWord2 A B u * matWord2 A B v := by
  induction u with
  | nil => simp [matWord2]
  | cons s us ih => simp [matWord2, ih, Matrix.mul_assoc]

lemma matWord2_conjTranspose {A B : Matrix n n ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) (w : List Sym2) :
    (matWord2 A B w)ᴴ = matWord2 A B w.reverse := by
  induction w with
  | nil => simp [matWord2]
  | cons s ws ih =>
    have hs : (evalSym2 A B s)ᴴ = evalSym2 A B s := by cases s <;> simp [evalSym2, hA, hB]
    simp [matWord2, Matrix.conjTranspose_mul, ih, hs, matWord2_append]

lemma trWord2_rotate_one (A B : Matrix n n ℂ) (w : List Sym2) :
    trWord2 A B (w.rotate 1) = trWord2 A B w := by
  cases w with
  | nil => simp [trWord2]
  | cons s ws =>
    simp only [List.rotate_cons_succ, List.rotate_zero, trWord2, matWord2_append, matWord2,
      Matrix.mul_one]
    rw [Matrix.trace_mul_comm]

lemma trWord2_rotate (A B : Matrix n n ℂ) (w : List Sym2) :
    ∀ k : ℕ, trWord2 A B (w.rotate k) = trWord2 A B w
  | 0 => by simp
  | k + 1 => by
    rw [← List.rotate_rotate, trWord2_rotate_one, trWord2_rotate A B w k]

lemma trWord2_reverse {A B : Matrix n n ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) (w : List Sym2) :
    trWord2 A B w.reverse = trWord2 A B w := by
  unfold trWord2
  rw [← matWord2_conjTranspose hA hB, re_trace_conjTranspose]

private lemma minWord_mem_prop {α : Type*} (key : α → ℕ) (P : List α → Prop) :
    ∀ (cands : List (List α)) (acc : List α),
    P acc → (∀ c ∈ cands, P c) → P (minWord key acc cands)
  | [], _, hacc, _ => hacc
  | c :: cs, acc, hacc, hall => by
    unfold minWord at *
    simp only [List.foldl_cons]
    apply minWord_mem_prop key P cs
    · by_cases hle : lexLe key c acc = true
      · simp only [hle, ↓reduceIte]; exact hall c (List.mem_cons_self ..)
      · simp only [hle, Bool.false_eq_true, ↓reduceIte]; exact hacc
    · intro x hx; exact hall x (List.mem_cons_of_mem _ hx)

theorem trWord2_eq_canon2 {A B : Matrix n n ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) (w : List Sym2) :
    trWord2 A B w = trWord2 A B (canonWord2 w) := by
  symm
  apply minWord_mem_prop Sym2.toNat (fun u => trWord2 A B u = trWord2 A B w) (allDihedral w) w rfl
  intro c hc
  simp only [allDihedral, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
  · exact trWord2_rotate A B w k
  · rw [trWord2_rotate, trWord2_reverse hA hB]

def evalSym3 (A P M : Matrix n n ℂ) : Sym3 → Matrix n n ℂ
  | .A => A
  | .P => P
  | .M => M

def matWord3 (A P M : Matrix n n ℂ) : List Sym3 → Matrix n n ℂ
  | [] => 1
  | s :: ws => evalSym3 A P M s * matWord3 A P M ws

noncomputable def trWord3 (A P M : Matrix n n ℂ) (w : List Sym3) : ℝ :=
  (Matrix.trace (matWord3 A P M w)).re

lemma matWord3_append (A P M : Matrix n n ℂ) (u v : List Sym3) :
    matWord3 A P M (u ++ v) = matWord3 A P M u * matWord3 A P M v := by
  induction u with
  | nil => simp [matWord3]
  | cons s us ih => simp [matWord3, ih, Matrix.mul_assoc]

lemma matWord3_conjTranspose {A P M : Matrix n n ℂ}
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (w : List Sym3) :
    (matWord3 A P M w)ᴴ = matWord3 A P M w.reverse := by
  induction w with
  | nil => simp [matWord3]
  | cons s ws ih =>
    have hs : (evalSym3 A P M s)ᴴ = evalSym3 A P M s := by
      cases s <;> simp [evalSym3, hA, hP, hM]
    simp [matWord3, Matrix.conjTranspose_mul, ih, hs, matWord3_append]

lemma trWord3_rotate_one (A P M : Matrix n n ℂ) (w : List Sym3) :
    trWord3 A P M (w.rotate 1) = trWord3 A P M w := by
  cases w with
  | nil => simp [trWord3]
  | cons s ws =>
    simp only [List.rotate_cons_succ, List.rotate_zero, trWord3, matWord3_append, matWord3,
      Matrix.mul_one]
    rw [Matrix.trace_mul_comm]

lemma trWord3_rotate (A P M : Matrix n n ℂ) (w : List Sym3) :
    ∀ k : ℕ, trWord3 A P M (w.rotate k) = trWord3 A P M w
  | 0 => by simp
  | k + 1 => by
    rw [← List.rotate_rotate, trWord3_rotate_one, trWord3_rotate A P M w k]

lemma trWord3_reverse {A P M : Matrix n n ℂ}
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (w : List Sym3) :
    trWord3 A P M w.reverse = trWord3 A P M w := by
  unfold trWord3
  rw [← matWord3_conjTranspose hA hP hM, re_trace_conjTranspose]

lemma matWord3_eq_zero_of_hasPM {A P M : Matrix n n ℂ} (hPM : P * M = 0) (hMP : M * P = 0) :
    ∀ w : List Sym3, hasPM w = true → matWord3 A P M w = 0
  | [], h => by simp [hasPM] at h
  | [_], h => by simp [hasPM] at h
  | .P :: .M :: rest, _ => by simp [matWord3, evalSym3, ← Matrix.mul_assoc, hPM]
  | .M :: .P :: rest, _ => by simp [matWord3, evalSym3, ← Matrix.mul_assoc, hMP]
  | .A :: b :: rest, h => by
    have h' : hasPM (b :: rest) = true := by cases b <;> simpa [hasPM] using h
    rw [matWord3, matWord3_eq_zero_of_hasPM hPM hMP (b :: rest) h', Matrix.mul_zero]
  | .P :: .A :: rest, h => by
    have h' : hasPM (.A :: rest) = true := h
    rw [matWord3, matWord3_eq_zero_of_hasPM hPM hMP (.A :: rest) h', Matrix.mul_zero]
  | .P :: .P :: rest, h => by
    have h' : hasPM (.P :: rest) = true := h
    rw [matWord3, matWord3_eq_zero_of_hasPM hPM hMP (.P :: rest) h', Matrix.mul_zero]
  | .M :: .A :: rest, h => by
    have h' : hasPM (.A :: rest) = true := h
    rw [matWord3, matWord3_eq_zero_of_hasPM hPM hMP (.A :: rest) h', Matrix.mul_zero]
  | .M :: .M :: rest, h => by
    have h' : hasPM (.M :: rest) = true := h
    rw [matWord3, matWord3_eq_zero_of_hasPM hPM hMP (.M :: rest) h', Matrix.mul_zero]

theorem trWord3_eq_canon3 {A P M : Matrix n n ℂ}
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (hPM : P * M = 0) (hMP : M * P = 0)
    (w : List Sym3) :
    trWord3 A P M w = match canonWord3 w with | none => 0 | some c => trWord3 A P M c := by
  unfold canonWord3
  by_cases hc : hasCycPM w = true
  · simp only [hc, ↓reduceIte]
    simp only [hasCycPM, Bool.or_eq_true] at hc
    rcases hc with h1 | h2
    · simp [trWord3, matWord3_eq_zero_of_hasPM hPM hMP w h1]
    · rw [← trWord3_rotate_one A P M w]
      simp [trWord3, matWord3_eq_zero_of_hasPM hPM hMP (w.rotate 1) h2]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    symm
    apply minWord_mem_prop Sym3.toNat (fun u => trWord3 A P M u = trWord3 A P M w)
      (allDihedral w) w rfl
    intro c hc'
    simp only [allDihedral, List.mem_append, List.mem_map] at hc'
    rcases hc' with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
    · exact trWord3_rotate A P M w k
    · rw [trWord3_rotate, trWord3_reverse hA hP hM]

end WordAlgebras

/-! ## Section 2: Association-List Orbit Collection & Gram-Block Evaluation Bridges -/

section OrbitBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Add `(k, v)` into an association list over `ℤ`. -/
def assocAddInt {α : Type*} [DecidableEq α] (k : α) (v : ℤ) : List (α × ℤ) → List (α × ℤ)
  | [] => if v == 0 then [] else [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k', v' + v) :: rest
    else (k', v') :: assocAddInt k v rest

noncomputable def evalAssocInt {α : Type*} (f : α → ℝ) : List (α × ℤ) → ℝ
  | [] => 0
  | (k, v) :: rest => (v : ℝ) * f k + evalAssocInt f rest

lemma evalAssocInt_assocAddInt {α : Type*} [DecidableEq α] (f : α → ℝ) (k : α) (v : ℤ) :
    ∀ acc : List (α × ℤ),
    evalAssocInt f (assocAddInt k v acc) = (v : ℝ) * f k + evalAssocInt f acc
  | [] => by
    simp only [assocAddInt]
    by_cases hv : v == 0
    · simp only [hv, ↓reduceIte, evalAssocInt]
      have h0 : v = 0 := by simpa using hv
      subst h0; simp
    · simp [hv, evalAssocInt]
  | (k', v') :: rest => by
    simp only [assocAddInt]
    by_cases hk : k == k'
    · simp only [hk, ↓reduceIte, evalAssocInt, Int.cast_add]
      have heq : k = k' := by simpa using hk
      subst heq; ring
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, evalAssocInt,
        evalAssocInt_assocAddInt f k v rest]
      ring

lemma evalAssocInt_zero_of_all_zero {α : Type*} (f : α → ℝ) :
    ∀ l : List (α × ℤ), l.all (fun kv => kv.2 == 0) = true → evalAssocInt f l = 0
  | [], _ => rfl
  | (_, v) :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [evalAssocInt, h.1, evalAssocInt_zero_of_all_zero f rest h.2]

def evalPoly2 (A B : Matrix n n ℂ) : List (ℤ × List Sym2) → Matrix n n ℂ
  | [] => 0
  | (c, w) :: rest => (c : ℂ) • matWord2 A B w + evalPoly2 A B rest

def evalPoly3 (A P M : Matrix n n ℂ) : List (ℤ × List Sym3) → Matrix n n ℂ
  | [] => 0
  | (c, w) :: rest => (c : ℂ) • matWord3 A P M w + evalPoly3 A P M rest

def addTermPoly2 (scale : ℤ) (sandA : Bool) (c1 : ℤ) (w1 : List Sym2) :
    List (ℤ × List Sym2) → List (List Sym2 × ℤ) → List (List Sym2 × ℤ)
  | [], acc => acc
  | (c2, w2) :: qs, acc =>
    let w := if sandA then .A :: (w1.reverse ++ (.A :: w2)) else w1.reverse ++ w2
    addTermPoly2 scale sandA c1 w1 qs (assocAddInt (canonWord2 w) (scale * c1 * c2) acc)

def addPolyPair2 (scale : ℤ) (sandA : Bool) :
    List (ℤ × List Sym2) → List (ℤ × List Sym2) → List (List Sym2 × ℤ) → List (List Sym2 × ℤ)
  | [], _, acc => acc
  | (c1, w1) :: ps, q, acc =>
    addPolyPair2 scale sandA ps q (addTermPoly2 scale sandA c1 w1 q acc)

def addTermPoly3 (scale : ℤ) (sandQ : Option Sym3) (c1 : ℤ) (w1 : List Sym3) :
    List (ℤ × List Sym3) → List (List Sym3 × ℤ) → List (List Sym3 × ℤ)
  | [], acc => acc
  | (c2, w2) :: qs, acc =>
    let w := match sandQ with
      | none => w1.reverse ++ w2
      | some sQ => sQ :: (w1.reverse ++ (.A :: w2))
    let acc' := match canonWord3 w with
      | none => acc
      | some cw => assocAddInt cw (scale * c1 * c2) acc
    addTermPoly3 scale sandQ c1 w1 qs acc'

def addPolyPair3 (scale : ℤ) (sandQ : Option Sym3) :
    List (ℤ × List Sym3) → List (ℤ × List Sym3) → List (List Sym3 × ℤ) → List (List Sym3 × ℤ)
  | [], _, acc => acc
  | (c1, w1) :: ps, q, acc =>
    addPolyPair3 scale sandQ ps q (addTermPoly3 scale sandQ c1 w1 q acc)

private lemma reTrMul_matWord2 {A B : Matrix n n ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B)
    (w1 w2 : List Sym2) :
    reTrMul (matWord2 A B w1) (matWord2 A B w2) = trWord2 A B (w1.reverse ++ w2) := by
  simp [reTrMul, trWord2, matWord2_append, matWord2_conjTranspose hA hB]

private lemma reTrMul_sandA_matWord2 {R A B : Matrix n n ℂ}
    (hR : Rᴴ = R) (hR2 : R * R = A) (hA : Aᴴ = A) (hB : Bᴴ = B) (w1 w2 : List Sym2) :
    reTrMul (R * matWord2 A B w1 * R) (R * matWord2 A B w2 * R) =
      trWord2 A B (.A :: (w1.reverse ++ (.A :: w2))) := by
  unfold reTrMul trWord2
  have h1 : (R * matWord2 A B w1 * R)ᴴ * (R * matWord2 A B w2 * R) =
      ((R * matWord2 A B w1.reverse * R) * (R * matWord2 A B w2)) * R := by
    simp only [Matrix.conjTranspose_mul, hR, matWord2_conjTranspose hA hB, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  have h2 : R * ((R * matWord2 A B w1.reverse * R) * (R * matWord2 A B w2)) =
      (R * R) * (matWord2 A B w1.reverse * ((R * R) * matWord2 A B w2)) := by
    simp only [Matrix.mul_assoc]
  rw [h2, hR2]
  simp only [matWord2, evalSym2, matWord2_append]

private lemma evalAssocInt_addTermPoly2 {R A B : Matrix n n ℂ}
    (hR : Rᴴ = R) (hR2 : R * R = A) (hA : Aᴴ = A) (hB : Bᴴ = B)
    (scale : ℤ) (sandA : Bool) (c1 : ℤ) (w1 : List Sym2)
    (qs : List (ℤ × List Sym2)) (acc : List (List Sym2 × ℤ)) :
    evalAssocInt (trWord2 A B) (addTermPoly2 scale sandA c1 w1 qs acc) =
      evalAssocInt (trWord2 A B) acc +
        (scale : ℝ) * (c1 : ℝ) *
          (if sandA then reTrMul (R * matWord2 A B w1 * R) (R * evalPoly2 A B qs * R)
           else reTrMul (matWord2 A B w1) (evalPoly2 A B qs)) := by
  induction qs generalizing acc with
  | nil => cases sandA <;> simp [addTermPoly2, evalPoly2, reTrMul_zero_right]
  | cons cw2 qs ih =>
    rcases cw2 with ⟨c2, w2⟩
    simp only [addTermPoly2]
    rw [ih, evalAssocInt_assocAddInt]
    cases sandA with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalPoly2, reTrMul_add_right]
      have htr := trWord2_eq_canon2 hA hB (w1.reverse ++ w2)
      have hrm := reTrMul_matWord2 hA hB w1 w2
      have hsc : reTrMul (matWord2 A B w1) ((c2 : ℂ) • matWord2 A B w2) =
          (c2 : ℝ) * reTrMul (matWord2 A B w1) (matWord2 A B w2) := by
        simpa using reTrMul_smul_real_right (c2 : ℝ) (matWord2 A B w1) (matWord2 A B w2)
      rw [hsc, hrm, htr]; push_cast; ring
    | true =>
      simp only [↓reduceIte, evalPoly2, Matrix.mul_add, Matrix.add_mul, reTrMul_add_right]
      have htr := trWord2_eq_canon2 hA hB (.A :: (w1.reverse ++ (.A :: w2)))
      have hrm := reTrMul_sandA_matWord2 hR hR2 hA hB w1 w2
      have hsc : reTrMul (R * matWord2 A B w1 * R) (R * ((c2 : ℂ) • matWord2 A B w2) * R) =
          (c2 : ℝ) * reTrMul (R * matWord2 A B w1 * R) (R * matWord2 A B w2 * R) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        simpa using reTrMul_smul_real_right (c2 : ℝ)
          (R * matWord2 A B w1 * R) (R * matWord2 A B w2 * R)
      rw [hsc, hrm, htr]; push_cast; ring

lemma evalAssocInt_addPolyPair2 {R A B : Matrix n n ℂ}
    (hR : Rᴴ = R) (hR2 : R * R = A) (hA : Aᴴ = A) (hB : Bᴴ = B)
    (scale : ℤ) (sandA : Bool)
    (p q : List (ℤ × List Sym2)) (acc : List (List Sym2 × ℤ)) :
    evalAssocInt (trWord2 A B) (addPolyPair2 scale sandA p q acc) =
      evalAssocInt (trWord2 A B) acc +
        (scale : ℝ) * (if sandA then reTrMul (R * evalPoly2 A B p * R) (R * evalPoly2 A B q * R)
                       else reTrMul (evalPoly2 A B p) (evalPoly2 A B q)) := by
  induction p generalizing acc with
  | nil => cases sandA <;> simp [addPolyPair2, evalPoly2, reTrMul_zero_left]
  | cons cw1 ps ih =>
    rcases cw1 with ⟨c1, w1⟩
    simp only [addPolyPair2]
    rw [ih, evalAssocInt_addTermPoly2 hR hR2 hA hB scale sandA c1 w1 q]
    cases sandA with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalPoly2, reTrMul_add_left]
      have hsc : reTrMul ((c1 : ℂ) • matWord2 A B w1) (evalPoly2 A B q) =
          (c1 : ℝ) * reTrMul (matWord2 A B w1) (evalPoly2 A B q) := by
        simpa using reTrMul_smul_real_left (c1 : ℝ) (matWord2 A B w1) (evalPoly2 A B q)
      rw [hsc]; ring
    | true =>
      simp only [↓reduceIte, evalPoly2, Matrix.mul_add, Matrix.add_mul, reTrMul_add_left]
      have hsc : reTrMul (R * ((c1 : ℂ) • matWord2 A B w1) * R) (R * evalPoly2 A B q * R) =
          (c1 : ℝ) * reTrMul (R * matWord2 A B w1 * R) (R * evalPoly2 A B q * R) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        simpa using reTrMul_smul_real_left (c1 : ℝ)
          (R * matWord2 A B w1 * R) (R * evalPoly2 A B q * R)
      rw [hsc]; ring

private lemma reTrMul_matWord3 {A P M : Matrix n n ℂ}
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (w1 w2 : List Sym3) :
    reTrMul (matWord3 A P M w1) (matWord3 A P M w2) = trWord3 A P M (w1.reverse ++ w2) := by
  simp [reTrMul, trWord3, matWord3_append, matWord3_conjTranspose hA hP hM]

private lemma reTrMul_sand3_matWord3 {R S A P M : Matrix n n ℂ} {sQ : Sym3}
    (hR : Rᴴ = R) (hS : Sᴴ = S) (hR2 : R * R = A) (hS2 : S * S = evalSym3 A P M sQ)
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (w1 w2 : List Sym3) :
    reTrMul (R * matWord3 A P M w1 * S) (R * matWord3 A P M w2 * S) =
      trWord3 A P M (sQ :: (w1.reverse ++ (.A :: w2))) := by
  unfold reTrMul trWord3
  have h1 : (R * matWord3 A P M w1 * S)ᴴ * (R * matWord3 A P M w2 * S) =
      ((S * matWord3 A P M w1.reverse * R) * (R * matWord3 A P M w2)) * S := by
    simp only [Matrix.conjTranspose_mul, hR, hS, matWord3_conjTranspose hA hP hM, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  have h2 : S * ((S * matWord3 A P M w1.reverse * R) * (R * matWord3 A P M w2)) =
      (S * S) * (matWord3 A P M w1.reverse * ((R * R) * matWord3 A P M w2)) := by
    simp only [Matrix.mul_assoc]
  rw [h2, hS2, hR2]
  simp only [matWord3, evalSym3, matWord3_append]

private lemma evalAssocInt_addTermPoly3 {R S A P M : Matrix n n ℂ}
    (hR : Rᴴ = R) (hS : Sᴴ = S) (hR2 : R * R = A)
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (hPM : P * M = 0) (hMP : M * P = 0)
    (scale : ℤ) (sandQ : Option Sym3)
    (hS2 : ∀ sQ, sandQ = some sQ → S * S = evalSym3 A P M sQ) (c1 : ℤ) (w1 : List Sym3)
    (qs : List (ℤ × List Sym3)) (acc : List (List Sym3 × ℤ)) :
    evalAssocInt (trWord3 A P M) (addTermPoly3 scale sandQ c1 w1 qs acc) =
      evalAssocInt (trWord3 A P M) acc +
        (scale : ℝ) * (c1 : ℝ) *
          (match sandQ with
            | none => reTrMul (matWord3 A P M w1) (evalPoly3 A P M qs)
            | some _ => reTrMul (R * matWord3 A P M w1 * S) (R * evalPoly3 A P M qs * S)) := by
  induction qs generalizing acc with
  | nil => cases sandQ <;> simp [addTermPoly3, evalPoly3, reTrMul_zero_right]
  | cons cw2 qs ih =>
    rcases cw2 with ⟨c2, w2⟩
    simp only [addTermPoly3]
    rw [ih]
    cases sandQ with
    | none =>
      simp only [evalPoly3, reTrMul_add_right]
      have htr := trWord3_eq_canon3 hA hP hM hPM hMP (w1.reverse ++ w2)
      have hrm := reTrMul_matWord3 hA hP hM w1 w2
      have hsc : reTrMul (matWord3 A P M w1) ((c2 : ℂ) • matWord3 A P M w2) =
          (c2 : ℝ) * reTrMul (matWord3 A P M w1) (matWord3 A P M w2) := by
        simpa using reTrMul_smul_real_right (c2 : ℝ) (matWord3 A P M w1) (matWord3 A P M w2)
      cases hc : canonWord3 (w1.reverse ++ w2) with
      | none => rw [hc] at htr; rw [hsc, hrm, htr]; ring
      | some cw => rw [hc] at htr; rw [evalAssocInt_assocAddInt, hsc, hrm, htr]; push_cast; ring
    | some sQ =>
      simp only [evalPoly3, Matrix.mul_add, Matrix.add_mul, reTrMul_add_right]
      have htr := trWord3_eq_canon3 hA hP hM hPM hMP (sQ :: (w1.reverse ++ (.A :: w2)))
      have hrm := reTrMul_sand3_matWord3 hR hS hR2 (hS2 sQ rfl) hA hP hM w1 w2
      have hsc : reTrMul (R * matWord3 A P M w1 * S) (R * ((c2 : ℂ) • matWord3 A P M w2) * S) =
          (c2 : ℝ) * reTrMul (R * matWord3 A P M w1 * S) (R * matWord3 A P M w2 * S) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        simpa using reTrMul_smul_real_right (c2 : ℝ)
          (R * matWord3 A P M w1 * S) (R * matWord3 A P M w2 * S)
      cases hc : canonWord3 (sQ :: (w1.reverse ++ (.A :: w2))) with
      | none => rw [hc] at htr; rw [hsc, hrm, htr]; ring
      | some cw => rw [hc] at htr; rw [evalAssocInt_assocAddInt, hsc, hrm, htr]; push_cast; ring

lemma evalAssocInt_addPolyPair3 {R S A P M : Matrix n n ℂ}
    (hR : Rᴴ = R) (hS : Sᴴ = S) (hR2 : R * R = A)
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (hPM : P * M = 0) (hMP : M * P = 0)
    (scale : ℤ) (sandQ : Option Sym3)
    (hS2 : ∀ sQ, sandQ = some sQ → S * S = evalSym3 A P M sQ)
    (p q : List (ℤ × List Sym3)) (acc : List (List Sym3 × ℤ)) :
    evalAssocInt (trWord3 A P M) (addPolyPair3 scale sandQ p q acc) =
      evalAssocInt (trWord3 A P M) acc +
        (scale : ℝ) * (match sandQ with
          | none => reTrMul (evalPoly3 A P M p) (evalPoly3 A P M q)
          | some _ => reTrMul (R * evalPoly3 A P M p * S) (R * evalPoly3 A P M q * S)) := by
  induction p generalizing acc with
  | nil => cases sandQ <;> simp [addPolyPair3, evalPoly3, reTrMul_zero_left]
  | cons cw1 ps ih =>
    rcases cw1 with ⟨c1, w1⟩
    simp only [addPolyPair3]
    rw [ih, evalAssocInt_addTermPoly3 hR hS hR2 hA hP hM hPM hMP scale sandQ hS2 c1 w1 q]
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
        simpa using reTrMul_smul_real_left (c1 : ℝ)
          (R * matWord3 A P M w1 * S) (R * evalPoly3 A P M q * S)
      rw [hsc]; ring

def addGramRow2 (scale : ℤ) (sandA : Bool) (pi : List (ℤ × List Sym2)) :
    List ℤ → List (List (ℤ × List Sym2)) → List (List Sym2 × ℤ) → List (List Sym2 × ℤ)
  | [], _, acc => acc
  | _, [], acc => acc
  | xij :: xs, pj :: pjs, acc =>
    addGramRow2 scale sandA pi xs pjs (addPolyPair2 (scale * xij) sandA pi pj acc)

def addGramBlock2Aux (scale : ℤ) (sandA : Bool) (basis : List (List (ℤ × List Sym2))) :
    List (List ℤ) → List (List (ℤ × List Sym2)) → List (List Sym2 × ℤ) → List (List Sym2 × ℤ)
  | [], _, acc => acc
  | _, [], acc => acc
  | row :: rows, pi :: pis, acc =>
    addGramBlock2Aux scale sandA basis rows pis (addGramRow2 scale sandA pi row basis acc)

def addGramBlock2 (scale : ℤ) (sandA : Bool) (X : List (List ℤ))
    (basis : List (List (ℤ × List Sym2))) (acc : List (List Sym2 × ℤ)) : List (List Sym2 × ℤ) :=
  addGramBlock2Aux scale sandA basis X basis acc

lemma evalAssocInt_addGramBlock2 {R A B : Matrix n n ℂ}
    (hR : Rᴴ = R) (hR2 : R * R = A) (hA : Aᴴ = A) (hB : Bᴴ = B)
    (scale : ℤ) (sandA : Bool) (X : List (List ℤ)) (basis : List (List (ℤ × List Sym2)))
    (acc : List (List Sym2 × ℤ)) :
    let evalB : List (ℤ × List Sym2) → Matrix n n ℂ := fun p =>
      if sandA then R * evalPoly2 A B p * R else evalPoly2 A B p
    evalAssocInt (trWord2 A B) (addGramBlock2 scale sandA X basis acc) =
      evalAssocInt (trWord2 A B) acc + (scale : ℝ) * gramForm X (basis.map evalB) := by
  intro evalB
  have hrow : ∀ (pi : List (ℤ × List Sym2)) (row : List ℤ) (bs : List (List (ℤ × List Sym2)))
      (a0 : List (List Sym2 × ℤ)),
      evalAssocInt (trWord2 A B) (addGramRow2 scale sandA pi row bs a0) =
        evalAssocInt (trWord2 A B) a0 +
          (scale : ℝ) * reTrMul (evalB pi) (matLinCombInt row (bs.map evalB)) := by
    intro pi row
    induction row with
    | nil => intro bs a0; simp [addGramRow2, matLinCombInt, reTrMul_zero_right]
    | cons xij xs ihr =>
      intro bs a0
      cases bs with
      | nil => simp [addGramRow2, matLinCombInt, reTrMul_zero_right]
      | cons pj pjs =>
        simp only [addGramRow2, List.map_cons, matLinCombInt, reTrMul_add_right]
        rw [ihr, evalAssocInt_addPolyPair2 hR hR2 hA hB]
        have hsc : reTrMul (evalB pi) ((xij : ℂ) • evalB pj) =
            (xij : ℝ) * reTrMul (evalB pi) (evalB pj) := by
          simpa using reTrMul_smul_real_right (xij : ℝ) (evalB pi) (evalB pj)
        rw [hsc]
        cases sandA <;> simp only [evalB, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
  have haux : ∀ (rows : List (List ℤ)) (pis : List (List (ℤ × List Sym2)))
      (a0 : List (List Sym2 × ℤ)),
      evalAssocInt (trWord2 A B) (addGramBlock2Aux scale sandA basis rows pis a0) =
        evalAssocInt (trWord2 A B) a0 +
          (scale : ℝ) * gramFormAux (basis.map evalB) rows (pis.map evalB) := by
    intro rows
    induction rows with
    | nil => intro pis a0; simp [addGramBlock2Aux, gramFormAux]
    | cons row rs ih =>
      intro pis a0
      cases pis with
      | nil => simp [addGramBlock2Aux, gramFormAux]
      | cons pi ps =>
        simp only [addGramBlock2Aux, List.map_cons, gramFormAux]
        rw [ih, hrow]; ring
  exact haux X basis acc

def addGramRow3 (scale : ℤ) (sandQ : Option Sym3) (pi : List (ℤ × List Sym3)) :
    List ℤ → List (List (ℤ × List Sym3)) → List (List Sym3 × ℤ) → List (List Sym3 × ℤ)
  | [], _, acc => acc
  | _, [], acc => acc
  | xij :: xs, pj :: pjs, acc =>
    addGramRow3 scale sandQ pi xs pjs (addPolyPair3 (scale * xij) sandQ pi pj acc)

def addGramBlock3Aux (scale : ℤ) (sandQ : Option Sym3) (basis : List (List (ℤ × List Sym3))) :
    List (List ℤ) → List (List (ℤ × List Sym3)) → List (List Sym3 × ℤ) → List (List Sym3 × ℤ)
  | [], _, acc => acc
  | _, [], acc => acc
  | row :: rows, pi :: pis, acc =>
    addGramBlock3Aux scale sandQ basis rows pis (addGramRow3 scale sandQ pi row basis acc)

def addGramBlock3 (scale : ℤ) (sandQ : Option Sym3) (X : List (List ℤ))
    (basis : List (List (ℤ × List Sym3))) (acc : List (List Sym3 × ℤ)) : List (List Sym3 × ℤ) :=
  addGramBlock3Aux scale sandQ basis X basis acc

lemma evalAssocInt_addGramBlock3 {R S A P M : Matrix n n ℂ}
    (hR : Rᴴ = R) (hS : Sᴴ = S) (hR2 : R * R = A)
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (hPM : P * M = 0) (hMP : M * P = 0)
    (scale : ℤ) (sandQ : Option Sym3)
    (hS2 : ∀ sQ, sandQ = some sQ → S * S = evalSym3 A P M sQ)
    (X : List (List ℤ)) (basis : List (List (ℤ × List Sym3))) (acc : List (List Sym3 × ℤ)) :
    let evalB : List (ℤ × List Sym3) → Matrix n n ℂ := fun p =>
      match sandQ with
      | none => evalPoly3 A P M p
      | some _ => R * evalPoly3 A P M p * S
    evalAssocInt (trWord3 A P M) (addGramBlock3 scale sandQ X basis acc) =
      evalAssocInt (trWord3 A P M) acc + (scale : ℝ) * gramForm X (basis.map evalB) := by
  intro evalB
  have hrow : ∀ (pi : List (ℤ × List Sym3)) (row : List ℤ) (bs : List (List (ℤ × List Sym3)))
      (a0 : List (List Sym3 × ℤ)),
      evalAssocInt (trWord3 A P M) (addGramRow3 scale sandQ pi row bs a0) =
        evalAssocInt (trWord3 A P M) a0 +
          (scale : ℝ) * reTrMul (evalB pi) (matLinCombInt row (bs.map evalB)) := by
    intro pi row
    induction row with
    | nil => intro bs a0; simp [addGramRow3, matLinCombInt, reTrMul_zero_right]
    | cons xij xs ihr =>
      intro bs a0
      cases bs with
      | nil => simp [addGramRow3, matLinCombInt, reTrMul_zero_right]
      | cons pj pjs =>
        simp only [addGramRow3, List.map_cons, matLinCombInt, reTrMul_add_right]
        rw [ihr, evalAssocInt_addPolyPair3 hR hS hR2 hA hP hM hPM hMP _ _ hS2]
        have hsc : reTrMul (evalB pi) ((xij : ℂ) • evalB pj) =
            (xij : ℝ) * reTrMul (evalB pi) (evalB pj) := by
          simpa using reTrMul_smul_real_right (xij : ℝ) (evalB pi) (evalB pj)
        rw [hsc]
        cases sandQ <;> simp only [evalB] <;> push_cast <;> ring
  have haux : ∀ (rows : List (List ℤ)) (pis : List (List (ℤ × List Sym3)))
      (a0 : List (List Sym3 × ℤ)),
      evalAssocInt (trWord3 A P M) (addGramBlock3Aux scale sandQ basis rows pis a0) =
        evalAssocInt (trWord3 A P M) a0 +
          (scale : ℝ) * gramFormAux (basis.map evalB) rows (pis.map evalB) := by
    intro rows
    induction rows with
    | nil => intro pis a0; simp [addGramBlock3Aux, gramFormAux]
    | cons row rs ih =>
      intro pis a0
      cases pis with
      | nil => simp [addGramBlock3Aux, gramFormAux]
      | cons pi ps =>
        simp only [addGramBlock3Aux, List.map_cons, gramFormAux]
        rw [ih, hrow]; ring
  exact haux X basis acc

end OrbitBridge

/-! ## Section 3: Non-Vacuity Witnesses -/

example : trWord3 (1 : Matrix (Fin 2) (Fin 2) ℂ) !![(1 : ℂ), 0; 0, 0] !![(0 : ℂ), 0; 0, 1]
    [.P, .A, .M] = 0 := by
  have hA : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 := by simp
  have hP : (!![(1 : ℂ), 0; 0, 0])ᴴ = !![(1 : ℂ), 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hM : (!![(0 : ℂ), 0; 0, 1])ᴴ = !![(0 : ℂ), 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hPM : (!![(1 : ℂ), 0; 0, 0]) * !![(0 : ℂ), 0; 0, 1] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hMP : (!![(0 : ℂ), 0; 0, 1]) * !![(1 : ℂ), 0; 0, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hc : canonWord3 [.P, .A, .M] = none := by decide
  rw [trWord3_eq_canon3 hA hP hM hPM hMP, hc]

end MatrixInequalities
