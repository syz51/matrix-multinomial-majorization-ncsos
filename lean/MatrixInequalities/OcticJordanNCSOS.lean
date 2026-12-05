import MatrixInequalities.NCSOSWordAlgebra

/-!
# Coordinate-Free All-`n` Octic `831/10000` Jordan-Split NC-SOS Inequality 

Certifies the all-`n` Jordan-split octic `831/10000` NC-SOS inequality:
For every finite `n`, every positive semidefinite `A ≥ 0`, and every Hermitian `B`,
`(831/10000) Re tr(A⁸) ≤ ‖(A + i B)⁴‖_F²` (`0.0984%` from the exact `3 × 3` optimum `c₄*(3)`)
via `5` Bareiss-certified integer Gram blocks (`52` squares) over the spectral Jordan split
`B = P - M` (`P, M ≥ 0`, `P * M = M * P = 0`).
-/

open scoped Matrix BigOperators ComplexOrder

universe u

namespace MatrixInequalities

namespace OcticJordanEngine

private def encSym3 : Sym3 → Nat
  | .A => 1
  | .P => 2
  | .M => 3

private def encWord3 : List Sym3 → Nat
  | [] => 0
  | s :: rest => encSym3 s + 4 * encWord3 rest

private inductive WordTree where
  | empty : WordTree
  | node (key : Nat) (word : List Sym3) (val : ℤ) (left right : WordTree) : WordTree

private def treeAdd (k : Nat) (w : List Sym3) (v : ℤ) : WordTree → WordTree
  | .empty => if v == 0 then .empty else .node k w v .empty .empty
  | .node k' w' v' l r =>
    if k < k' then .node k' w' v' (treeAdd k w v l) r
    else if k' < k then .node k' w' v' l (treeAdd k w v r)
    else if w == w' then .node k' w' (v' + v) l r
    else .node k' w' v' (treeAdd k w v l) r

private def treeAllZero : WordTree → Bool
  | .empty => true
  | .node _ _ v l r => (v == 0) && treeAllZero l && treeAllZero r

private noncomputable def evalTree (f : List Sym3 → ℝ) : WordTree → ℝ
  | .empty => 0
  | .node _ w v l r => (v : ℝ) * f w + evalTree f l + evalTree f r

private lemma evalTree_treeAdd (f : List Sym3 → ℝ) (k : Nat) (w : List Sym3) (v : ℤ) :
    ∀ t : WordTree, evalTree f (treeAdd k w v t) = (v : ℝ) * f w + evalTree f t
  | .empty => by
    simp only [treeAdd]
    by_cases hv : v == 0
    · simp only [hv, ↓reduceIte, evalTree]
      have h0 : v = 0 := by simpa using hv
      subst h0; simp
    · simp [hv, evalTree]
  | .node k' w' v' l r => by
    simp only [treeAdd]
    by_cases h1 : k < k'
    · simp only [h1, ↓reduceIte, evalTree, evalTree_treeAdd f k w v l]; ring
    · simp only [h1, ↓reduceIte]
      by_cases h2 : k' < k
      · simp only [h2, ↓reduceIte, evalTree, evalTree_treeAdd f k w v r]; ring
      · simp only [h2, ↓reduceIte]
        by_cases hw : w == w'
        · simp only [hw, ↓reduceIte, evalTree, Int.cast_add]
          have heq : w = w' := by simpa using hw
          subst heq; ring
        · simp only [hw, Bool.false_eq_true, ↓reduceIte, evalTree, evalTree_treeAdd f k w v l]; ring

private lemma evalTree_zero_of_allZero (f : List Sym3 → ℝ) :
    ∀ t : WordTree, treeAllZero t = true → evalTree f t = 0
  | .empty, _ => rfl
  | .node _ _ v l r, h => by
    simp only [treeAllZero, Bool.and_eq_true, beq_iff_eq] at h
    simp [evalTree, h.1.1, evalTree_zero_of_allZero f l h.1.2, evalTree_zero_of_allZero f r h.2]

private def addTermTree3 (scale : ℤ) (sandQ : Option Sym3) (c1 : ℤ) (w1 : List Sym3) :
    List (ℤ × List Sym3) → WordTree → WordTree
  | [], acc => acc
  | (c2, w2) :: qs, acc =>
    let w := match sandQ with
      | none => w1.reverse ++ w2
      | some sQ => sQ :: (w1.reverse ++ (.A :: w2))
    let acc' := match canonWord3 w with
      | none => acc
      | some cw => treeAdd (encWord3 cw) cw (scale * c1 * c2) acc
    addTermTree3 scale sandQ c1 w1 qs acc'

private def addPolyPairTree3 (scale : ℤ) (sandQ : Option Sym3) :
    List (ℤ × List Sym3) → List (ℤ × List Sym3) → WordTree → WordTree
  | [], _, acc => acc
  | (c1, w1) :: ps, q, acc =>
    addPolyPairTree3 scale sandQ ps q (addTermTree3 scale sandQ c1 w1 q acc)

private def addGramRowTree3 (scale : ℤ) (sandQ : Option Sym3) (p1 : List (ℤ × List Sym3)) :
    List ℤ → List (List (ℤ × List Sym3)) → WordTree → WordTree
  | [], _, acc => acc
  | _, [], acc => acc
  | x :: xs, p2 :: ps, acc =>
    let acc' := if x == 0 then acc else addPolyPairTree3 (scale * x) sandQ p1 p2 acc
    addGramRowTree3 scale sandQ p1 xs ps acc'

private def addGramBlockTree3Aux (scale : ℤ) (sandQ : Option Sym3)
    (allB : List (List (ℤ × List Sym3))) :
    List (List ℤ) → List (List (ℤ × List Sym3)) → WordTree → WordTree
  | [], _, acc => acc
  | _, [], acc => acc
  | row :: rows, p1 :: ps, acc =>
    addGramBlockTree3Aux scale sandQ allB rows ps
      (addGramRowTree3 scale sandQ p1 row allB acc)

private def addGramBlockTree3 (scale : ℤ) (sandQ : Option Sym3)
    (X : List (List ℤ)) (B : List (List (ℤ × List Sym3))) (acc : WordTree) : WordTree :=
  addGramBlockTree3Aux scale sandQ B X B acc

section Bridge
variable {n : Type*} [Fintype n]

private def sandApply (R S : Matrix n n ℂ) (sandQ : Option Sym3) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  match sandQ with
  | none => X
  | some _ => R * X * S

private lemma reTrMul_int_left (c : ℤ) (M N : Matrix n n ℂ) :
    reTrMul ((c : ℂ) • M) N = (c : ℝ) * reTrMul M N := by
  simpa using reTrMul_smul_real_left (c : ℝ) M N

private lemma reTrMul_int_right (c : ℤ) (M N : Matrix n n ℂ) :
    reTrMul M ((c : ℂ) • N) = (c : ℝ) * reTrMul M N := by
  simpa using reTrMul_smul_real_right (c : ℝ) M N

private lemma sandApply_add (R S : Matrix n n ℂ) (sandQ : Option Sym3) (X Y : Matrix n n ℂ) :
    sandApply R S sandQ (X + Y) = sandApply R S sandQ X + sandApply R S sandQ Y := by
  cases sandQ <;> simp [sandApply, Matrix.mul_add, Matrix.add_mul]

private lemma sandApply_zero (R S : Matrix n n ℂ) (sandQ : Option Sym3) :
    sandApply R S sandQ 0 = 0 := by
  cases sandQ <;> simp [sandApply]

variable [DecidableEq n]

private lemma reTrMul_matWord3' {A P M : Matrix n n ℂ}
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (w1 w2 : List Sym3) :
    reTrMul (matWord3 A P M w1) (matWord3 A P M w2) = trWord3 A P M (w1.reverse ++ w2) := by
  simp [reTrMul, trWord3, matWord3_append, matWord3_conjTranspose hA hP hM]

private lemma reTrMul_sand3_matWord3' {R S A P M : Matrix n n ℂ} {sQ : Sym3}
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

private lemma evalTree_addTermTree3 {A P M R S : Matrix n n ℂ}
    (hR : Rᴴ = R) (hS : Sᴴ = S) (hR2 : R * R = A)
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (hPM : P * M = 0) (hMP : M * P = 0)
    (scale : ℤ) (sandQ : Option Sym3) (hS2 : ∀ sQ, sandQ = some sQ → S * S = evalSym3 A P M sQ)
    (c1 : ℤ) (w1 : List Sym3) :
    ∀ (q : List (ℤ × List Sym3)) (acc : WordTree),
    evalTree (trWord3 A P M) (addTermTree3 scale sandQ c1 w1 q acc) =
      (scale : ℝ) * reTrMul
        (sandApply R S sandQ ((c1 : ℂ) • matWord3 A P M w1))
        (sandApply R S sandQ (evalPoly3 A P M q)) +
      evalTree (trWord3 A P M) acc
  | [], acc => by simp [addTermTree3, evalPoly3, sandApply_zero, reTrMul_zero_right]
  | (c2, w2) :: qs, acc => by
    simp only [addTermTree3]
    rw [evalTree_addTermTree3 hR hS hR2 hA hP hM hPM hMP scale sandQ hS2 c1 w1 qs]
    cases sandQ with
    | none =>
      simp only [sandApply, evalPoly3, reTrMul_add_right]
      have htr := trWord3_eq_canon3 hA hP hM hPM hMP (w1.reverse ++ w2)
      have hrm := reTrMul_matWord3' hA hP hM w1 w2
      have hsc : reTrMul ((c1 : ℂ) • matWord3 A P M w1) ((c2 : ℂ) • matWord3 A P M w2) =
          (c1 : ℝ) * (c2 : ℝ) * reTrMul (matWord3 A P M w1) (matWord3 A P M w2) := by
        rw [reTrMul_int_left, reTrMul_int_right]; ring
      cases hc : canonWord3 (w1.reverse ++ w2) with
      | none => rw [hc] at htr; rw [hsc, hrm, htr]; ring
      | some cw => rw [hc] at htr; rw [evalTree_treeAdd, hsc, hrm, htr]; push_cast; ring
    | some sQ =>
      simp only [sandApply, evalPoly3, Matrix.mul_add, Matrix.add_mul, reTrMul_add_right]
      have htr := trWord3_eq_canon3 hA hP hM hPM hMP (sQ :: (w1.reverse ++ (.A :: w2)))
      have hrm := reTrMul_sand3_matWord3' hR hS hR2 (hS2 sQ rfl) hA hP hM w1 w2
      have hsc : reTrMul (R * ((c1 : ℂ) • matWord3 A P M w1) * S)
          (R * ((c2 : ℂ) • matWord3 A P M w2) * S) =
          (c1 : ℝ) * (c2 : ℝ) * reTrMul (R * matWord3 A P M w1 * S) (R * matWord3 A P M w2 * S) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          reTrMul_int_left, reTrMul_int_right]; ring
      cases hc : canonWord3 (sQ :: (w1.reverse ++ (.A :: w2))) with
      | none => rw [hc] at htr; rw [hsc, hrm, htr]; ring
      | some cw => rw [hc] at htr; rw [evalTree_treeAdd, hsc, hrm, htr]; push_cast; ring

private lemma evalTree_addPolyPairTree3 {A P M R S : Matrix n n ℂ}
    (hR : Rᴴ = R) (hS : Sᴴ = S) (hR2 : R * R = A)
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (hPM : P * M = 0) (hMP : M * P = 0)
    (scale : ℤ) (sandQ : Option Sym3) (hS2 : ∀ sQ, sandQ = some sQ → S * S = evalSym3 A P M sQ) :
    ∀ (p q : List (ℤ × List Sym3)) (acc : WordTree),
    evalTree (trWord3 A P M) (addPolyPairTree3 scale sandQ p q acc) =
      (scale : ℝ) * reTrMul
        (sandApply R S sandQ (evalPoly3 A P M p))
        (sandApply R S sandQ (evalPoly3 A P M q)) +
      evalTree (trWord3 A P M) acc
  | [], _, acc => by simp [addPolyPairTree3, evalPoly3, sandApply_zero, reTrMul_zero_left]
  | (c1, w1) :: ps, q, acc => by
    simp only [addPolyPairTree3]
    rw [evalTree_addPolyPairTree3 hR hS hR2 hA hP hM hPM hMP scale sandQ hS2 ps q,
        evalTree_addTermTree3 hR hS hR2 hA hP hM hPM hMP scale sandQ hS2 c1 w1 q]
    simp only [evalPoly3, sandApply_add, reTrMul_add_left]; ring

private lemma evalTree_addGramRowTree3 {A P M R S : Matrix n n ℂ}
    (hR : Rᴴ = R) (hS : Sᴴ = S) (hR2 : R * R = A)
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (hPM : P * M = 0) (hMP : M * P = 0)
    (scale : ℤ) (sandQ : Option Sym3) (hS2 : ∀ sQ, sandQ = some sQ → S * S = evalSym3 A P M sQ)
    (p1 : List (ℤ × List Sym3)) :
    ∀ (row : List ℤ) (ps : List (List (ℤ × List Sym3))) (acc : WordTree),
    evalTree (trWord3 A P M) (addGramRowTree3 scale sandQ p1 row ps acc) =
      (scale : ℝ) * reTrMul
        (sandApply R S sandQ (evalPoly3 A P M p1))
        (matLinCombInt row (ps.map (fun p => sandApply R S sandQ (evalPoly3 A P M p)))) +
      evalTree (trWord3 A P M) acc
  | [], _, acc => by simp [addGramRowTree3, matLinCombInt, reTrMul_zero_right]
  | _ :: _, [], acc => by simp [addGramRowTree3, matLinCombInt, reTrMul_zero_right]
  | x :: xs, p2 :: ps, acc => by
    simp only [addGramRowTree3, List.map_cons, matLinCombInt]
    rw [evalTree_addGramRowTree3 hR hS hR2 hA hP hM hPM hMP scale sandQ hS2 p1 xs ps]
    by_cases hx : x == 0
    · have h0 : x = 0 := by simpa using hx
      subst h0; simp
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      rw [evalTree_addPolyPairTree3 hR hS hR2 hA hP hM hPM hMP (scale * x) sandQ hS2 p1 p2]
      simp only [reTrMul_add_right, reTrMul_int_right, Int.cast_mul]; ring

private lemma evalTree_addGramBlockTree3 {A P M R S : Matrix n n ℂ}
    (hR : Rᴴ = R) (hS : Sᴴ = S) (hR2 : R * R = A)
    (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) (hPM : P * M = 0) (hMP : M * P = 0)
    (scale : ℤ) (sandQ : Option Sym3) (hS2 : ∀ sQ, sandQ = some sQ → S * S = evalSym3 A P M sQ)
    (X : List (List ℤ)) (B : List (List (ℤ × List Sym3))) (acc : WordTree) :
    evalTree (trWord3 A P M) (addGramBlockTree3 scale sandQ X B acc) =
      (scale : ℝ) * gramForm X (B.map (fun p => sandApply R S sandQ (evalPoly3 A P M p))) +
      evalTree (trWord3 A P M) acc := by
  have haux : ∀ (rows : List (List ℤ)) (ps : List (List (ℤ × List Sym3))) (a : WordTree),
      evalTree (trWord3 A P M) (addGramBlockTree3Aux scale sandQ B rows ps a) =
      (scale : ℝ) * gramFormAux (B.map (fun p => sandApply R S sandQ (evalPoly3 A P M p)))
        rows (ps.map (fun p => sandApply R S sandQ (evalPoly3 A P M p))) +
      evalTree (trWord3 A P M) a := by
    intro rows
    induction rows with
    | nil => intro ps a; simp [addGramBlockTree3Aux, gramFormAux]
    | cons row rows ih =>
      intro ps a
      cases ps with
      | nil => simp [addGramBlockTree3Aux, gramFormAux]
      | cons p1 ps =>
        simp only [addGramBlockTree3Aux, List.map_cons, gramFormAux]
        rw [ih ps, evalTree_addGramRowTree3 hR hS hR2 hA hP hM hPM hMP scale sandQ hS2 p1 row B]
        ring
  exact haux X B acc

end Bridge

def x4_3 : List (ℤ × List Sym3) := [(1, [.A, .A, .A, .A]), (-1, [.A, .A, .M, .M]), (-1, [.A, .A, .P, .P]), (-1, [.A, .M, .A, .M]), (1, [.A, .M, .A, .P]), (-1, [.A, .M, .M, .A]), (1, [.A, .P, .A, .M]), (-1, [.A, .P, .A, .P]), (-1, [.A, .P, .P, .A]), (-1, [.M, .A, .A, .M]), (1, [.M, .A, .A, .P]), (-1, [.M, .A, .M, .A]), (1, [.M, .A, .P, .A]), (-1, [.M, .M, .A, .A]), (1, [.M, .M, .M, .M]), (1, [.P, .A, .A, .M]), (-1, [.P, .A, .A, .P]), (1, [.P, .A, .M, .A]), (-1, [.P, .A, .P, .A]), (-1, [.P, .P, .A, .A]), (1, [.P, .P, .P, .P])]
def y4_3 : List (ℤ × List Sym3) := [(-1, [.A, .A, .A, .M]), (1, [.A, .A, .A, .P]), (-1, [.A, .A, .M, .A]), (1, [.A, .A, .P, .A]), (-1, [.A, .M, .A, .A]), (1, [.A, .M, .M, .M]), (1, [.A, .P, .A, .A]), (-1, [.A, .P, .P, .P]), (-1, [.M, .A, .A, .A]), (1, [.M, .A, .M, .M]), (1, [.M, .A, .P, .P]), (1, [.M, .M, .A, .M]), (-1, [.M, .M, .A, .P]), (1, [.M, .M, .M, .A]), (1, [.P, .A, .A, .A]), (-1, [.P, .A, .M, .M]), (-1, [.P, .A, .P, .P]), (1, [.P, .P, .A, .M]), (-1, [.P, .P, .A, .P]), (-1, [.P, .P, .P, .A])]

def jblk0_B : List (List (ℤ × List Sym3)) := [[(1, [.A, .A, .A, .A])], [(1, [.A, .A, .A, .P]), (1, [.P, .A, .A, .A]), (1, [.A, .A, .A, .M]), (1, [.M, .A, .A, .A])], [(1, [.A, .A, .P, .A]), (1, [.A, .P, .A, .A]), (1, [.A, .A, .M, .A]), (1, [.A, .M, .A, .A])], [(1, [.A, .A, .P, .P]), (1, [.P, .P, .A, .A]), (1, [.A, .A, .M, .M]), (1, [.M, .M, .A, .A])], [(1, [.A, .P, .A, .P]), (1, [.P, .A, .P, .A]), (1, [.A, .M, .A, .M]), (1, [.M, .A, .M, .A])], [(1, [.A, .P, .A, .M]), (1, [.M, .A, .P, .A]), (1, [.A, .M, .A, .P]), (1, [.P, .A, .M, .A])], [(1, [.A, .P, .P, .A]), (1, [.A, .M, .M, .A])], [(1, [.A, .P, .P, .P]), (1, [.P, .P, .P, .A]), (1, [.A, .M, .M, .M]), (1, [.M, .M, .M, .A])], [(1, [.P, .A, .A, .P]), (1, [.M, .A, .A, .M])], [(1, [.P, .A, .A, .M]), (1, [.M, .A, .A, .P])], [(1, [.P, .A, .P, .P]), (1, [.P, .P, .A, .P]), (1, [.M, .A, .M, .M]), (1, [.M, .M, .A, .M])], [(1, [.P, .A, .M, .M]), (1, [.M, .M, .A, .P]), (1, [.M, .A, .P, .P]), (1, [.P, .P, .A, .M])], [(1, [.P, .P, .P, .P]), (1, [.M, .M, .M, .M])]]
def jblk0_X : List (List ℤ) := [
  [29340800, -10192064, -14113384, 2660760, 18693696, 25600192, -30293856, -9726200, -3918272, -5988096, 1606496, 4174176, 1323456],
  [-10192064, 9720416, 12385762, -8230784, -30027424, -4885152, -10926560, 13107544, -9834752, 800960, 12689056, -548352, -6851488],
  [-14113384, 12385762, 20831168, -8690520, -46399676, -5994342, -25506048, 18762526, -9801504, 4839744, 14931920, -3358772, -9514368],
  [2660760, -8230784, -8690520, 25045816, 40514432, -18802592, 18527792, -32216718, 19181024, -142560, -23626336, 89376, 12040664],
  [18693696, -30027424, -46399676, 40514432, 150984320, -33930016, 87503328, -67302270, 45150496, -12808416, -61887168, 8917280, 35713632],
  [25600192, -4885152, -5994342, -18802592, -33930016, 61248288, -44499328, 20368331, -21771680, -2213376, 24514788, 1516288, -10961952],
  [-30293856, -10926560, -25506048, 18527792, 87503328, -44499328, 145696064, -30179424, 37612864, 817568, -46616294, -602016, 23967584],
  [-9726200, 13107544, 18762526, -32216718, -67302270, 20368331, -30179424, 47608208, -21754336, 7322144, 30621844, -5102144, -18164644],
  [-3918272, -9834752, -9801504, 19181024, 45150496, -21771680, 37612864, -21754336, 50236544, 6985248, -56896384, -4870240, 25665056],
  [-5988096, 800960, 4839744, -142560, -12808416, -2213376, 817568, 7322144, 6985248, 14954976, -2570496, -10469920, -2675552],
  [1606496, 12689056, 14931920, -23626336, -61887168, 24514788, -46616294, 30621844, -56896384, -2570496, 68000512, 1809664, -33262400],
  [4174176, -548352, -3358772, 89376, 8917280, 1516288, -602016, -5102144, -4870240, -10469920, 1809664, 7339616, 1854688],
  [1323456, -6851488, -9514368, 12040664, 35713632, -10961952, 23967584, -18164644, 25665056, -2675552, -33262400, 1854688, 18066560]
]
def jblk1_B : List (List (ℤ × List Sym3)) := [[(1, [.A, .A, .A, .P]), (-1, [.P, .A, .A, .A]), (1, [.A, .A, .A, .M]), (-1, [.M, .A, .A, .A])], [(1, [.A, .A, .P, .A]), (-1, [.A, .P, .A, .A]), (1, [.A, .A, .M, .A]), (-1, [.A, .M, .A, .A])], [(1, [.A, .A, .P, .P]), (-1, [.P, .P, .A, .A]), (1, [.A, .A, .M, .M]), (-1, [.M, .M, .A, .A])], [(1, [.A, .P, .A, .P]), (-1, [.P, .A, .P, .A]), (1, [.A, .M, .A, .M]), (-1, [.M, .A, .M, .A])], [(1, [.A, .P, .A, .M]), (-1, [.M, .A, .P, .A]), (1, [.A, .M, .A, .P]), (-1, [.P, .A, .M, .A])], [(1, [.A, .P, .P, .P]), (-1, [.P, .P, .P, .A]), (1, [.A, .M, .M, .M]), (-1, [.M, .M, .M, .A])], [(1, [.P, .A, .M, .M]), (-1, [.M, .M, .A, .P]), (1, [.M, .A, .P, .P]), (-1, [.P, .P, .A, .M])]]
def jblk1_X : List (List ℤ) := [
  [8162592, -7650746, 14546944, -22187072, -10476512, -17632032, 4015296],
  [-7650746, 22388992, -16407672, 17371178, 10084518, 22355170, -3906816],
  [14546944, -16407672, 69633728, -47396032, -27944864, -83621370, 9056800],
  [-22187072, 17371178, -47396032, 100680960, -1930016, 53196050, -9644992],
  [-10476512, 10084518, -27944864, -1930016, 47551648, 33658253, -4363392],
  [-17632032, 22355170, -83621370, 53196050, 33658253, 102914752, -12653448],
  [4015296, -3906816, 9056800, -9644992, -4363392, -12653448, 5568096]
]
def jblk2_B : List (List (ℤ × List Sym3)) := [[(1, [.A, .A, .A, .P]), (1, [.P, .A, .A, .A]), (-1, [.A, .A, .A, .M]), (-1, [.M, .A, .A, .A])], [(1, [.A, .A, .P, .A]), (1, [.A, .P, .A, .A]), (-1, [.A, .A, .M, .A]), (-1, [.A, .M, .A, .A])], [(1, [.A, .A, .P, .P]), (1, [.P, .P, .A, .A]), (-1, [.A, .A, .M, .M]), (-1, [.M, .M, .A, .A])], [(1, [.A, .P, .A, .P]), (1, [.P, .A, .P, .A]), (-1, [.A, .M, .A, .M]), (-1, [.M, .A, .M, .A])], [(1, [.A, .P, .A, .M]), (1, [.M, .A, .P, .A]), (-1, [.A, .M, .A, .P]), (-1, [.P, .A, .M, .A])], [(1, [.A, .P, .P, .A]), (-1, [.A, .M, .M, .A])], [(1, [.A, .P, .P, .P]), (1, [.P, .P, .P, .A]), (-1, [.A, .M, .M, .M]), (-1, [.M, .M, .M, .A])], [(1, [.P, .A, .A, .P]), (-1, [.M, .A, .A, .M])], [(1, [.P, .A, .P, .P]), (1, [.P, .P, .A, .P]), (-1, [.M, .A, .M, .M]), (-1, [.M, .M, .A, .M])], [(1, [.P, .A, .M, .M]), (1, [.M, .M, .A, .P]), (-1, [.M, .A, .P, .P]), (-1, [.P, .P, .A, .M])], [(1, [.P, .P, .P, .P]), (-1, [.M, .M, .M, .M])]]
def jblk2_X : List (List ℤ) := [
  [2821312, -1634833, -60080, -548000, 4732560, 870128, -2482176, -4467040, 4099088, -3979200, -1068624],
  [-1634833, 38025376, 5420636, -25077133, -31209584, -16490624, -8128831, -5152112, 3987526, -1005652, -404400],
  [-60080, 5420636, 13101676, 2826384, 2860592, 1011232, -18596816, 2480048, -5260784, -2682768, 4245936],
  [-548000, -25077133, 2826384, 31597488, 31242032, 9806240, -3146146, 8668832, -10117712, 745488, 4775152],
  [4732560, -31209584, 2860592, 31242032, 43874736, 12012656, -6116320, 2692320, -3363616, -4976144, 1833680],
  [870128, -16490624, 1011232, 9806240, 12012656, 12899232, -1886190, 3215984, -4001723, -500096, 2081472],
  [-2482176, -8128831, -18596816, -3146146, -6116320, -1886190, 29879320, 1938192, 3260128, 8525008, -5678464],
  [-4467040, -5152112, 2480048, 8668832, 2692320, 3215984, 1938192, 23230512, -24331200, 7042240, 9387024],
  [4099088, 3987526, -5260784, -10117712, -3363616, -4001723, 3260128, -24331200, 27639888, -5171392, -12446240],
  [-3979200, -1005652, -2682768, 745488, -4976144, -500096, 8525008, 7042240, -5171392, 8325360, 106832],
  [-1068624, -404400, 4245936, 4775152, 1833680, 2081472, -5678464, 9387024, -12446240, 106832, 6966720]
]
def jblk3_B : List (List (ℤ × List Sym3)) := [[(1, [.A, .A, .A, .P]), (-1, [.P, .A, .A, .A]), (-1, [.A, .A, .A, .M]), (1, [.M, .A, .A, .A])], [(1, [.A, .A, .P, .A]), (-1, [.A, .P, .A, .A]), (-1, [.A, .A, .M, .A]), (1, [.A, .M, .A, .A])], [(1, [.A, .A, .P, .P]), (-1, [.P, .P, .A, .A]), (-1, [.A, .A, .M, .M]), (1, [.M, .M, .A, .A])], [(1, [.A, .P, .A, .P]), (-1, [.P, .A, .P, .A]), (-1, [.A, .M, .A, .M]), (1, [.M, .A, .M, .A])], [(1, [.A, .P, .A, .M]), (-1, [.M, .A, .P, .A]), (-1, [.A, .M, .A, .P]), (1, [.P, .A, .M, .A])], [(1, [.A, .P, .P, .P]), (-1, [.P, .P, .P, .A]), (-1, [.A, .M, .M, .M]), (1, [.M, .M, .M, .A])], [(1, [.P, .A, .A, .M]), (-1, [.M, .A, .A, .P])], [(1, [.P, .A, .P, .P]), (-1, [.P, .P, .A, .P]), (-1, [.M, .A, .M, .M]), (1, [.M, .M, .A, .M])], [(1, [.P, .A, .M, .M]), (-1, [.M, .M, .A, .P]), (-1, [.M, .A, .P, .P]), (1, [.P, .P, .A, .M])]]
def jblk3_X : List (List ℤ) := [
  [2253040, 1444221, -5489008, -2812752, -1243200, 4193264, 3796064, 3314016, -2722960],
  [1444221, 6593648, -6291652, -3116256, -3123024, 6040475, 2818400, 1953302, -2014958],
  [-5489008, -6291652, 25855744, 7585536, 9870144, -24351088, -12795616, -9294336, 9153312],
  [-2812752, -3116256, 7585536, 40749168, 34033344, -9142720, 3491680, -2065760, -2437472],
  [-1243200, -3123024, 9870144, 34033344, 34723056, -11129248, -152976, -1966480, 131648],
  [4193264, 6040475, -24351088, -9142720, -11129248, 25026608, 8349936, 6558514, -5979376],
  [3796064, 2818400, -12795616, 3491680, -152976, 8349936, 15653488, 7900880, -11151136],
  [3314016, 1953302, -9294336, -2065760, -1966480, 6558514, 7900880, 6839584, -5666208],
  [-2722960, -2014958, 9153312, -2437472, 131648, -5979376, -11151136, -5666208, 7945584]
]
def jblk4_B : List (List (ℤ × List Sym3)) := [[(1, [.A, .A, .A])], [(1, [.A, .A, .P])], [(1, [.A, .P, .A])], [(1, [.A, .P, .P])], [(1, [.A, .M, .A])], [(1, [.P, .A, .A])], [(1, [.P, .A, .P])], [(1, [.P, .P, .A])], [(1, [.P, .P, .P])], [(1, [.M, .A, .A])], [(1, [.M, .A, .P])], [(1, [.M, .M, .A])]]
def jblk4_Bm : List (List (ℤ × List Sym3)) := [[(1, [.A, .A, .A])], [(1, [.A, .A, .M])], [(1, [.A, .M, .A])], [(1, [.A, .M, .M])], [(1, [.A, .P, .A])], [(1, [.M, .A, .A])], [(1, [.M, .A, .M])], [(1, [.M, .M, .A])], [(1, [.M, .M, .M])], [(1, [.P, .A, .A])], [(1, [.P, .A, .M])], [(1, [.P, .P, .A])]]
def jblk4_X : List (List ℤ) := [
  [6076362, -4191211, -2880936, -3008342, -3839554, -5768546, 10590448, -2738760, 537218, -4023953, 9858065, -3012058],
  [-4191211, 9643738, 3817816, -11269294, -72359, 7254284, -15713996, -4351182, 9972988, 6082372, -5372719, -1178650],
  [-2880936, 3817816, 22181531, -4259402, -13160837, 5579769, -22005179, -2471544, 4051675, -5529643, 12984399, 2868637],
  [-3008342, -11269294, -4259402, 32734682, 9116819, 973767, 10203020, 11519578, -25614937, -6274330, -10078797, 6490339],
  [-3839554, -72359, -13160837, 9116819, 17733800, 1093517, 6063661, 3827934, -5422017, 5186021, -19135733, -104718],
  [-5768546, 7254284, 5579769, 973767, 1093517, 20790046, -22903018, -8871732, 698011, -3632231, -4652841, 2225558],
  [10590448, -15713996, -22005179, 10203020, 6063661, -22903018, 48689821, 8819384, -11940383, -1536712, -1406424, -749510],
  [-2738760, -4351182, -2471544, 11519578, 3827934, -8871732, 8819384, 15513935, -9321258, 3760940, -7031439, 4117499],
  [537218, 9972988, 4051675, -25614937, -5422017, 698011, -11940383, -9321258, 21919113, 7170875, 4684521, -4648399],
  [-4023953, 6082372, -5529643, -6274330, 5186021, -3632231, -1536712, 3760940, 7170875, 16220825, -15539505, -2338085],
  [9858065, -5372719, 12984399, -10078797, -19135733, -4652841, -1406424, -7031439, 4684521, -15539505, 36256891, -3469039],
  [-3012058, -1178650, 2868637, 6490339, -104718, 2225558, -749510, 4117499, -4648399, -2338085, -3469039, 7136069]
]

private def r4jTree : WordTree :=
  let a0 := addPolyPairTree3 32000000 none x4_3 x4_3 .empty
  let a1 := addPolyPairTree3 32000000 none y4_3 y4_3 a0
  let wA8 : List Sym3 := [.A, .A, .A, .A, .A, .A, .A, .A]
  let a2 := treeAdd (encWord3 wA8) wA8 (-2659200) a1
  let a3 := addGramBlockTree3 (-1) none jblk0_X jblk0_B a2
  let a4 := addGramBlockTree3 (-1) none jblk1_X jblk1_B a3
  let a5 := addGramBlockTree3 (-2) none jblk2_X jblk2_B a4
  let a6 := addGramBlockTree3 (-2) none jblk3_X jblk3_B a5
  let a7 := addGramBlockTree3 (-16) (some .P) jblk4_X jblk4_B a6
  let a8 := addGramBlockTree3 (-16) (some .M) jblk4_X jblk4_Bm a7
  a8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
private lemma r4jTree_zero : treeAllZero r4jTree = true := by decide
lemma jblk0_pd : bareissPosDef 1 13 jblk0_X = true := by decide
lemma jblk1_pd : bareissPosDef 1 7 jblk1_X = true := by decide
lemma jblk2_pd : bareissPosDef 1 11 jblk2_X = true := by decide
lemma jblk3_pd : bareissPosDef 1 9 jblk3_X = true := by decide
lemma jblk4_pd : bareissPosDef 1 12 jblk4_X = true := by decide

end OcticJordanEngine

section OcticJordanMain

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma V4_sym3_decomp {A P M : Matrix n n ℂ} (hPM : P * M = 0) (hMP : M * P = 0) :
    let V := A + Complex.I • (P - M)
    (V * V) * (V * V) =
      evalPoly3 A P M OcticJordanEngine.x4_3 + Complex.I • evalPoly3 A P M OcticJordanEngine.y4_3 := by
  intro V
  have hV2 : V * V = (A * A - P * P - M * M) + Complex.I • (A * P - A * M + P * A - M * A) := by
    simp only [V, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, hPM, hMP, sub_zero, zero_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hV2]
  have hX2 : (A * A - P * P - M * M) * (A * A - P * P - M * M) -
      (A * P - A * M + P * A - M * A) * (A * P - A * M + P * A - M * A) =
      evalPoly3 A P M OcticJordanEngine.x4_3 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    have hPM1 : ∀ X : Matrix n n ℂ, P * (M * X) = 0 := fun X => by rw [← Matrix.mul_assoc, hPM, Matrix.zero_mul]
    have hMP1 : ∀ X : Matrix n n ℂ, M * (P * X) = 0 := fun X => by rw [← Matrix.mul_assoc, hMP, Matrix.zero_mul]
    simp only [hPM1, hMP1, Matrix.mul_zero]
    simp only [OcticJordanEngine.x4_3, evalPoly3, matWord3, evalSym3, Matrix.mul_one, add_zero]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    norm_num; ring
  have hY2 : (A * A - P * P - M * M) * (A * P - A * M + P * A - M * A) +
      (A * P - A * M + P * A - M * A) * (A * A - P * P - M * M) =
      evalPoly3 A P M OcticJordanEngine.y4_3 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    have hPM1 : ∀ X : Matrix n n ℂ, P * (M * X) = 0 := fun X => by rw [← Matrix.mul_assoc, hPM, Matrix.zero_mul]
    have hMP1 : ∀ X : Matrix n n ℂ, M * (P * X) = 0 := fun X => by rw [← Matrix.mul_assoc, hMP, Matrix.zero_mul]
    simp only [hPM1, hMP1, Matrix.mul_zero]
    simp only [OcticJordanEngine.y4_3, evalPoly3, matWord3, evalSym3, Matrix.mul_one, add_zero]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    norm_num; ring
  rw [← hX2, ← hY2]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf; simp [Complex.I_sq]; ring

private lemma x4_3_herm {A P M : Matrix n n ℂ} (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) :
    (evalPoly3 A P M OcticJordanEngine.x4_3)ᴴ = evalPoly3 A P M OcticJordanEngine.x4_3 := by
  simp only [OcticJordanEngine.x4_3, evalPoly3, matWord3, evalSym3, Matrix.mul_one, add_zero,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA, hP, hM,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num; ring

private lemma y4_3_herm {A P M : Matrix n n ℂ} (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) :
    (evalPoly3 A P M OcticJordanEngine.y4_3)ᴴ = evalPoly3 A P M OcticJordanEngine.y4_3 := by
  simp only [OcticJordanEngine.y4_3, evalPoly3, matWord3, evalSym3, Matrix.mul_one, add_zero,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA, hP, hM,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num; ring

/-- **Jordan-Split Octic NC-SOS Bound (`831/10000`):**
For EVERY finite `n`, EVERY PSD `A ≥ 0`, and EVERY Hermitian `B`,
`(831/10000) * Re tr(A⁸) ≤ ‖(A + i B)⁴‖_F²` (`0.0984%` from the exact `3 × 3` optimum `c₄*(3)`). -/
theorem octic_jordan_831_10000_inequality {n : Type u} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    let A2 := A * A
    let A4 := A2 * A2
    let V := A + Complex.I • B
    (831 / 10000 : ℝ) * ((A4 * A4).trace).re ≤ frobSq ((V * V) * (V * V)) := by
  intro A2 A4 V
  obtain ⟨P, M, hP, hM, hPM_sub, hPM, hMP⟩ := hermitian_jordan_split hB
  let R := psdSqrt hA
  let SP := psdSqrt hP
  let SM := psdSqrt hM
  have hRh : Rᴴ = R := (psdSqrt_isHermitian hA).eq
  have hSPh : SPᴴ = SP := (psdSqrt_isHermitian hP).eq
  have hSMh : SMᴴ = SM := (psdSqrt_isHermitian hM).eq
  have hR2 : R * R = A := psdSqrt_mul_self hA
  have hSP2 : SP * SP = P := psdSqrt_mul_self hP
  have hSM2 : SM * SM = M := psdSqrt_mul_self hM
  have hAh : Aᴴ = A := hA.isHermitian.eq
  have hPh : Pᴴ = P := hP.isHermitian.eq
  have hMh : Mᴴ = M := hM.isHermitian.eq
  have hVeq : V = A + Complex.I • (P - M) := by dsimp only [V]; rw [hPM_sub]
  have hfrob : frobSq ((V * V) * (V * V)) =
      reTrMul (evalPoly3 A P M OcticJordanEngine.x4_3) (evalPoly3 A P M OcticJordanEngine.x4_3) +
      reTrMul (evalPoly3 A P M OcticJordanEngine.y4_3) (evalPoly3 A P M OcticJordanEngine.y4_3) := by
    rw [hVeq, V4_sym3_decomp hPM hMP, frobSq_herm_add_I (x4_3_herm hAh hPh hMh) (y4_3_herm hAh hPh hMh)]
    rfl
  have hzero : OcticJordanEngine.evalTree (trWord3 A P M) OcticJordanEngine.r4jTree = 0 :=
    OcticJordanEngine.evalTree_zero_of_allZero (trWord3 A P M) _ OcticJordanEngine.r4jTree_zero
  unfold OcticJordanEngine.r4jTree at hzero
  have hS2P : ∀ sQ : Sym3, some Sym3.P = some sQ → SP * SP = evalSym3 A P M sQ := by
    rintro _ ⟨⟩; exact hSP2
  have hS2M : ∀ sQ : Sym3, some Sym3.M = some sQ → SM * SM = evalSym3 A P M sQ := by
    rintro _ ⟨⟩; exact hSM2
  have hS2N : ∀ sQ : Sym3, (none : Option Sym3) = some sQ → SP * SP = evalSym3 A P M sQ := by
    intro _ h; cases h
  rw [OcticJordanEngine.evalTree_addGramBlockTree3 hRh hSMh hR2 hAh hPh hMh hPM hMP _ _ hS2M,
      OcticJordanEngine.evalTree_addGramBlockTree3 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2P,
      OcticJordanEngine.evalTree_addGramBlockTree3 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N,
      OcticJordanEngine.evalTree_addGramBlockTree3 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N,
      OcticJordanEngine.evalTree_addGramBlockTree3 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N,
      OcticJordanEngine.evalTree_addGramBlockTree3 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N,
      OcticJordanEngine.evalTree_treeAdd,
      OcticJordanEngine.evalTree_addPolyPairTree3 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N,
      OcticJordanEngine.evalTree_addPolyPairTree3 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N] at hzero
  simp only [OcticJordanEngine.evalTree, OcticJordanEngine.sandApply] at hzero
  have hA8 : ((A4 * A4).trace).re = trWord3 A P M [.A, .A, .A, .A, .A, .A, .A, .A] := by
    simp [trWord3, matWord3, evalSym3, A4, A2, Matrix.mul_assoc]
  have hpd0 := bareissPosDef_gram_nonneg 13 1 _ (OcticJordanEngine.jblk0_B.map (fun p => evalPoly3 A P M p)) (by norm_num) OcticJordanEngine.jblk0_pd
  have hpd1 := bareissPosDef_gram_nonneg 7 1 _ (OcticJordanEngine.jblk1_B.map (fun p => evalPoly3 A P M p)) (by norm_num) OcticJordanEngine.jblk1_pd
  have hpd2 := bareissPosDef_gram_nonneg 11 1 _ (OcticJordanEngine.jblk2_B.map (fun p => evalPoly3 A P M p)) (by norm_num) OcticJordanEngine.jblk2_pd
  have hpd3 := bareissPosDef_gram_nonneg 9 1 _ (OcticJordanEngine.jblk3_B.map (fun p => evalPoly3 A P M p)) (by norm_num) OcticJordanEngine.jblk3_pd
  have hpd4P := bareissPosDef_gram_nonneg 12 1 _ (OcticJordanEngine.jblk4_B.map (fun p => R * evalPoly3 A P M p * SP)) (by norm_num) OcticJordanEngine.jblk4_pd
  have hpd4M := bareissPosDef_gram_nonneg 12 1 _ (OcticJordanEngine.jblk4_Bm.map (fun p => R * evalPoly3 A P M p * SM)) (by norm_num) OcticJordanEngine.jblk4_pd
  push_cast at hzero
  rw [hfrob, hA8]
  linarith

end OcticJordanMain

/-! ## Concrete Non-Vacuity Witness -/

example : (831 / 10000 : ℝ) * (((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1 * (1 * 1) * ((1 * 1) * (1 * 1))).trace).re ≤
    frobSq (((1 + Complex.I • (0 : Matrix (Fin 2) (Fin 2) ℂ)) * (1 + Complex.I • 0)) *
      ((1 + Complex.I • 0) * (1 + Complex.I • 0))) :=
  octic_jordan_831_10000_inequality Matrix.PosSemidef.one Matrix.isHermitian_zero

end MatrixInequalities
