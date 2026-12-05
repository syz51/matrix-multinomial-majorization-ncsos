import MatrixInequalities.BareissMatrixPSD

/-!
# Unconstrained `2 × 2` Octic Lower Bound (`c₄*(2) > 877/10000`)

Certifies that for EVERY `a, b, u, v, r : ℝ` with `0 ≤ a` and `0 ≤ b`, the diagonalized
`2 × 2` matrix pair `A = diag(a, b)`, `B = !![u, r; r, v]` satisfies

  `800000 * (‖(A + i B)⁴‖_F² - (8771 / 100000) * (a⁸ + b⁸))`
    `= ∑_{k=0}^{7} v_kᵀ G_k v_k + a * b * ∑_{k=8}^{15} w_kᵀ G_k w_k ≥ 0`,

where all 16 swap-symmetrized integer Gram matrices `G_0, …, G_15` (max size `16 × 16`)
are proved strictly positive definite by fraction-free integer Bareiss elimination
(`bareissPosDef_gram_nonneg`), with exact zero polynomial residual checked in the Lean kernel.
Combined with `exists_unitary_bloch_plane`, this establishes the completely unconstrained
`2 × 2` octic lower bound `(877 / 10000) Re tr(A⁸) < ‖(A + i B)⁴‖_F²` for ALL nonzero
`A.PosSemidef` and ALL `B.IsHermitian` (no trace-orthogonality hypothesis).
-/

set_option autoImplicit false

open scoped Matrix BigOperators

namespace MatrixInequalities

section Octic2x2UnconstrainedSOS

/-- 5-variable exponent tuple `(e_a, e_b, e_u, e_v, e_r)` for homogeneous degree-8 polynomials. -/
private abbrev M5 := ℕ × ℕ × ℕ × ℕ × ℕ

private def m5Add (x y : M5) : M5 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2.1 + y.2.2.2.1, x.2.2.2.2 + y.2.2.2.2)

private def m5Lt (x y : M5) : Bool :=
  if x.1 != y.1 then x.1 < y.1
  else if x.2.1 != y.2.1 then x.2.1 < y.2.1
  else if x.2.2.1 != y.2.2.1 then x.2.2.1 < y.2.2.1
  else if x.2.2.2.1 != y.2.2.2.1 then x.2.2.2.1 < y.2.2.2.1
  else x.2.2.2.2 < y.2.2.2.2

private def m5Eval (a b u v r : ℝ) (e : M5) : ℝ :=
  a ^ e.1 * b ^ e.2.1 * u ^ e.2.2.1 * v ^ e.2.2.2.1 * r ^ e.2.2.2.2

private lemma m5Eval_add (a b u v r : ℝ) (x y : M5) :
    m5Eval a b u v r (m5Add x y) = m5Eval a b u v r x * m5Eval a b u v r y := by
  simp only [m5Eval, m5Add, pow_add]; ring

private def lin5Eval (a b u v r : ℝ) : List (ℤ × M5) → ℝ
  | [] => 0
  | (c, e) :: rest => (c : ℝ) * m5Eval a b u v r e + lin5Eval a b u v r rest

private lemma lin5Eval_append (a b u v r : ℝ) (l₁ l₂ : List (ℤ × M5)) :
    lin5Eval a b u v r (l₁ ++ l₂) = lin5Eval a b u v r l₁ + lin5Eval a b u v r l₂ := by
  induction l₁ with
  | nil => simp [lin5Eval]
  | cons hd tl ih =>
    rcases hd with ⟨c, e⟩
    simp only [List.cons_append, lin5Eval, ih]; ring

private def polyInsert (c : ℤ) (e : M5) : List (ℤ × M5) → List (ℤ × M5)
  | [] => if c = 0 then [] else [(c, e)]
  | (c', e') :: rest =>
    if e = e' then
      let s := c + c'
      if s = 0 then rest else (s, e') :: rest
    else if m5Lt e e' then
      if c = 0 then (c', e') :: rest else (c, e) :: (c', e') :: rest
    else
      (c', e') :: polyInsert c e rest

private lemma lin5Eval_polyInsert (a b u v r : ℝ) (c : ℤ) (e : M5) (acc : List (ℤ × M5)) :
    lin5Eval a b u v r (polyInsert c e acc) =
      (c : ℝ) * m5Eval a b u v r e + lin5Eval a b u v r acc := by
  induction acc with
  | nil =>
    simp only [polyInsert]
    split_ifs with h
    · subst h; simp [lin5Eval]
    · simp [lin5Eval]
  | cons hd tl ih =>
    rcases hd with ⟨c', e'⟩
    simp only [polyInsert]
    split_ifs with he hs hlt hc
    · subst he
      have hcast : (c : ℝ) + (c' : ℝ) = 0 := by exact_mod_cast hs
      simp only [lin5Eval]
      linear_combination hcast * m5Eval a b u v r e
    · subst he
      simp only [lin5Eval, Int.cast_add]; ring
    · subst hc; simp [lin5Eval]
    · simp [lin5Eval]
    · simp only [lin5Eval, ih]; ring

private def polyNormAcc (acc : List (ℤ × M5)) : List (ℤ × M5) → List (ℤ × M5)
  | [] => acc
  | (c, e) :: rest => polyNormAcc (polyInsert c e acc) rest

private lemma lin5Eval_polyNormAcc (a b u v r : ℝ) (acc l : List (ℤ × M5)) :
    lin5Eval a b u v r (polyNormAcc acc l) =
      lin5Eval a b u v r acc + lin5Eval a b u v r l := by
  induction l generalizing acc with
  | nil => simp [polyNormAcc, lin5Eval]
  | cons hd tl ih =>
    rcases hd with ⟨c, e⟩
    simp only [polyNormAcc, lin5Eval, ih, lin5Eval_polyInsert]; ring

private def polyNorm (l : List (ℤ × M5)) : List (ℤ × M5) := polyNormAcc [] l

private lemma lin5Eval_polyNorm (a b u v r : ℝ) (l : List (ℤ × M5)) :
    lin5Eval a b u v r (polyNorm l) = lin5Eval a b u v r l := by
  simp [polyNorm, lin5Eval_polyNormAcc, lin5Eval]

private def scalar1 (x : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ => (x : ℂ)

private lemma reTrMul_scalar1 (x y : ℝ) : reTrMul (scalar1 x) (scalar1 y) = x * y := by
  simp [reTrMul, scalar1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma matLinCombInt_scalar1 (row : List ℤ) (xs : List ℝ) :
    matLinCombInt row (xs.map scalar1) =
      scalar1 ((List.zipWith (fun c x => (c : ℝ) * x) row xs).sum) := by
  induction row generalizing xs with
  | nil =>
    ext i j; simp [matLinCombInt, scalar1]
  | cons c cs ih =>
    cases xs with
    | nil =>
      ext i j; simp [matLinCombInt, scalar1]
    | cons x xs =>
      simp only [List.map_cons, matLinCombInt, List.zipWith_cons_cons, List.sum_cons, ih]
      ext i j
      simp [scalar1, smul_eq_mul]

private def rowTerms (sh : M5) (ti : List (ℤ × M5)) :
    List ℤ → List (List (ℤ × M5)) → List (ℤ × M5)
  | [], _ => []
  | _, [] => []
  | c :: cs, tj :: tjs =>
    (if c = 0 then [] else
      ti.flatMap fun (c1, e1) => tj.map fun (c2, e2) => (c * c1 * c2, m5Add sh (m5Add e1 e2))) ++
      rowTerms sh ti cs tjs

private lemma lin5Eval_mul_terms (a b u v r : ℝ) (sh : M5) (c : ℤ)
    (ti tj : List (ℤ × M5)) :
    lin5Eval a b u v r
      (ti.flatMap fun (c1, e1) => tj.map fun (c2, e2) => (c * c1 * c2, m5Add sh (m5Add e1 e2))) =
      (c : ℝ) * m5Eval a b u v r sh * lin5Eval a b u v r ti * lin5Eval a b u v r tj := by
  induction ti with
  | nil => simp [lin5Eval]
  | cons p ps ih =>
    rcases p with ⟨c1, e1⟩
    simp only [List.flatMap_cons, lin5Eval_append, ih, lin5Eval]
    have hinner : ∀ l : List (ℤ × M5),
        lin5Eval a b u v r (l.map fun (c2, e2) => (c * c1 * c2, m5Add sh (m5Add e1 e2))) =
          (c : ℝ) * m5Eval a b u v r sh * ((c1 : ℝ) * m5Eval a b u v r e1) * lin5Eval a b u v r l := by
      intro l
      induction l with
      | nil => simp [lin5Eval]
      | cons q qs ihq =>
        rcases q with ⟨c2, e2⟩
        simp only [List.map_cons, lin5Eval, ihq, m5Eval_add, Int.cast_mul]; ring
    rw [hinner]; ring

private lemma lin5Eval_rowTerms (a b u v r : ℝ) (sh : M5) (ti : List (ℤ × M5))
    (row : List ℤ) (ts : List (List (ℤ × M5))) :
    lin5Eval a b u v r (rowTerms sh ti row ts) =
      m5Eval a b u v r sh * lin5Eval a b u v r ti *
        (List.zipWith (fun c t => (c : ℝ) * lin5Eval a b u v r t) row ts).sum := by
  induction row generalizing ts with
  | nil => simp [rowTerms, lin5Eval]
  | cons c cs ih =>
    cases ts with
    | nil => simp [rowTerms, lin5Eval]
    | cons tj tjs =>
      simp only [rowTerms, lin5Eval_append, ih, List.zipWith_cons_cons, List.sum_cons]
      split_ifs with hc
      · subst hc; simp [lin5Eval]; ring
      · rw [lin5Eval_mul_terms]; ring

private def gramTermsAux (sh : M5) (allTs : List (List (ℤ × M5))) :
    List (List ℤ) → List (List (ℤ × M5)) → List (ℤ × M5)
  | [], _ => []
  | _, [] => []
  | row :: rows, ti :: tis =>
    rowTerms sh ti row allTs ++ gramTermsAux sh allTs rows tis

private lemma lin5Eval_gramTermsAux (a b u v r : ℝ) (sh : M5)
    (allTs : List (List (ℤ × M5))) (rows : List (List ℤ)) (tis : List (List (ℤ × M5))) :
    lin5Eval a b u v r (gramTermsAux sh allTs rows tis) =
      m5Eval a b u v r sh *
        gramFormAux (allTs.map fun t => scalar1 (lin5Eval a b u v r t)) rows
          (tis.map fun t => scalar1 (lin5Eval a b u v r t)) := by
  induction rows generalizing tis with
  | nil => simp [gramTermsAux, gramFormAux, lin5Eval]
  | cons row rows ih =>
    cases tis with
    | nil => simp [gramTermsAux, gramFormAux, lin5Eval]
    | cons ti tis =>
      simp only [gramTermsAux, lin5Eval_append, ih, List.map_cons, gramFormAux,
        lin5Eval_rowTerms]
      have hmap : (allTs.map fun t => scalar1 (lin5Eval a b u v r t)) =
          (allTs.map (lin5Eval a b u v r)).map scalar1 := by
        rw [List.map_map]; rfl
      rw [hmap, matLinCombInt_scalar1, reTrMul_scalar1]
      have hzip : List.zipWith (fun c x => (c : ℝ) * x) row (allTs.map (lin5Eval a b u v r)) =
          List.zipWith (fun c t => (c : ℝ) * lin5Eval a b u v r t) row allTs := by
        induction row generalizing allTs with
        | nil => simp
        | cons c cs ihr =>
          cases allTs with
          | nil => simp
          | cons t ts' => simp [ihr]
      rw [hzip]; ring

private def gramTerms (sh : M5) (X : List (List ℤ)) (ts : List (List (ℤ × M5))) :
    List (ℤ × M5) :=
  gramTermsAux sh ts X ts

private lemma lin5Eval_gramTerms (a b u v r : ℝ) (sh : M5)
    (X : List (List ℤ)) (ts : List (List (ℤ × M5))) :
    lin5Eval a b u v r (gramTerms sh X ts) =
      m5Eval a b u v r sh * gramForm X (ts.map fun t => scalar1 (lin5Eval a b u v r t)) :=
  lin5Eval_gramTermsAux a b u v r sh ts X ts

private def basis0 : List (List (ℤ × M5)) := [
  [(1, (0, 0, 0, 0, 4))],
  [(1, (0, 0, 0, 2, 2)), (1, (0, 0, 2, 0, 2))],
  [(1, (0, 0, 0, 4, 0)), (1, (0, 0, 4, 0, 0))],
  [(1, (0, 0, 1, 1, 2))],
  [(1, (0, 0, 1, 3, 0)), (1, (0, 0, 3, 1, 0))],
  [(1, (0, 0, 2, 2, 0))],
  [(1, (0, 2, 0, 0, 2)), (1, (2, 0, 0, 0, 2))],
  [(1, (0, 2, 0, 2, 0)), (1, (2, 0, 2, 0, 0))],
  [(1, (0, 2, 1, 1, 0)), (1, (2, 0, 1, 1, 0))],
  [(1, (0, 2, 2, 0, 0)), (1, (2, 0, 0, 2, 0))],
  [(1, (0, 4, 0, 0, 0)), (1, (4, 0, 0, 0, 0))],
  [(1, (1, 1, 0, 0, 2))],
  [(1, (1, 1, 0, 2, 0)), (1, (1, 1, 2, 0, 0))],
  [(1, (1, 1, 1, 1, 0))],
  [(1, (1, 3, 0, 0, 0)), (1, (3, 1, 0, 0, 0))],
  [(1, (2, 2, 0, 0, 0))]
]

private def gram0 : List (List ℤ) := [
  [1600000, 1775080, 150000, 1818042, -17844, -50504, -323648, 72658, -231734, -378974, -150268, 880324, 429612, 533120, 416, 202172],
  [1775080, 6597514, 523653, 6511558, -67277, -243616, -370021, 396305, -748743, -1306933, -162068, 2909722, 1560958, 1799210, 274705, 930296],
  [150000, 523653, 336992, 305736, -75933, -168810, 276588, 216661, -135204, -107775, -144183, 127786, 154841, 89976, 79152, 171374],
  [1818042, 6511558, 305736, 7711672, 94704, -98854, -136778, -45156, -752256, -1106252, -268650, 3180100, 1839248, 2212732, 119718, 1149872],
  [-17844, -67277, -75933, 94704, 151813, 151866, -125473, -142886, 58609, 24906, 56389, 34398, -12718, 29904, -30568, -74990],
  [-50504, -243616, -168810, -98854, 151866, 320020, -333406, -118656, 66932, 20866, 150390, 2828, -104024, -29906, -64926, -81402],
  [-323648, -370021, 276588, -136778, -125473, -333406, 1785577, -254063, 207588, 472913, -698686, -734978, -8822, -293170, 278064, 399436],
  [72658, 396305, 216661, -45156, -142886, -118656, -254063, 1085895, -66454, -312267, 94633, 544704, -148853, 2658, 36545, 94366],
  [-231734, -748743, -135204, -752256, 58609, 66932, 207588, -66454, 283143, 214575, -46356, -378848, -272806, -312782, 37959, -60416],
  [-378974, -1306933, -107775, -1106252, 24906, 20866, 472913, -312267, 214575, 397308, -132363, -797508, -255625, -375810, 1965, -83390],
  [-150268, -162068, -144183, -268650, 56389, 150390, -698686, 94633, -46356, -132363, 323146, 153370, -73443, 28484, -117935, -205626],
  [880324, 2909722, 127786, 3180100, 34398, 2828, -734978, 544704, -378848, -797508, 153370, 2567284, 687104, 1083610, -89172, 466020],
  [429612, 1560958, 154841, 1839248, -12718, -104024, -8822, -148853, -272806, -255625, -73443, 687104, 671895, 640724, -24557, 235806],
  [533120, 1799210, 89976, 2212732, 29904, -29906, -293170, 2658, -312782, -375810, 28484, 1083610, 640724, 999284, -28046, 307666],
  [416, 274705, 79152, 119718, -30568, -64926, 278064, 36545, 37959, 1965, -117935, -89172, -24557, -28046, 121658, 66270],
  [202172, 930296, 171374, 1149872, -74990, -81402, 399436, 94366, -60416, -83390, -205626, 466020, 235806, 307666, 66270, 646924]
]

private def basis1 : List (List (ℤ × M5)) := [
  [(1, (0, 0, 0, 2, 2)), (-1, (0, 0, 2, 0, 2))],
  [(1, (0, 0, 0, 4, 0)), (-1, (0, 0, 4, 0, 0))],
  [(1, (0, 0, 1, 3, 0)), (-1, (0, 0, 3, 1, 0))],
  [(1, (0, 2, 0, 0, 2)), (-1, (2, 0, 0, 0, 2))],
  [(1, (0, 2, 0, 2, 0)), (-1, (2, 0, 2, 0, 0))],
  [(1, (0, 2, 1, 1, 0)), (-1, (2, 0, 1, 1, 0))],
  [(1, (0, 2, 2, 0, 0)), (-1, (2, 0, 0, 2, 0))],
  [(1, (0, 4, 0, 0, 0)), (-1, (4, 0, 0, 0, 0))],
  [(1, (1, 1, 0, 2, 0)), (-1, (1, 1, 2, 0, 0))],
  [(1, (1, 3, 0, 0, 0)), (-1, (3, 1, 0, 0, 0))]
]

private def gram1 : List (List ℤ) := [
  [1864490, 506615, 236995, 286141, 870605, 72881, 233489, -121284, 16856, 254357],
  [506615, 463008, 75933, -199122, 671861, 107016, 89323, 84399, -17549, 112252],
  [236995, 75933, 185807, 79089, 118770, 72729, 25052, -33523, -36058, 100230],
  [286141, -199122, 79089, 2263659, -430465, -600714, 225271, -959470, 474114, -159116],
  [870605, 671861, 118770, -430465, 1468649, 278114, 84893, 182457, -220381, 267949],
  [72881, 107016, 72729, -600714, 278114, 360601, -111713, 254618, -257948, 236355],
  [233489, 89323, 25052, 225271, 84893, -111713, 84312, -95483, 95367, -63369],
  [-121284, 84399, -33523, -959470, 182457, 254618, -95483, 406686, -200957, 67443],
  [16856, -17549, -36058, 474114, -220381, -257948, 95367, -200957, 263473, -162663],
  [254357, 112252, 100230, -159116, 267949, 236355, -63369, 67443, -162663, 427530]
]

private def basis2 : List (List (ℤ × M5)) := [
  [(1, (0, 1, 0, 0, 3)), (1, (1, 0, 0, 0, 3))],
  [(1, (0, 1, 0, 2, 1)), (1, (1, 0, 2, 0, 1))],
  [(1, (0, 1, 1, 1, 1)), (1, (1, 0, 1, 1, 1))],
  [(1, (0, 1, 2, 0, 1)), (1, (1, 0, 0, 2, 1))],
  [(1, (0, 3, 0, 0, 1)), (1, (3, 0, 0, 0, 1))],
  [(1, (1, 2, 0, 0, 1)), (1, (2, 1, 0, 0, 1))]
]

private def gram2 : List (List ℤ) := [
  [532104, 950538, 562401, 340449, -225531, 326014],
  [950538, 2377461, 1331036, 232029, -402894, 843165],
  [562401, 1331036, 1016257, 198734, -238379, 535128],
  [340449, 232029, 198734, 429441, -144303, 35618],
  [-225531, -402894, -238379, -144303, 95606, -138184],
  [326014, 843165, 535128, 35618, -138184, 917434]
]

private def basis3 : List (List (ℤ × M5)) := [
  [(1, (0, 1, 0, 0, 3)), (-1, (1, 0, 0, 0, 3))],
  [(1, (0, 1, 0, 2, 1)), (-1, (1, 0, 2, 0, 1))],
  [(1, (0, 1, 1, 1, 1)), (-1, (1, 0, 1, 1, 1))],
  [(1, (0, 1, 2, 0, 1)), (-1, (1, 0, 0, 2, 1))],
  [(1, (0, 3, 0, 0, 1)), (-1, (3, 0, 0, 0, 1))],
  [(1, (1, 2, 0, 0, 1)), (-1, (2, 1, 0, 0, 1))]
]

private def gram3 : List (List ℤ) := [
  [115192, 97598, -43159, -27639, -48819, 173196],
  [97598, 767143, 67754, -82909, -41368, 398897],
  [-43159, 67754, 670523, 566906, 18293, -32434],
  [-27639, -82909, 566906, 519015, 11715, -93986],
  [-48819, -41368, 18293, 11715, 20706, -73410],
  [173196, 398897, -32434, -93986, -73410, 457966]
]

private def basis4 : List (List (ℤ × M5)) := [
  [(1, (0, 1, 0, 1, 2)), (1, (1, 0, 1, 0, 2))],
  [(1, (0, 1, 0, 3, 0)), (1, (1, 0, 3, 0, 0))],
  [(1, (0, 1, 1, 0, 2)), (1, (1, 0, 0, 1, 2))],
  [(1, (0, 1, 1, 2, 0)), (1, (1, 0, 2, 1, 0))],
  [(1, (0, 1, 2, 1, 0)), (1, (1, 0, 1, 2, 0))],
  [(1, (0, 1, 3, 0, 0)), (1, (1, 0, 0, 3, 0))],
  [(1, (0, 3, 0, 1, 0)), (1, (3, 0, 1, 0, 0))],
  [(1, (0, 3, 1, 0, 0)), (1, (3, 0, 0, 1, 0))],
  [(1, (1, 2, 0, 1, 0)), (1, (2, 1, 1, 0, 0))],
  [(1, (1, 2, 1, 0, 0)), (1, (2, 1, 0, 1, 0))]
]

private def gram4 : List (List ℤ) := [
  [3181051, 873485, 1263242, 274054, -89074, -199920, 117299, -750515, 999253, 206532],
  [873485, 771096, 362672, -7427, -155290, -222495, 443381, -256521, 214980, 20494],
  [1263242, 362672, 1156618, 80339, 339, 14388, -321449, -520779, 507228, 349675],
  [274054, -7427, 80339, 113712, 65581, 68658, -100098, -45159, 105005, 32750],
  [-89074, -155290, 339, 65581, 144933, 97861, -197474, 24846, -2765, 51375],
  [-199920, -222495, 14388, 68658, 97861, 203627, -234634, 22753, 16444, 47326],
  [117299, 443381, -321449, -100098, -197474, -234634, 1209499, -63219, -167742, -224792],
  [-750515, -256521, -520779, -45159, 24846, 22753, -63219, 282062, -253068, -130557],
  [999253, 214980, 507228, 105005, -2765, 16444, -167742, -253068, 491707, 79483],
  [206532, 20494, 349675, 32750, 51375, 47326, -224792, -130557, 79483, 224797]
]

private def basis5 : List (List (ℤ × M5)) := [
  [(1, (0, 1, 0, 1, 2)), (-1, (1, 0, 1, 0, 2))],
  [(1, (0, 1, 0, 3, 0)), (-1, (1, 0, 3, 0, 0))],
  [(1, (0, 1, 1, 0, 2)), (-1, (1, 0, 0, 1, 2))],
  [(1, (0, 1, 1, 2, 0)), (-1, (1, 0, 2, 1, 0))],
  [(1, (0, 1, 2, 1, 0)), (-1, (1, 0, 1, 2, 0))],
  [(1, (0, 1, 3, 0, 0)), (-1, (1, 0, 0, 3, 0))],
  [(1, (0, 3, 0, 1, 0)), (-1, (3, 0, 1, 0, 0))],
  [(1, (0, 3, 1, 0, 0)), (-1, (3, 0, 0, 1, 0))],
  [(1, (1, 2, 0, 1, 0)), (-1, (2, 1, 1, 0, 0))],
  [(1, (1, 2, 1, 0, 0)), (-1, (2, 1, 0, 1, 0))]
]

private def gram5 : List (List ℤ) := [
  [883969, 67837, 411054, -153340, -210708, -111316, 279551, -259425, 8399, -42604],
  [67837, 651860, -473758, 59731, -46714, 38909, 739131, -29079, 44954, 165034],
  [411054, -473758, 1146298, -219211, -121397, -41912, -675487, -275085, -16782, -88683],
  [-153340, 59731, -219211, 301836, 262771, 158524, 151172, -8843, 168593, 330904],
  [-210708, -46714, -121397, 262771, 297611, 144505, 6588, -1896, 163623, 292663],
  [-111316, 38909, -41912, 158524, 144505, 190569, 18910, -34981, 143788, 258730],
  [279551, 739131, -675487, 151172, 6588, 18910, 1436321, -145043, 31048, 176820],
  [-259425, -29079, -275085, -8843, -1896, -34981, -145043, 173630, -53556, -102633],
  [8399, 44954, -16782, 168593, 163623, 143788, 31048, -53556, 187577, 268683],
  [-42604, 165034, -88683, 330904, 292663, 258730, 176820, -102633, 268683, 521795]
]

private def basis6 : List (List (ℤ × M5)) := [
  [(1, (0, 0, 0, 1, 3)), (1, (0, 0, 1, 0, 3))],
  [(1, (0, 0, 0, 3, 1)), (1, (0, 0, 3, 0, 1))],
  [(1, (0, 0, 1, 2, 1)), (1, (0, 0, 2, 1, 1))],
  [(1, (0, 2, 0, 1, 1)), (1, (2, 0, 1, 0, 1))],
  [(1, (0, 2, 1, 0, 1)), (1, (2, 0, 0, 1, 1))],
  [(1, (1, 1, 0, 1, 1)), (1, (1, 1, 1, 0, 1))]
]

private def gram6 : List (List ℤ) := [
  [8515899, 3337758, 3090295, -14632, -1847159, 3076674],
  [3337758, 2871076, 2287088, 164888, -878613, 1824728],
  [3090295, 2287088, 2734599, -140509, -746949, 1566512],
  [-14632, 164888, -140509, 1114093, -265587, 250898],
  [-1847159, -878613, -746949, -265587, 476500, -744193],
  [3076674, 1824728, 1566512, 250898, -744193, 1954453]
]

private def basis7 : List (List (ℤ × M5)) := [
  [(1, (0, 0, 0, 1, 3)), (-1, (0, 0, 1, 0, 3))],
  [(1, (0, 0, 0, 3, 1)), (-1, (0, 0, 3, 0, 1))],
  [(1, (0, 0, 1, 2, 1)), (-1, (0, 0, 2, 1, 1))],
  [(1, (0, 2, 0, 1, 1)), (-1, (2, 0, 1, 0, 1))],
  [(1, (0, 2, 1, 0, 1)), (-1, (2, 0, 0, 1, 1))],
  [(1, (1, 1, 0, 1, 1)), (-1, (1, 1, 1, 0, 1))]
]

private def gram7 : List (List ℤ) := [
  [733941, 281240, 159473, 145208, 181973, 65548],
  [281240, 1468388, 437458, 777112, 103379, 67586],
  [159473, 437458, 229889, 274727, 41735, 58292],
  [145208, 777112, 274727, 916491, -45675, -42598],
  [181973, 103379, 41735, -45675, 65604, 33849],
  [65548, 67586, 58292, -42598, 33849, 169159]
]

private def basis8 : List (List (ℤ × M5)) := [
  [(1, (0, 1, 0, 0, 2)), (1, (1, 0, 0, 0, 2))],
  [(1, (0, 1, 0, 2, 0)), (1, (1, 0, 2, 0, 0))],
  [(1, (0, 1, 1, 1, 0)), (1, (1, 0, 1, 1, 0))],
  [(1, (0, 1, 2, 0, 0)), (1, (1, 0, 0, 2, 0))],
  [(1, (0, 3, 0, 0, 0)), (1, (3, 0, 0, 0, 0))],
  [(1, (1, 2, 0, 0, 0)), (1, (2, 1, 0, 0, 0))]
]

private def gram8 : List (List ℤ) := [
  [650971, 308878, 219217, -151471, -153398, 184841],
  [308878, 267610, 142797, -141058, -84009, 198543],
  [219217, 142797, 127268, -73380, -61485, 129019],
  [-151471, -141058, -73380, 175625, 32177, -132828],
  [-153398, -84009, -61485, 32177, 40476, -62707],
  [184841, 198543, 129019, -132828, -62707, 218545]
]

private def basis9 : List (List (ℤ × M5)) := [
  [(1, (0, 1, 0, 0, 2)), (-1, (1, 0, 0, 0, 2))],
  [(1, (0, 1, 0, 2, 0)), (-1, (1, 0, 2, 0, 0))],
  [(1, (0, 1, 1, 1, 0)), (-1, (1, 0, 1, 1, 0))],
  [(1, (0, 1, 2, 0, 0)), (-1, (1, 0, 0, 2, 0))],
  [(1, (0, 3, 0, 0, 0)), (-1, (3, 0, 0, 0, 0))],
  [(1, (1, 2, 0, 0, 0)), (-1, (2, 1, 0, 0, 0))]
]

private def gram9 : List (List ℤ) := [
  [831545, 76726, -269441, -243329, -197476, -115825],
  [76726, 89170, -23479, -9726, -34295, 37165],
  [-269441, -23479, 449124, 391524, 12033, 122791],
  [-243329, -9726, 391524, 426091, 779, 122868],
  [-197476, -34295, 12033, 779, 60508, -6261],
  [-115825, 37165, 122791, 122868, -6261, 132563]
]

private def basis10 : List (List (ℤ × M5)) := [
  [(1, (0, 0, 0, 0, 3))],
  [(1, (0, 0, 0, 2, 1)), (1, (0, 0, 2, 0, 1))],
  [(1, (0, 0, 1, 1, 1))],
  [(1, (0, 2, 0, 0, 1)), (1, (2, 0, 0, 0, 1))],
  [(1, (1, 1, 0, 0, 1))]
]

private def gram10 : List (List ℤ) := [
  [3805528, 1945932, 2275154, -329194, 467206],
  [1945932, 2136449, 2238244, 130658, 780004],
  [2275154, 2238244, 2989344, 22336, 1154372],
  [-329194, 130658, 22336, 305776, 292932],
  [467206, 780004, 1154372, 292932, 1385336]
]

private def basis11 : List (List (ℤ × M5)) := [
  [(1, (0, 0, 0, 2, 1)), (-1, (0, 0, 2, 0, 1))],
  [(1, (0, 2, 0, 0, 1)), (-1, (2, 0, 0, 0, 1))]
]

private def gram11 : List (List ℤ) := [
  [503515, 144560],
  [144560, 274524]
]

private def basis12 : List (List (ℤ × M5)) := [
  [(1, (0, 0, 0, 1, 2)), (1, (0, 0, 1, 0, 2))],
  [(1, (0, 0, 0, 3, 0)), (1, (0, 0, 3, 0, 0))],
  [(1, (0, 0, 1, 2, 0)), (1, (0, 0, 2, 1, 0))],
  [(1, (0, 2, 0, 1, 0)), (1, (2, 0, 1, 0, 0))],
  [(1, (0, 2, 1, 0, 0)), (1, (2, 0, 0, 1, 0))],
  [(1, (1, 1, 0, 1, 0)), (1, (1, 1, 1, 0, 0))]
]

private def gram12 : List (List ℤ) := [
  [4134722, 486232, 784657, 414523, -436305, 870153],
  [486232, 125966, 123357, 53544, -22030, 106383],
  [784657, 123357, 217263, 97317, -86757, 183870],
  [414523, 53544, 97317, 143137, 10785, 106944],
  [-436305, -22030, -86757, 10785, 228234, -140300],
  [870153, 106383, 183870, 106944, -140300, 293259]
]

private def basis13 : List (List (ℤ × M5)) := [
  [(1, (0, 0, 0, 1, 2)), (-1, (0, 0, 1, 0, 2))],
  [(1, (0, 0, 0, 3, 0)), (-1, (0, 0, 3, 0, 0))],
  [(1, (0, 0, 1, 2, 0)), (-1, (0, 0, 2, 1, 0))],
  [(1, (0, 2, 0, 1, 0)), (-1, (2, 0, 1, 0, 0))],
  [(1, (0, 2, 1, 0, 0)), (-1, (2, 0, 0, 1, 0))],
  [(1, (1, 1, 0, 1, 0)), (-1, (1, 1, 1, 0, 0))]
]

private def gram13 : List (List ℤ) := [
  [463870, -66892, -9069, 233625, 108829, -109921],
  [-66892, 122258, 33885, -60494, -26650, 54935],
  [-9069, 33885, 29237, -22319, -3837, 21776],
  [233625, -60494, -22319, 306671, 90465, -182346],
  [108829, -26650, -3837, 90465, 40014, -59298],
  [-109921, 54935, 21776, -182346, -59298, 130017]
]

private def basis14 : List (List (ℤ × M5)) := [
  [(1, (0, 1, 0, 1, 1)), (1, (1, 0, 1, 0, 1))],
  [(1, (0, 1, 1, 0, 1)), (1, (1, 0, 0, 1, 1))]
]

private def gram14 : List (List ℤ) := [
  [1621348, 478281],
  [478281, 551925]
]

private def basis15 : List (List (ℤ × M5)) := [
  [(1, (0, 1, 0, 1, 1)), (-1, (1, 0, 1, 0, 1))],
  [(1, (0, 1, 1, 0, 1)), (-1, (1, 0, 0, 1, 1))]
]

private def gram15 : List (List ℤ) := [
  [170528, 172883],
  [172883, 332007]
]

private def shPure : M5 := (0, 0, 0, 0, 0)
private def shAB : M5 := (1, 1, 0, 0, 0)

private def sosAllTerms : List (ℤ × M5) :=
  gramTerms shPure gram0 basis0 ++
  gramTerms shPure gram1 basis1 ++
  gramTerms shPure gram2 basis2 ++
  gramTerms shPure gram3 basis3 ++
  gramTerms shPure gram4 basis4 ++
  gramTerms shPure gram5 basis5 ++
  gramTerms shPure gram6 basis6 ++
  gramTerms shPure gram7 basis7 ++
  gramTerms shAB gram8 basis8 ++
  gramTerms shAB gram9 basis9 ++
  gramTerms shAB gram10 basis10 ++
  gramTerms shAB gram11 basis11 ++
  gramTerms shAB gram12 basis12 ++
  gramTerms shAB gram13 basis13 ++
  gramTerms shAB gram14 basis14 ++
  gramTerms shAB gram15 basis15

private def targetTerms : List (ℤ × M5) := [
  (1600000, (0, 0, 0, 0, 8)),
  (12800000, (0, 0, 0, 2, 6)),
  (16000000, (0, 0, 0, 4, 4)),
  (6400000, (0, 0, 0, 6, 2)),
  (800000, (0, 0, 0, 8, 0)),
  (19200000, (0, 0, 1, 1, 6)),
  (25600000, (0, 0, 1, 3, 4)),
  (6400000, (0, 0, 1, 5, 2)),
  (12800000, (0, 0, 2, 0, 6)),
  (28800000, (0, 0, 2, 2, 4)),
  (6400000, (0, 0, 2, 4, 2)),
  (25600000, (0, 0, 3, 1, 4)),
  (6400000, (0, 0, 3, 3, 2)),
  (16000000, (0, 0, 4, 0, 4)),
  (6400000, (0, 0, 4, 2, 2)),
  (6400000, (0, 0, 5, 1, 2)),
  (6400000, (0, 0, 6, 0, 2)),
  (800000, (0, 0, 8, 0, 0)),
  (6400000, (0, 2, 0, 2, 4)),
  (9600000, (0, 2, 0, 4, 2)),
  (3200000, (0, 2, 0, 6, 0)),
  (-3200000, (0, 2, 2, 0, 4)),
  (-6400000, (0, 2, 2, 2, 2)),
  (-6400000, (0, 2, 3, 1, 2)),
  (-3200000, (0, 2, 4, 0, 2)),
  (3200000, (0, 4, 0, 0, 4)),
  (4800000, (0, 4, 0, 4, 0)),
  (-6400000, (0, 4, 1, 1, 2)),
  (-3200000, (0, 6, 0, 0, 2)),
  (3200000, (0, 6, 0, 2, 0)),
  (729832, (0, 8, 0, 0, 0)),
  (6400000, (1, 1, 0, 0, 6)),
  (25600000, (1, 1, 0, 2, 4)),
  (12800000, (1, 1, 0, 4, 2)),
  (38400000, (1, 1, 1, 1, 4)),
  (25600000, (1, 1, 1, 3, 2)),
  (25600000, (1, 1, 2, 0, 4)),
  (32000000, (1, 1, 2, 2, 2)),
  (25600000, (1, 1, 3, 1, 2)),
  (12800000, (1, 1, 4, 0, 2)),
  (12800000, (1, 3, 0, 2, 2)),
  (-6400000, (1, 3, 2, 0, 2)),
  (-3200000, (2, 0, 0, 2, 4)),
  (-3200000, (2, 0, 0, 4, 2)),
  (-6400000, (2, 0, 1, 3, 2)),
  (6400000, (2, 0, 2, 0, 4)),
  (-6400000, (2, 0, 2, 2, 2)),
  (9600000, (2, 0, 4, 0, 2)),
  (3200000, (2, 0, 6, 0, 0)),
  (3200000, (2, 2, 0, 0, 4)),
  (12800000, (2, 2, 0, 2, 2)),
  (32000000, (2, 2, 1, 1, 2)),
  (12800000, (2, 2, 2, 0, 2)),
  (3200000, (2, 4, 0, 0, 2)),
  (-6400000, (3, 1, 0, 2, 2)),
  (12800000, (3, 1, 2, 0, 2)),
  (6400000, (3, 3, 0, 0, 2)),
  (3200000, (4, 0, 0, 0, 4)),
  (-6400000, (4, 0, 1, 1, 2)),
  (4800000, (4, 0, 4, 0, 0)),
  (3200000, (4, 2, 0, 0, 2)),
  (-3200000, (6, 0, 0, 0, 2)),
  (3200000, (6, 0, 2, 0, 0)),
  (729832, (8, 0, 0, 0, 0))
]

private lemma gram0_pd : bareissPosDef 1 16 gram0 = true := by decide
private lemma gram1_pd : bareissPosDef 1 10 gram1 = true := by decide
private lemma gram2_pd : bareissPosDef 1 6 gram2 = true := by decide
private lemma gram3_pd : bareissPosDef 1 6 gram3 = true := by decide
private lemma gram4_pd : bareissPosDef 1 10 gram4 = true := by decide
private lemma gram5_pd : bareissPosDef 1 10 gram5 = true := by decide
private lemma gram6_pd : bareissPosDef 1 6 gram6 = true := by decide
private lemma gram7_pd : bareissPosDef 1 6 gram7 = true := by decide
private lemma gram8_pd : bareissPosDef 1 6 gram8 = true := by decide
private lemma gram9_pd : bareissPosDef 1 6 gram9 = true := by decide
private lemma gram10_pd : bareissPosDef 1 5 gram10 = true := by decide
private lemma gram11_pd : bareissPosDef 1 2 gram11 = true := by decide
private lemma gram12_pd : bareissPosDef 1 6 gram12 = true := by decide
private lemma gram13_pd : bareissPosDef 1 6 gram13 = true := by decide
private lemma gram14_pd : bareissPosDef 1 2 gram14 = true := by decide
private lemma gram15_pd : bareissPosDef 1 2 gram15 = true := by decide

private lemma sos_poly_eq : polyNorm sosAllTerms = polyNorm targetTerms := by decide

private lemma unconstrained_2x2_poly_nonneg {a b u v r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ lin5Eval a b u v r targetTerms := by
  have heq : lin5Eval a b u v r sosAllTerms = lin5Eval a b u v r targetTerms := by
    rw [← lin5Eval_polyNorm, sos_poly_eq, lin5Eval_polyNorm]
  rw [← heq]
  have hshPure : m5Eval a b u v r shPure = 1 := by simp [m5Eval, shPure]
  have hshAB : m5Eval a b u v r shAB = a * b := by simp [m5Eval, shAB]
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hnn : ∀ (k : ℕ) (X : List (List ℤ)) (ts : List (List (ℤ × M5))),
      bareissPosDef 1 k X = true →
      0 ≤ gramForm X (ts.map fun t => scalar1 (lin5Eval a b u v r t)) := fun k X ts hpd =>
    bareissPosDef_gram_nonneg k 1 X _ (by norm_num) hpd
  dsimp only [sosAllTerms]
  simp only [lin5Eval_append, lin5Eval_gramTerms, hshPure, hshAB, one_mul]

  have h0 : 0 ≤ gramForm gram0 (basis0.map fun t => scalar1 (lin5Eval a b u v r t)) := hnn 16 gram0 basis0 gram0_pd
  have h1 : 0 ≤ gramForm gram1 (basis1.map fun t => scalar1 (lin5Eval a b u v r t)) := hnn 10 gram1 basis1 gram1_pd
  have h2 : 0 ≤ gramForm gram2 (basis2.map fun t => scalar1 (lin5Eval a b u v r t)) := hnn 6 gram2 basis2 gram2_pd
  have h3 : 0 ≤ gramForm gram3 (basis3.map fun t => scalar1 (lin5Eval a b u v r t)) := hnn 6 gram3 basis3 gram3_pd
  have h4 : 0 ≤ gramForm gram4 (basis4.map fun t => scalar1 (lin5Eval a b u v r t)) := hnn 10 gram4 basis4 gram4_pd
  have h5 : 0 ≤ gramForm gram5 (basis5.map fun t => scalar1 (lin5Eval a b u v r t)) := hnn 10 gram5 basis5 gram5_pd
  have h6 : 0 ≤ gramForm gram6 (basis6.map fun t => scalar1 (lin5Eval a b u v r t)) := hnn 6 gram6 basis6 gram6_pd
  have h7 : 0 ≤ gramForm gram7 (basis7.map fun t => scalar1 (lin5Eval a b u v r t)) := hnn 6 gram7 basis7 gram7_pd
  have h8 : 0 ≤ a * b * gramForm gram8 (basis8.map fun t => scalar1 (lin5Eval a b u v r t)) := mul_nonneg hab (hnn 6 gram8 basis8 gram8_pd)
  have h9 : 0 ≤ a * b * gramForm gram9 (basis9.map fun t => scalar1 (lin5Eval a b u v r t)) := mul_nonneg hab (hnn 6 gram9 basis9 gram9_pd)
  have h10 : 0 ≤ a * b * gramForm gram10 (basis10.map fun t => scalar1 (lin5Eval a b u v r t)) := mul_nonneg hab (hnn 5 gram10 basis10 gram10_pd)
  have h11 : 0 ≤ a * b * gramForm gram11 (basis11.map fun t => scalar1 (lin5Eval a b u v r t)) := mul_nonneg hab (hnn 2 gram11 basis11 gram11_pd)
  have h12 : 0 ≤ a * b * gramForm gram12 (basis12.map fun t => scalar1 (lin5Eval a b u v r t)) := mul_nonneg hab (hnn 6 gram12 basis12 gram12_pd)
  have h13 : 0 ≤ a * b * gramForm gram13 (basis13.map fun t => scalar1 (lin5Eval a b u v r t)) := mul_nonneg hab (hnn 6 gram13 basis13 gram13_pd)
  have h14 : 0 ≤ a * b * gramForm gram14 (basis14.map fun t => scalar1 (lin5Eval a b u v r t)) := mul_nonneg hab (hnn 2 gram14 basis14 gram14_pd)
  have h15 : 0 ≤ a * b * gramForm gram15 (basis15.map fun t => scalar1 (lin5Eval a b u v r t)) := mul_nonneg hab (hnn 2 gram15 basis15 gram15_pd)
  linarith

/-- **Unconstrained Diagonalized `2 × 2` Octic Lower Bound:**
For every `a, b, u, v, r : ℝ` with `0 ≤ a`, `0 ≤ b`, setting `A = diag(a, b)` and `B = !![u, r; r, v]`,
we have `(8771 / 100000) * (a⁸ + b⁸) ≤ ‖(A + i B)⁴‖_F²`. -/
theorem octic_2x2_diag_unconstrained_bound {a b u v r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), 0; 0, (b : ℂ)]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![(u : ℂ), (r : ℂ); (r : ℂ), (v : ℂ)]
    let V := A + Complex.I • B
    (8771 / 100000 : ℝ) * (a ^ 8 + b ^ 8) ≤ frobSq ((V * V) * (V * V)) := by
  intro A B V
  have hpoly : 0 ≤ lin5Eval a b u v r targetTerms := unconstrained_2x2_poly_nonneg ha hb
  -- Expand V² and V⁴ explicitly in real and imaginary components to keep `ring` instantaneous
  set x00 : ℂ := ⟨a ^ 2 - u ^ 2 - r ^ 2, 2 * a * u⟩
  set x01 : ℂ := ⟨-(r * (u + v)), r * (a + b)⟩
  set x11 : ℂ := ⟨b ^ 2 - v ^ 2 - r ^ 2, 2 * b * v⟩
  have hV2 : V * V = !![x00, x01; x01, x11] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;>
        simp [V, A, B, x00, x01, x11, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
  set y00 : ℂ := x00 * x00 + x01 * x01
  set y01 : ℂ := x01 * (x00 + x11)
  set y11 : ℂ := x01 * x01 + x11 * x11
  have hV4 : (V * V) * (V * V) = !![y00, y01; y01, y11] := by
    rw [hV2]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [y00, y01, y11, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  have hfrob : frobSq ((V * V) * (V * V)) =
      (y00.re ^ 2 + y00.im ^ 2) + 2 * (y01.re ^ 2 + y01.im ^ 2) + (y11.re ^ 2 + y11.im ^ 2) := by
    rw [hV4]
    unfold frobSq
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hmatch : (800000 : ℝ) * (frobSq ((V * V) * (V * V)) - (8771 / 100000 : ℝ) * (a ^ 8 + b ^ 8)) =
      lin5Eval a b u v r targetTerms := by
    rw [hfrob]
    dsimp only [y00, y01, y11, x00, x01, x11, targetTerms, lin5Eval, m5Eval]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Int.cast_ofNat, Int.cast_neg, pow_zero, pow_one, one_mul, mul_one]
    ring
  linarith

end Octic2x2UnconstrainedSOS

end MatrixInequalities
