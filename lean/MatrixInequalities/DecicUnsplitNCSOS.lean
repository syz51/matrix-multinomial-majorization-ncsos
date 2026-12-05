import MatrixInequalities.NCSOSWordAlgebra

/-!
# All-`n` Decic `69/10000` Unsplit NC-SOS Inequality 

Certifies the all-`n` unsplit decic `69/10000` NC-SOS inequality:
Coordinate-free all-`n` decic NC-SOS `(69/10000) Re tr(A¹⁰) ≤ ‖(A + i B)⁵‖_F²`
for every finite `n`, every PSD `A ≥ 0`, and every Hermitian `B`, via `4` Bareiss-certified
integer Gram blocks (`48` squares total).
-/

open scoped Matrix BigOperators ComplexOrder

universe u

namespace MatrixInequalities

namespace DecicCertData

def x5_2 : List (ℤ × List Sym2) := [(1, [.A, .A, .A, .A, .A]), (-1, [.A, .A, .A, .B, .B]), (-1, [.A, .A, .B, .A, .B]), (-1, [.A, .A, .B, .B, .A]), (-1, [.A, .B, .A, .A, .B]), (-1, [.A, .B, .A, .B, .A]), (-1, [.A, .B, .B, .A, .A]), (1, [.A, .B, .B, .B, .B]), (-1, [.B, .A, .A, .A, .B]), (-1, [.B, .A, .A, .B, .A]), (-1, [.B, .A, .B, .A, .A]), (1, [.B, .A, .B, .B, .B]), (-1, [.B, .B, .A, .A, .A]), (1, [.B, .B, .A, .B, .B]), (1, [.B, .B, .B, .A, .B]), (1, [.B, .B, .B, .B, .A])]
def y5_2 : List (ℤ × List Sym2) := [(1, [.A, .A, .A, .A, .B]), (1, [.A, .A, .A, .B, .A]), (1, [.A, .A, .B, .A, .A]), (-1, [.A, .A, .B, .B, .B]), (1, [.A, .B, .A, .A, .A]), (-1, [.A, .B, .A, .B, .B]), (-1, [.A, .B, .B, .A, .B]), (-1, [.A, .B, .B, .B, .A]), (1, [.B, .A, .A, .A, .A]), (-1, [.B, .A, .A, .B, .B]), (-1, [.B, .A, .B, .A, .B]), (-1, [.B, .A, .B, .B, .A]), (-1, [.B, .B, .A, .A, .B]), (-1, [.B, .B, .A, .B, .A]), (-1, [.B, .B, .B, .A, .A]), (1, [.B, .B, .B, .B, .B])]

def d5blk0_B : List (List (ℤ × List Sym2)) := [[(1, [.A, .A, .A, .A, .A])], [(1, [.A, .A, .A, .B, .B])], [(1, [.A, .A, .B, .A, .B])], [(1, [.A, .A, .B, .B, .A])], [(1, [.A, .B, .A, .A, .B])], [(1, [.A, .B, .A, .B, .A])], [(1, [.A, .B, .B, .A, .A])], [(1, [.A, .B, .B, .B, .B])], [(1, [.B, .A, .A, .A, .B])], [(1, [.B, .A, .A, .B, .A])], [(1, [.B, .A, .B, .A, .A])], [(1, [.B, .A, .B, .B, .B])], [(1, [.B, .B, .A, .A, .A])], [(1, [.B, .B, .A, .B, .B])], [(1, [.B, .B, .B, .A, .B])], [(1, [.B, .B, .B, .B, .A])]]
def d5blk0_X : List (List ℤ) := [
  [387424, -21300, 165570, -506146, 89210, -1397252, -506146, 30064, 15660, 89208, 165566, -16156, -21300, 11130, -16152, 30064],
  [-21300, 52340, -301862, -553774, 49480, 141352, 607506, -90138, 650, -57902, 231662, 43802, -39903, -2028, -45128, 71110],
  [165570, -301862, 2684216, 3526818, -984016, -1398758, -3951258, 523756, -260, 781498, -1624504, -286884, 231662, 4298, 287422, -407554],
  [-506146, -553774, 3526818, 10433426, -1421166, 1814258, -9110346, 976148, -20784, 1189074, -3951258, -629012, 607508, -13944, 671886, -1052300],
  [89210, 49480, -984016, -1421166, 970952, -268286, 1189074, -90532, 6716, -624160, 781500, 84510, -57898, 6852, -98522, 96180],
  [-1397252, 141352, -1398758, 1814258, -268286, 7076726, 1814258, -215426, -44278, -268286, -1398756, 45784, 141352, -47508, 45784, -215426],
  [-506146, 607506, -3951258, -9110346, 1189074, 1814258, 10433426, -1052296, -20784, -1421166, 3526818, 671886, -553774, -13942, -629012, 976148],
  [30064, -90138, 523756, 976148, -90532, -215426, -1052296, 156914, -926, 96180, -407554, -76764, 71110, 1420, 78650, -125271],
  [15660, 650, -260, -20784, 6716, -44278, -20784, -926, 2910, 6716, -260, -2966, 654, -328, -2966, -926],
  [89208, -57902, 781498, 1189074, -624160, -268286, -1421166, 96180, 6716, 970952, -984012, -98522, 49480, 6852, 84510, -90534],
  [165566, 231662, -1624504, -3951258, 781500, -1398756, 3526818, -407554, -260, -984012, 2684216, 287418, -301862, 4298, -286882, 523756],
  [-16156, 43802, -286884, -629012, 84510, 45784, 671886, -76764, -2966, -98522, 287418, 51540, -45128, 328, -45436, 78652],
  [-21300, -39903, 231662, 607508, -57898, 141352, -553774, 71110, 654, 49480, -301862, -45128, 52340, -2024, 43802, -90136],
  [11130, -2028, 4298, -13944, 6852, -47508, -13942, 1420, -328, 6852, 4298, 328, -2024, 3196, 328, 1420],
  [-16152, -45128, 287422, 671886, -98522, 45784, -629012, 78650, -2966, 84510, -286882, -45436, 43802, 328, 51540, -76764],
  [30064, 71110, -407554, -1052300, 96180, -215426, 976148, -125271, -926, -90534, 523756, 78652, -90136, 1420, -76764, 156914]
]
def d5blk1_B : List (List (ℤ × List Sym2)) := [[(1, [.A, .A, .A, .A, .B])], [(1, [.A, .A, .A, .B, .A])], [(1, [.A, .A, .B, .A, .A])], [(1, [.A, .A, .B, .B, .B])], [(1, [.A, .B, .A, .A, .A])], [(1, [.A, .B, .A, .B, .B])], [(1, [.A, .B, .B, .A, .B])], [(1, [.A, .B, .B, .B, .A])], [(1, [.B, .A, .A, .A, .A])], [(1, [.B, .A, .A, .B, .B])], [(1, [.B, .A, .B, .A, .B])], [(1, [.B, .A, .B, .B, .A])], [(1, [.B, .B, .A, .A, .B])], [(1, [.B, .B, .A, .B, .A])], [(1, [.B, .B, .B, .A, .A])], [(1, [.B, .B, .B, .B, .B])]]
def d5blk1_X : List (List ℤ) := [
  [540458, -49418, -376004, -363702, 248600, -1365244, -902182, 856498, 53783, -363204, -552864, 393494, -363050, -92988, -373982, 478180],
  [-49418, 8849746, -2468488, 2269900, 8538860, -2300910, -3103032, -11091970, 248600, 2174482, -671574, -3896694, 2174418, -3086570, 2276488, -2875980],
  [-376004, -2468488, 2859878, 135088, -2468488, 1606554, 793576, 599608, -376004, 144108, 1174122, 793576, 144108, 1606554, 135088, -187522],
  [-363702, 2269900, 135088, 1223914, 2276488, 309348, -789312, -4584576, -373982, 1184294, 748336, -759984, 1184302, 336554, 1222171, -1563416],
  [248600, 8538860, -2468488, 2276488, 8849746, -3086570, -3896694, -11091970, -49418, 2174418, -671574, -3103032, 2174482, -2300910, 2269900, -2875980],
  [-1365244, -2300910, 1606554, 309348, -3086570, 4580194, 3146028, 848484, -92988, 333984, 1751266, -240130, 334760, 862434, 336554, -437084],
  [-902182, -3103032, 793576, -789312, -3896694, 3146028, 3497910, 4284600, 393494, -734326, 383818, 45564, -735012, -240130, -759984, 972810],
  [856498, -11091970, 599608, -4584576, -11091970, 848484, 4284600, 18865946, 856498, -4422792, -1594100, 4284600, -4422792, 848484, -4584576, 5842042],
  [53783, 248600, -376004, -373982, -49418, -92988, 393494, 856498, 540458, -363050, -552864, -902182, -363204, -1365244, -363702, 478180],
  [-363204, 2174482, 144108, 1184294, 2174418, 333984, -734326, -4422792, -363050, 1147944, 738288, -735012, 1147674, 334760, 1184302, -1515042],
  [-552864, -671574, 1174122, 748336, -671574, 1751266, 383818, -1594100, -552864, 738288, 1793488, 383818, 738288, 1751266, 748336, -972304],
  [393494, -3896694, 793576, -759984, -3103032, -240130, 45564, 4284600, -902182, -735012, 383818, 3497910, -734326, 3146028, -789312, 972810],
  [-363050, 2174418, 144108, 1184302, 2174482, 334760, -735012, -4422792, -363204, 1147674, 738288, -734326, 1147944, 333984, 1184294, -1515042],
  [-92988, -3086570, 1606554, 336554, -2300910, 862434, -240130, 848484, -1365244, 334760, 1751266, 3146028, 333984, 4580194, 309348, -437084],
  [-373982, 2276488, 135088, 1222171, 2269900, 336554, -759984, -4584576, -363702, 1184302, 748336, -789312, 1184294, 309348, 1223914, -1563414],
  [478180, -2875980, -187522, -1563416, -2875980, -437084, 972810, 5842042, 478180, -1515042, -972304, 972810, -1515042, -437084, -1563414, 2000000]
]
def d5blk2_B : List (List (ℤ × List Sym2)) := [[(1, [.A, .A, .A, .A])], [(1, [.A, .A, .B, .B])], [(1, [.A, .B, .A, .B])], [(1, [.A, .B, .B, .A])], [(1, [.B, .A, .A, .B])], [(1, [.B, .A, .B, .A])], [(1, [.B, .B, .A, .A])], [(1, [.B, .B, .B, .B])]]
def d5blk2_X : List (List ℤ) := [
  [799388, -381773, -897588, -1979237, -1159664, -897588, -381773, 1307468],
  [-381773, 2450391, 122533, -2230585, 3177024, 415556, 2305870, -3126477],
  [-897588, 122533, 3092470, 2446546, 949863, -867347, 415556, -1271925],
  [-1979237, -2230585, 2446546, 9537054, -818658, 2446546, -2230585, 294024],
  [-1159664, 3177024, 949863, -818658, 5444995, 949863, 3177024, -5099394],
  [-897588, 415556, -867347, 2446546, 949863, 3092470, 122533, -1271925],
  [-381773, 2305870, 415556, -2230585, 3177024, 122533, 2450391, -3126477],
  [1307468, -3126477, -1271925, 294024, -5099394, -1271925, -3126477, 5169109]
]
def d5blk3_B : List (List (ℤ × List Sym2)) := [[(1, [.A, .A, .A, .B])], [(1, [.A, .A, .B, .A])], [(1, [.A, .B, .A, .A])], [(1, [.A, .B, .B, .B])], [(1, [.B, .A, .A, .A])], [(1, [.B, .A, .B, .B])], [(1, [.B, .B, .A, .B])], [(1, [.B, .B, .B, .A])]]
def d5blk3_X : List (List ℤ) := [
  [1377652, -989207, 1311308, -1721569, -155408, -1217346, -1082176, 1212412],
  [-989207, 2589442, -2355883, 1609882, 1311308, -439772, -290864, -1788472],
  [1311308, -2355883, 2589442, -1788472, -989207, -290864, -439772, 1609882],
  [-1721569, 1609882, -1788472, 3629868, 1212412, 1175777, -183044, -3401409],
  [-155408, 1311308, -989207, 1212412, 1377652, -1082176, -1217346, -1721569],
  [-1217346, -439772, -290864, 1175777, -1082176, 2880066, 1597629, -183044],
  [-1082176, -290864, -439772, -183044, -1217346, 1597629, 2880066, 1175777],
  [1212412, -1788472, 1609882, -3401409, -1721569, -183044, 1175777, 3629868]
]

def r5Residual : List (List Sym2 × ℤ) :=
  let a0 := addPolyPair2 2000000 false x5_2 x5_2 []
  let a1 := addPolyPair2 2000000 false y5_2 y5_2 a0
  let a2 := assocAddInt (canonWord2 [.A, .A, .A, .A, .A, .A, .A, .A, .A, .A]) (-13800) a1
  let a3 := addGramBlock2 (-1) false d5blk0_X d5blk0_B a2
  let a4 := addGramBlock2 (-1) false d5blk1_X d5blk1_B a3
  let a5 := addGramBlock2 (-2) true d5blk2_X d5blk2_B a4
  let a6 := addGramBlock2 (-2) true d5blk3_X d5blk3_B a5
  a6

set_option maxRecDepth 16384 in
lemma r5Residual_zero : r5Residual.all (fun kv => kv.2 == 0) = true := by decide
lemma d5blk0_pd : bareissPosDef 1 16 d5blk0_X = true := by decide
lemma d5blk1_pd : bareissPosDef 1 16 d5blk1_X = true := by decide
lemma d5blk2_pd : bareissPosDef 1 8 d5blk2_X = true := by decide
lemma d5blk3_pd : bareissPosDef 1 8 d5blk3_X = true := by decide

end DecicCertData

section DecicTheorem

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma V5_sym2_decomp {A B : Matrix n n ℂ} :
    let V := A + Complex.I • B
    (V * V) * (V * V) * V =
      evalPoly2 A B DecicCertData.x5_2 + Complex.I • evalPoly2 A B DecicCertData.y5_2 := by
  intro V
  let X2 := A * A - B * B
  let Y2 := A * B + B * A
  have hV2 : V * V = X2 + Complex.I • Y2 := by
    simp only [V, X2, Y2, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]; ring
  let X4 := X2 * X2 - Y2 * Y2
  let Y4 := X2 * Y2 + Y2 * X2
  have hV4 : (V * V) * (V * V) = X4 + Complex.I • Y4 := by
    rw [hV2]
    simp only [X4, Y4, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hV4]
  have hX5 : X4 * A - Y4 * B = evalPoly2 A B DecicCertData.x5_2 := by
    simp only [X4, Y4, X2, Y2, DecicCertData.x5_2, evalPoly2, matWord2, evalSym2,
      Matrix.mul_one, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    norm_num; ring
  have hY5 : X4 * B + Y4 * A = evalPoly2 A B DecicCertData.y5_2 := by
    simp only [X4, Y4, X2, Y2, DecicCertData.y5_2, evalPoly2, matWord2, evalSym2,
      Matrix.mul_one, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    norm_num; ring
  rw [← hX5, ← hY5]
  simp only [V, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf; simp [Complex.I_sq]; ring

private lemma x5_2_herm {A B : Matrix n n ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (evalPoly2 A B DecicCertData.x5_2)ᴴ = evalPoly2 A B DecicCertData.x5_2 := by
  simp only [DecicCertData.x5_2, evalPoly2, matWord2, evalSym2, Matrix.mul_one, add_zero,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA, hB,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num; ring

private lemma y5_2_herm {A B : Matrix n n ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (evalPoly2 A B DecicCertData.y5_2)ᴴ = evalPoly2 A B DecicCertData.y5_2 := by
  simp only [DecicCertData.y5_2, evalPoly2, matWord2, evalSym2, Matrix.mul_one, add_zero,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA, hB,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num; ring

/-- **Unsplit Decic NC-SOS Bound (`69/10000`):**
For EVERY finite `n`, EVERY PSD `A ≥ 0`, and EVERY Hermitian `B`,
`(69/10000) * Re tr(A¹⁰) ≤ ‖(A + i B)⁵‖_F²`. -/
theorem decic_unsplit_69_10000_inequality {n : Type u} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    let A2 := A * A
    let A5 := A2 * A2 * A
    let V := A + Complex.I • B
    (69 / 10000 : ℝ) * ((A5 * A5).trace).re ≤ frobSq ((V * V) * (V * V) * V) := by
  intro A2 A5 V
  let R := psdSqrt hA
  have hRh : Rᴴ = R := (psdSqrt_isHermitian hA).eq
  have hR2 : R * R = A := psdSqrt_mul_self hA
  have hAh : Aᴴ = A := hA.isHermitian.eq
  have hBh : Bᴴ = B := hB.eq
  have hfrob : frobSq ((V * V) * (V * V) * V) =
      reTrMul (evalPoly2 A B DecicCertData.x5_2) (evalPoly2 A B DecicCertData.x5_2) +
      reTrMul (evalPoly2 A B DecicCertData.y5_2) (evalPoly2 A B DecicCertData.y5_2) := by
    rw [V5_sym2_decomp, frobSq_herm_add_I (x5_2_herm hAh hBh) (y5_2_herm hAh hBh)]
    rfl
  have hzero : evalAssocInt (trWord2 A B) DecicCertData.r5Residual = 0 :=
    evalAssocInt_zero_of_all_zero (trWord2 A B) _ DecicCertData.r5Residual_zero
  unfold DecicCertData.r5Residual at hzero
  simp only [evalAssocInt_addGramBlock2 hRh hR2 hAh hBh, evalAssocInt_assocAddInt,
    evalAssocInt_addPolyPair2 hRh hR2 hAh hBh, evalAssocInt, Bool.false_eq_true, ↓reduceIte] at hzero
  have hA10 : ((A5 * A5).trace).re =
      trWord2 A B (canonWord2 [.A, .A, .A, .A, .A, .A, .A, .A, .A, .A]) := by
    rw [← trWord2_eq_canon2 hAh hBh]
    simp [trWord2, matWord2, evalSym2, A5, A2, Matrix.mul_assoc]
  have hpd0 := bareissPosDef_gram_nonneg 16 1 _ (DecicCertData.d5blk0_B.map (fun p => evalPoly2 A B p)) (by norm_num) DecicCertData.d5blk0_pd
  have hpd1 := bareissPosDef_gram_nonneg 16 1 _ (DecicCertData.d5blk1_B.map (fun p => evalPoly2 A B p)) (by norm_num) DecicCertData.d5blk1_pd
  have hpd2 := bareissPosDef_gram_nonneg 8 1 _ (DecicCertData.d5blk2_B.map (fun p => R * evalPoly2 A B p * R)) (by norm_num) DecicCertData.d5blk2_pd
  have hpd3 := bareissPosDef_gram_nonneg 8 1 _ (DecicCertData.d5blk3_B.map (fun p => R * evalPoly2 A B p * R)) (by norm_num) DecicCertData.d5blk3_pd
  push_cast at hzero
  rw [hfrob, hA10]
  linarith

end DecicTheorem

/-! ## Concrete Non-Vacuity Witness -/

example : (69 / 10000 : ℝ) *
    (((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1 * (1 * 1) * 1 * ((1 * 1) * (1 * 1) * 1)).trace).re ≤
    frobSq (((1 + Complex.I • (0 : Matrix (Fin 2) (Fin 2) ℂ)) * (1 + Complex.I • 0)) *
      ((1 + Complex.I • 0) * (1 + Complex.I • 0)) * (1 + Complex.I • 0)) :=
  decic_unsplit_69_10000_inequality Matrix.PosSemidef.one Matrix.isHermitian_zero

end MatrixInequalities

