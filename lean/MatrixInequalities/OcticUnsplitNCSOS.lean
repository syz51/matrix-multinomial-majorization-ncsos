import MatrixInequalities.NCSOSWordAlgebra

/-!
# Coordinate-Free All-`n` Octic `5/64` Unsplit NC-SOS Inequality 

Certifies the all-`n` unsplit octic `5/64` NC-SOS inequality:
For every finite `n`, every positive semidefinite `A ≥ 0`, and every Hermitian `B`,
`(5/64) Re tr(A⁸) ≤ ‖(A + i B)⁴‖_F²` via `8` Bareiss-certified integer Gram blocks (`17` squares).
-/

open scoped Matrix BigOperators ComplexOrder

universe u

namespace MatrixInequalities

namespace OcticUnsplitCertData

def x4_2 : List (ℤ × List Sym2) :=
  [(1, [.A, .A, .A, .A]), (-1, [.A, .A, .B, .B]), (-1, [.A, .B, .A, .B]), (-1, [.A, .B, .B, .A]),
   (-1, [.B, .A, .A, .B]), (-1, [.B, .A, .B, .A]), (-1, [.B, .B, .A, .A]), (1, [.B, .B, .B, .B])]

def y4_2 : List (ℤ × List Sym2) :=
  [(1, [.A, .A, .A, .B]), (1, [.A, .A, .B, .A]), (1, [.A, .B, .A, .A]), (-1, [.A, .B, .B, .B]),
   (1, [.B, .A, .A, .A]), (-1, [.B, .A, .B, .B]), (-1, [.B, .B, .A, .B]), (-1, [.B, .B, .B, .A])]

def u00ep_B : List (List (ℤ × List Sym2)) :=
  [[(1, [.A, .A, .A, .A])], [(1, [.A, .A, .B, .B]), (1, [.B, .B, .A, .A])],
   [(1, [.A, .B, .A, .B]), (1, [.B, .A, .B, .A])], [(1, [.A, .B, .B, .A])],
   [(1, [.B, .A, .A, .B])], [(1, [.B, .B, .B, .B])]]

def u00ep_X : List (List ℤ) := [
  [16787, 12772, -10436, -56920, 11852, -18680],
  [12772, 18680, -40, -54720, 17332, -27308],
  [-10436, -40, 16920, 25352, 0, 0],
  [-56920, -54720, 25352, 207600, -50776, 80000],
  [11852, 17332, 0, -50776, 16128, -25384],
  [-18680, -27308, 0, 80000, -25384, 40000]
]

def u00em_B : List (List (ℤ × List Sym2)) := [[(1, [.A, .B, .A, .B]), (-1, [.B, .A, .B, .A])]]
def u00em_X : List (List ℤ) := [[529]]

def u00op_B : List (List (ℤ × List Sym2)) := [[(1, [.A, .A, .B, .A]), (1, [.A, .B, .A, .A])]]
def u00op_X : List (List ℤ) := [[7891]]

def u00om_B : List (List (ℤ × List Sym2)) := [[(1, [.A, .A, .B, .A]), (-1, [.A, .B, .A, .A])]]
def u00om_X : List (List ℤ) := [[5553]]

def u11ep_B : List (List (ℤ × List Sym2)) :=
  [[(1, [.A, .A, .A])], [(1, [.A, .B, .B]), (1, [.B, .B, .A])], [(1, [.B, .A, .B])]]
def u11ep_X : List (List ℤ) := [
  [2511, -3039, -5645],
  [-3039, 3681, 6836],
  [-5645, 6836, 14234]
]

def u11em_B : List (List (ℤ × List Sym2)) := [[(1, [.A, .B, .B]), (-1, [.B, .B, .A])]]
def u11em_X : List (List ℤ) := [[9999]]

def u11op_B : List (List (ℤ × List Sym2)) :=
  [[(1, [.A, .A, .B]), (1, [.B, .A, .A])], [(1, [.A, .B, .A])], [(1, [.B, .B, .B])]]
def u11op_X : List (List ℤ) := [
  [6789, -490, -9995],
  [-490, 12567, -4333],
  [-9995, -4333, 20000]
]

def u11om_B : List (List (ℤ × List Sym2)) := [[(1, [.A, .A, .B]), (-1, [.B, .A, .A])]]
def u11om_X : List (List ℤ) := [[293]]

def r4uResidual : List (List Sym2 × ℤ) :=
  let a0 := addPolyPair2 40000 false x4_2 x4_2 []
  let a1 := addPolyPair2 40000 false y4_2 y4_2 a0
  let a2 := assocAddInt (canonWord2 [.A, .A, .A, .A, .A, .A, .A, .A]) (-3125) a1
  let a3 := addGramBlock2 (-1) false u00ep_X u00ep_B a2
  let a4 := addGramBlock2 (-64) false u00em_X u00em_B a3
  let a5 := addGramBlock2 (-4) false u00op_X u00op_B a4
  let a6 := addGramBlock2 (-8) false u00om_X u00om_B a5
  let a7 := addGramBlock2 (-8) true u11ep_X u11ep_B a6
  let a8 := addGramBlock2 (-8) true u11em_X u11em_B a7
  let a9 := addGramBlock2 (-8) true u11op_X u11op_B a8
  let a10 := addGramBlock2 (-40) true u11om_X u11om_B a9
  a10

set_option maxRecDepth 8192 in
lemma r4uResidual_zero : r4uResidual.all (fun kv => kv.2 == 0) = true := by decide
lemma u00ep_pd : bareissPosDef 1 6 u00ep_X = true := by decide
lemma u00em_pd : bareissPosDef 1 1 u00em_X = true := by decide
lemma u00op_pd : bareissPosDef 1 1 u00op_X = true := by decide
lemma u00om_pd : bareissPosDef 1 1 u00om_X = true := by decide
lemma u11ep_pd : bareissPosDef 1 3 u11ep_X = true := by decide
lemma u11em_pd : bareissPosDef 1 1 u11em_X = true := by decide
lemma u11op_pd : bareissPosDef 1 3 u11op_X = true := by decide
lemma u11om_pd : bareissPosDef 1 1 u11om_X = true := by decide

end OcticUnsplitCertData

section OcticUnsplitMain

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma V4_sym2_decomp {A B : Matrix n n ℂ} :
    let V := A + Complex.I • B
    (V * V) * (V * V) =
      evalPoly2 A B OcticUnsplitCertData.x4_2 + Complex.I • evalPoly2 A B OcticUnsplitCertData.y4_2 := by
  intro V
  simp only [V, OcticUnsplitCertData.x4_2, OcticUnsplitCertData.y4_2, evalPoly2, matWord2, evalSym2,
    Matrix.mul_one, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma x4_2_herm {A B : Matrix n n ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (evalPoly2 A B OcticUnsplitCertData.x4_2)ᴴ = evalPoly2 A B OcticUnsplitCertData.x4_2 := by
  simp only [OcticUnsplitCertData.x4_2, evalPoly2, matWord2, evalSym2, Matrix.mul_one, add_zero,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA, hB,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num; ring

private lemma y4_2_herm {A B : Matrix n n ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (evalPoly2 A B OcticUnsplitCertData.y4_2)ᴴ = evalPoly2 A B OcticUnsplitCertData.y4_2 := by
  simp only [OcticUnsplitCertData.y4_2, evalPoly2, matWord2, evalSym2, Matrix.mul_one, add_zero,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA, hB,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num; ring

/-- **Unsplit Octic NC-SOS Bound (`5/64`):**
For EVERY finite `n`, EVERY PSD `A ≥ 0`, and EVERY Hermitian `B`,
`(5/64) * Re tr(A⁸) ≤ ‖(A + i B)⁴‖_F²`. -/
theorem octic_ncsos_5_64_inequality {n : Type u} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    let A2 := A * A
    let A4 := A2 * A2
    let V := A + Complex.I • B
    (5 / 64 : ℝ) * ((A4 * A4).trace).re ≤ frobSq ((V * V) * (V * V)) := by
  intro A2 A4 V
  let R := psdSqrt hA
  have hRh : Rᴴ = R := (psdSqrt_isHermitian hA).eq
  have hR2 : R * R = A := psdSqrt_mul_self hA
  have hAh : Aᴴ = A := hA.isHermitian.eq
  have hBh : Bᴴ = B := hB.eq
  have hfrob : frobSq ((V * V) * (V * V)) =
      reTrMul (evalPoly2 A B OcticUnsplitCertData.x4_2) (evalPoly2 A B OcticUnsplitCertData.x4_2) +
      reTrMul (evalPoly2 A B OcticUnsplitCertData.y4_2) (evalPoly2 A B OcticUnsplitCertData.y4_2) := by
    rw [V4_sym2_decomp, frobSq_herm_add_I (x4_2_herm hAh hBh) (y4_2_herm hAh hBh)]
    rfl
  have hzero : evalAssocInt (trWord2 A B) OcticUnsplitCertData.r4uResidual = 0 :=
    evalAssocInt_zero_of_all_zero (trWord2 A B) _ OcticUnsplitCertData.r4uResidual_zero
  unfold OcticUnsplitCertData.r4uResidual at hzero
  simp only [evalAssocInt_addGramBlock2 hRh hR2 hAh hBh, evalAssocInt_assocAddInt,
    evalAssocInt_addPolyPair2 hRh hR2 hAh hBh, evalAssocInt, Bool.false_eq_true, ↓reduceIte] at hzero
  have hA8 : ((A4 * A4).trace).re = trWord2 A B (canonWord2 [.A, .A, .A, .A, .A, .A, .A, .A]) := by
    rw [← trWord2_eq_canon2 hAh hBh]
    simp [trWord2, matWord2, evalSym2, A4, A2, Matrix.mul_assoc]
  have hpd0 := bareissPosDef_gram_nonneg 6 1 _ (OcticUnsplitCertData.u00ep_B.map (fun p => evalPoly2 A B p)) (by norm_num) OcticUnsplitCertData.u00ep_pd
  have hpd1 := bareissPosDef_gram_nonneg 1 1 _ (OcticUnsplitCertData.u00em_B.map (fun p => evalPoly2 A B p)) (by norm_num) OcticUnsplitCertData.u00em_pd
  have hpd2 := bareissPosDef_gram_nonneg 1 1 _ (OcticUnsplitCertData.u00op_B.map (fun p => evalPoly2 A B p)) (by norm_num) OcticUnsplitCertData.u00op_pd
  have hpd3 := bareissPosDef_gram_nonneg 1 1 _ (OcticUnsplitCertData.u00om_B.map (fun p => evalPoly2 A B p)) (by norm_num) OcticUnsplitCertData.u00om_pd
  have hpd4 := bareissPosDef_gram_nonneg 3 1 _ (OcticUnsplitCertData.u11ep_B.map (fun p => R * evalPoly2 A B p * R)) (by norm_num) OcticUnsplitCertData.u11ep_pd
  have hpd5 := bareissPosDef_gram_nonneg 1 1 _ (OcticUnsplitCertData.u11em_B.map (fun p => R * evalPoly2 A B p * R)) (by norm_num) OcticUnsplitCertData.u11em_pd
  have hpd6 := bareissPosDef_gram_nonneg 3 1 _ (OcticUnsplitCertData.u11op_B.map (fun p => R * evalPoly2 A B p * R)) (by norm_num) OcticUnsplitCertData.u11op_pd
  have hpd7 := bareissPosDef_gram_nonneg 1 1 _ (OcticUnsplitCertData.u11om_B.map (fun p => R * evalPoly2 A B p * R)) (by norm_num) OcticUnsplitCertData.u11om_pd
  push_cast at hzero
  rw [hfrob, hA8]
  linarith

end OcticUnsplitMain

/-! ## Concrete Non-Vacuity Witness -/

example : (5 / 64 : ℝ) * (((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1 * (1 * 1) * ((1 * 1) * (1 * 1))).trace).re ≤
    frobSq (((1 + Complex.I • (0 : Matrix (Fin 2) (Fin 2) ℂ)) * (1 + Complex.I • 0)) *
      ((1 + Complex.I • 0) * (1 + Complex.I • 0))) :=
  octic_ncsos_5_64_inequality Matrix.PosSemidef.one Matrix.isHermitian_zero

end MatrixInequalities
