/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`lattices/PaperDetails/Common/{Exterior,Tensors}.lean`, `lattices/proof/QLStatement/Base/Math/Tensor.lean`).
Local modifications: consolidated exterior/compound-matrix and tensor-family definitions; converted to non-module Lean `v4.36.0`; added concrete non-vacuity `example` witness.
-/
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Exterior and tensor powers in coordinates (paper 1) -/


namespace QL

open Matrix

/-- The span of the values of `μ` at the tuples with entries in the sets `s j`. -/
def multiSpan (S : Type*) {ι N : Type*} {M : ι → Type*} [Semiring S] [AddCommMonoid N] [Module S N]
    (μ : (∀ j, M j) → N) (s : ∀ j, Set (M j)) : Submodule S N := .span S {z | ∃ x, (∀ j, x j ∈ s j) ∧ z = μ x}

section

open Set.powersetCard

variable {R : Type*} [CommRing R] {m n δ c : ℕ}

/-- The sets of `c` indices below `δ`, which index the basis `e_S` of `∧^c`. -/
abbrev IndexSubset (δ c : ℕ) : Type := Set.powersetCard (Fin δ) c

/-- The increasing enumeration of a set of indices. -/
abbrev IndexSubset.increasingList (S : IndexSubset δ c) : Fin c ↪o Fin δ := ofFinEmbEquiv.symm S

/-- The matrix of `∧^c g`, whose entries are the minors of `g` of size `c`. -/
def compound (c : ℕ) (g : Matrix (Fin m) (Fin n) R) : Matrix (IndexSubset m c) (IndexSubset n c) R :=
  of fun S T => (g.submatrix S.increasingList T.increasingList).det

/-- The set has `c` members. -/
theorem IndexSubset.card (S : IndexSubset δ c) : S.1.card = c := S.2

/-- There are at most `δ` indices. -/
theorem IndexSubset.le (S : IndexSubset δ c) : c ≤ δ := by
  simpa [S.card] using S.1.card_le_univ

/-- The exterior product `x_1 ∧ … ∧ x_c` in the basis `e_S`: its coordinate at `S` is the determinant of the entries
of the `x_r` in the places of `S`. -/
def wedge : (Fin δ → R) [⋀^Fin c]→ₗ[R] (IndexSubset δ c → R) :=
  .pi fun S => detRowAlternating.compLinearMap (.funLeft R R S.increasingList)

variable (c) in
/-- `∧^c W`, the span of the `x_1 ∧ … ∧ x_c` with `x_r ∈ W`. -/
abbrev wedgeSpan {S : Type*} [CommRing S] [Module S R] (W : Submodule S (Fin δ → R)) :
    Submodule S (IndexSubset δ c → R) := multiSpan S wedge fun _ => W

end

variable {R : Type*} [CommRing R] {J : Type*} [Fintype J] {σ τ : J → Type*}

/-- The tensor `⨂_j x_j`: its coordinate at `a` is the product of the `x_j (a_j)`. -/
def tensorOfFamily : MultilinearMap (RingHom.id R) (fun j => σ j → R) ((∀ j, σ j) → R) :=
  .pi fun a => (MultilinearMap.mkPiAlgebra R J R).compLinearMap fun j => .proj (a j)

/-- The module `⨂_j X_j`, spanned by the pure tensors. -/
abbrev tensorSpanOfFamily {S : Type*} [CommRing S] [Algebra S R] (X : ∀ j, Submodule S (σ j → R)) :
    Submodule S ((∀ j, σ j) → R) := multiSpan S tensorOfFamily fun j => X j

/-- The matrix of `⨂_j A_j`. -/
def tensorMatrixOfFamily (A : ∀ j, Matrix (τ j) (σ j) R) : Matrix (∀ j, τ j) (∀ j, σ j) R :=
  of fun a b => ∏ j, A j (a j) (b j)

end QL

/-! # Exterior products and tensor products, beyond `PaperDetails.Common.Exterior` (paper 1) -/


namespace QL

section

open Set.powersetCard

variable {δ c : ℕ}

/-- `ε_S`, the sum of the unit vectors at the members of `S`. -/
def indicatorVector (S : Finset (Fin δ)) : Fin δ → ℕ := fun a => if a ∈ S then 1 else 0

/-- The initial segment `{0, …, c - 1}`. -/
def head (h : c ≤ δ) : IndexSubset δ c := ofFinEmbEquiv (Fin.castLEOrderEmb h)

/-- The coefficient of `e_W` in `e_S ∧ e_T`: `±1` if `W` is the disjoint union of `S` and `T`, else 0. -/
def shuffle (S T W : Finset (Fin δ)) : ℤ :=
  if Disjoint S T ∧ S ∪ T = W then ∏ s ∈ S, ∏ t ∈ T, if s < t then 1 else -1 else 0

/-- The coefficient of `e_W` in the exterior product of the `e_S` over a list of sets `S`. -/
def shuffleList : List (Finset (Fin δ)) → Finset (Fin δ) → ℤ
  | [], W => if W = ∅ then 1 else 0
  | S :: L, W => shuffle S (W \ S) W * shuffleList L (W \ S)

end

variable {R : Type*} [CommRing R]

/-- The module `X ⊗ Y` that the products `t x y` generate. -/
def tensorBy {S F G H : Type*} [Semiring S] [AddCommMonoid F] [AddCommMonoid G] [AddCommMonoid H] [Module R F]
    [Module R G] [Module R H] [Module S F] [Module S G] [Module S H] (t : F →ₗ[R] G →ₗ[R] H) (X : Submodule S F)
    (Y : Submodule S G) : Submodule S H := .span S {z | ∃ x ∈ X, ∃ y ∈ Y, z = t x y}

/-- The tensor `x ⊗ y` in coordinates. -/
def tensorOfTwo {ι κ : Type*} : (ι → R) →ₗ[R] (κ → R) →ₗ[R] ι × κ → R :=
  .mk₂ R (fun x y p => x p.1 * y p.2) (fun _ _ _ => funext fun _ => add_mul ..)
    (fun _ _ _ => funext fun _ => mul_assoc ..) (fun _ _ _ => funext fun _ => mul_add ..)
    fun _ _ _ => funext fun _ => mul_left_comm ..

/-- The module `X ⊗ Y`, spanned by the `x ⊗ y`. -/
abbrev tensorSpan {S : Type*} [CommRing S] [Algebra S R] {ι κ : Type*} (X : Submodule S (ι → R))
    (Y : Submodule S (κ → R)) : Submodule S (ι × κ → R) := tensorBy (R := R) tensorOfTwo X Y

/-- The tensor power `y^(⊗ j)` of a vector. -/
abbrev tensorPowerVector {ι : Type*} (y : ι → R) (j : ℕ) : (Fin j → ι) → R := tensorOfFamily fun _ => y

/-- The tensor power `X^(⊗ j)` of a module. -/
abbrev tensorPowerSpan {S : Type*} [CommRing S] [Algebra S R] {ι : Type*} (X : Submodule S (ι → R)) (j : ℕ) :
    Submodule S ((Fin j → ι) → R) := tensorSpanOfFamily fun _ => X

end QL

/-! TRUSTED. The lemmas on exterior powers and tensor products (`Common/Exterior`, `Common/Tensors`)
that definitions need, here, in `Base/Number/Products`, `P01/Three` and `P01/Lemmas/Three`. -/


namespace QL

/-! ## Exterior powers -/

section

open Matrix Set.powersetCard

variable {R R' : Type*} [CommRing R] [CommRing R'] {l m n δ c : ℕ}

theorem compound_apply (g : Matrix (Fin m) (Fin n) R) (S : IndexSubset m c) (T : IndexSubset n c) :
    compound c g S T = (g.submatrix S.increasingList T.increasingList).det := rfl

/-- `compound c g` is the matrix of Mathlib's `exteriorPower.map`. -/
theorem toMatrix_exteriorPower_map (g : Matrix (Fin m) (Fin n) R) :
    LinearMap.toMatrix ((Pi.basisFun R (Fin n)).exteriorPower c) ((Pi.basisFun R (Fin m)).exteriorPower c)
      (exteriorPower.map c (toLin' g)) = compound c g := by
  ext S T
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.basis_repr_apply, exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti,
    compound_apply, ← det_transpose]
  congr 1
  ext i j
  simp [toLin'_apply]

/-- The Cauchy-Binet formula. -/
theorem compound_mul (g : Matrix (Fin l) (Fin m) R) (h : Matrix (Fin m) (Fin n) R) :
    compound c (g * h) = compound c g * compound c h := by
  rw [← toMatrix_exteriorPower_map, ← toMatrix_exteriorPower_map, ← toMatrix_exteriorPower_map,
    ← LinearMap.toMatrix_comp, ← exteriorPower.map_comp, toLin'_mul]

theorem compound_transpose (g : Matrix (Fin m) (Fin n) R) : compound c gᵀ = (compound c g)ᵀ := by
  ext S T
  rw [transpose_apply, compound_apply, compound_apply, ← det_transpose, transpose_submatrix, transpose_transpose]

theorem compound_map (f : R →+* R') (g : Matrix (Fin m) (Fin n) R) :
    compound c (g.map f) = (compound c g).map f := by
  ext S T
  rw [map_apply, compound_apply, compound_apply, f.map_det]
  rfl

/-- A diagonal matrix `t` acts on `e_S` by the product of the `t i` with `i ∈ S`. -/
theorem compound_diagonal (t : Fin δ → R) :
    compound c (diagonal t) = diagonal fun S : IndexSubset δ c => ∏ i ∈ S.1, t i := by
  ext S T
  rw [compound_apply, diagonal_apply]
  split_ifs with h
  · subst h
    rw [show (diagonal t).submatrix S.increasingList S.increasingList = diagonal (t ∘ S.increasingList) from
      submatrix_diagonal_embedding t S.increasingList.toEmbedding, det_diagonal, ← Finset.prod_coe_sort S.1 t]
    exact Fintype.prod_equiv (orderIsoOfFin S).toEquiv _ _ fun i => rfl
  · obtain ⟨i, hiS, hiT⟩ := (exists_mem_notMem_iff_ne S T).1 h
    obtain ⟨a, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem S i).2 hiS
    refine det_eq_zero_of_row_eq_zero a fun b => ?_
    rw [submatrix_apply, diagonal_apply_ne]
    rintro e
    exact hiT (e ▸ (mem_range_ofFinEmbEquiv_symm_iff_mem T _).1 ⟨b, rfl⟩)

theorem increasingList_head (h : c ≤ δ) : (head h).increasingList = Fin.castLEOrderEmb h :=
  ofFinEmbEquiv.symm_apply_apply _

/-- The same set of indices, with its cardinality written as `c'`. -/
def IndexSubset.cast {c' : ℕ} (h : c = c') (S : IndexSubset δ c) : IndexSubset δ c' := ⟨S.1, h ▸ S.2⟩

theorem IndexSubset.increasingList_mem (S : IndexSubset δ c) (r : Fin c) : S.increasingList r ∈ S.1 :=
  (mem_range_ofFinEmbEquiv_symm_iff_mem S _).1 ⟨r, rfl⟩

end

/-! ## Tensor products of a family of factors -/

open Matrix

variable {R : Type*} [CommRing R] {J : Type*} [Fintype J] {σ τ υ : J → Type*}

theorem tensorOfFamily_apply (x : ∀ j, σ j → R) (a) : tensorOfFamily x a = ∏ j, x j (a j) := rfl

theorem tensorMatrixOfFamily_map {R' : Type*} [CommRing R'] (f : R →+* R') (A : ∀ j, Matrix (τ j) (σ j) R) :
    (tensorMatrixOfFamily A).map f = tensorMatrixOfFamily fun j => (A j).map f :=
  Matrix.ext fun _ _ => map_prod f ..

theorem tensorMatrixOfFamily_transpose (A : ∀ j, Matrix (τ j) (σ j) R) :
    (tensorMatrixOfFamily A)ᵀ = tensorMatrixOfFamily fun j => (A j)ᵀ := rfl

theorem tensorMatrixOfFamily_diagonal [∀ j, DecidableEq (σ j)] (z : ∀ j, σ j → R) :
    (tensorMatrixOfFamily fun j => diagonal (z j)) = diagonal (tensorOfFamily z) := by
  ext a b
  simp [tensorMatrixOfFamily, tensorOfFamily_apply, diagonal_apply, Finset.prod_ite_zero, funext_iff]

variable [DecidableEq J] [∀ j, Fintype (σ j)]

theorem tensorOfFamily_dotProduct (x y : ∀ j, σ j → R) : tensorOfFamily x ⬝ᵥ tensorOfFamily y = ∏ j, x j ⬝ᵥ y j := by
  simp only [tensorOfFamily_apply, dotProduct, ← Finset.prod_mul_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem tensorMatrixOfFamily_mul (A : ∀ j, Matrix (τ j) (σ j) R) (B : ∀ j, Matrix (σ j) (υ j) R) :
    tensorMatrixOfFamily A * tensorMatrixOfFamily B = tensorMatrixOfFamily fun j => A j * B j :=
  Matrix.ext fun a b => tensorOfFamily_dotProduct (fun j => A j (a j)) fun j => (B j).col (b j)

end QL

example : QL.indicatorVector ({(0 : Fin 2)} : Finset (Fin 2)) 0 = 1 := by decide
