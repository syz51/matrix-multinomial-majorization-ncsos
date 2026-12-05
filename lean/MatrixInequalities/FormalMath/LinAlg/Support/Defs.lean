/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`lattices/PaperDetails/Common/{Vectors,Blocks,Forms,Gram,Hermitian,RealMatrix}.lean`, `lattices/proof/QLStatement/Base/Math/{Blocks,Perp,Positive,RealMatrix}.lean`, `lattices/proof/QLStatement/Base/Tasks/Gram.lean`, `lattices/proof/QLStatement/Base/Number/Forms.lean`, and `castPoint`/`toSpace`/`integerPoint`/`gaussianWeight` from `lattices/PaperDefs/Common/Lattices.lean`).
Local modifications: distilled pure-mathematics linear-algebra, quadratic-form, Schur-complement, and Euclidean definitions without cryptographic machine codecs; converted to non-module Lean `v4.36.0`; added concrete non-vacuity `example` witness.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Pure-Mathematics Support Definitions for `QL` Linear Algebra, Matrix Analysis & Gaussians -/

open Real

/-- The matrix with the given vector of entries. -/
def Matrix.ofPairs {ι κ R : Type*} [Semiring R] : (ι × κ → R) ≃ₗ[R] Matrix ι κ R :=
  .curry R R ι κ ≪≫ₗ Matrix.ofLinearEquiv R

/-- The symmetric matrix of the form `F̂((x, y), (x', y')) = F(x, y') + F(x', y)`. -/
def Matrix.dilation {ι κ R : Type*} [Zero R] (F : Matrix ι κ R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  Matrix.fromBlocks 0 F F.transpose 0

/-- `S^⊥` for the standard dot product. -/
def Submodule.perp {R ι : Type*} [CommRing R] [Fintype ι] (S : Submodule R (ι → R)) : Submodule R (ι → R) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin R R) S

/-- `B` is an inner product: symmetric and positive definite. -/
structure QL.IsInner {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (B : LinearMap.BilinForm R V) [LT R] :
    Prop where
  symm : ∀ x y, B x y = B y x
  pos : ∀ x, x ≠ 0 → 0 < B x x

namespace QL

open Matrix

/-- A ring homomorphism, applied to each coordinate. -/
def castVec {ι A B : Type*} [Ring A] [Ring B] (f : A →+* B) : (ι → A) →ₗ[ℤ] ι → B :=
  f.toAddMonoidHom.toIntLinearMap.compLeft ι

/-- The Euclidean norm of a vector. -/
noncomputable abbrev norm₂ {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

/-- A vector over `A` as a point of `ℝ^ι` with the `ℓ_p` norm, along `f : A → ℝ`. -/
def castPoint {ι : Type*} (p : ENNReal) {A : Type*} [Ring A] (f : A →+* ℝ) :
    (ι → A) →ₗ[ℤ] PiLp p fun _ : ι => ℝ :=
  (WithLp.linearEquiv p ℤ _).symm.toLinearMap ∘ₗ f.toAddMonoidHom.toIntLinearMap.compLeft ι

/-- A rational vector as a point of `ℝ^ι`. -/
noncomputable abbrev toSpace {ι : Type*} : (ι → ℚ) →ₗ[ℤ] EuclideanSpace ℝ ι := castPoint 2 (Rat.castHom ℝ)

/-- An integer vector as a point of `ℝ^ι`. -/
abbrev Euclid.integerPoint {ι : Type*} : (ι → ℤ) →ₗ[ℤ] EuclideanSpace ℝ ι := castPoint 2 (Int.castRingHom ℝ)

/-- The Gaussian function `ρ_s(y) = exp(-π ‖y‖²/s²)` of width `s > 0`. -/
noncomputable def gaussianWeight {F : Type*} [NormedAddCommGroup F] (s : ℝ) (y : F) : ℝ :=
  Real.exp (-π * (‖y‖ ^ 2 / s ^ 2))

/-- The first `a` and the last `m` indices. -/
def finSplit (a m : ℕ) : Fin a ⊕ Fin m ≃ Fin (m + a) := finSumFinEquiv.trans (finCongr (add_comm a m))

/-- A matrix from its corner, its first column and the rest; the first row is zero otherwise. -/
def lowerCons {n : ℕ} {R : Type*} [CommRing R] (h : R) (c : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  reindex (finSplit 1 n) (finSplit 1 n) (fromBlocks (diagonal fun _ => h) 0 (replicateCol _ c) M)

section Blocks
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The shear `S_X : (y₁, y₂) ↦ (y₁, y₂ + Xᵀ y₁)`. -/
def shear {R : Type*} [CommRing R] (X : Matrix ι κ R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R := fromBlocks 1 0 Xᵀ 1

/-- The Schur complement at the block of the coordinates `e j`: `((Ω⁻¹)_ii)⁻¹`. -/
noncomputable def sch [Fintype ι] [Fintype κ] {R : Type*} [Field R] (e : κ → ι) (Ω : Matrix ι ι R) : Matrix κ κ R :=
  (Ω⁻¹.submatrix e e)⁻¹

end Blocks

section BlockSchur
variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The matrix `X = Ω₁₁⁻¹ Ω₁₂` of regression coefficients. -/
noncomputable def regr (Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) K) : Matrix ι κ K := Ω.toBlocks₁₁⁻¹ * Ω.toBlocks₁₂

/-- The Schur complement `Ω♭ = Ω₂₂ - Ω₂₁ Ω₁₁⁻¹ Ω₁₂` of the first block. -/
noncomputable def schurComplement (Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) K) : Matrix κ κ K :=
  Ω.toBlocks₂₂ - Ω.toBlocks₂₁ * Ω.toBlocks₁₁⁻¹ * Ω.toBlocks₁₂

end BlockSchur

/-- The Gram matrix of a family, for a bilinear or sesquilinear form. -/
def gramOn {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] {σ : R →+* R}
    (B : V →ₛₗ[σ] V →ₗ[R] R) (e : ι → V) : Matrix ι ι R := .of fun i j => B (e i) (e j)

/-- The numbers `B(e_i, x)`; for a basis `e`, the coordinates of `x` in the dual basis. -/
def dualCoords {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] {σ : R →+* R}
    (B : V →ₛₗ[σ] V →ₗ[R] R) (e : ι → V) : V →ₗ[R] ι → R := .pi fun i => B (e i)

/-- `P` is the orthogonal projector onto `W`. -/
structure IsProj {R ι : Type*} [CommRing R] [Fintype ι] (W : Submodule R (ι → R)) (P : Matrix ι ι R) : Prop
    extends LinearMap.IsProj W P.mulVecLin where
  symm : P.IsSymm

/-- The leading `k × k` block. -/
def lead {n : ℕ} {R : Type*} (Γ : Matrix (Fin n) (Fin n) R) {k : ℕ} (h : k ≤ n) : Matrix (Fin k) (Fin k) R :=
  Γ.submatrix (Fin.castLE h) (Fin.castLE h)

end QL

namespace Matrix

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The form `σ(x)ᵀ G y` of the matrix `G`; for the complex conjugation it is `xᴴ G y`. -/
def sesq (σ : R →+* R) : Matrix ι ι R →ₗ[R] (ι → R) →ₛₗ[σ] (ι → R) →ₗ[R] R where
  toFun G := .mk₂'ₛₗ σ (.id R) (fun x y => QL.castVec σ x ⬝ᵥ G *ᵥ y) (by simp)
    (fun c x y => by simp [QL.castVec, dotProduct, Finset.mul_sum, mul_assoc]) (by simp [mulVec_add])
    (by simp [mulVec_smul])
  map_add' _ _ := LinearMap.ext₂ (by simp [add_mulVec])
  map_smul' _ _ := LinearMap.ext₂ (by simp [smul_mulVec])

/-- The form `xᵀ G y` of the matrix `G`. -/
abbrev bilin : Matrix ι ι R →ₗ[R] LinearMap.BilinForm R (ι → R) := sesq (.id R)

end Matrix

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V)

open Classical in
/-- `π_X`, the orthogonal projection onto `X`. -/
noncomputable def proj (X : Submodule K V) : V →ₗ[K] V :=
  if h : IsCompl X (B.orthogonal X) then X.projection _ h else 0

open Classical in
/-- The orthogonal projector onto `W`; `0` if there is none (`isProj_projOf`). -/
noncomputable def _root_.QL.projOf {K ι : Type} [Field K] [Fintype ι] (W : Submodule K (ι → K)) :
    Matrix ι ι K :=
  LinearMap.toMatrix' (proj (dotProductBilin K K) W)

/-- The family in the span of `e` that is dual to `e`. -/
noncomputable def dualFamily {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → V) (l : ι) : V :=
  ∑ k, (QL.gramOn B e)⁻¹ l k • e k

/-- The coordinates in `e` of the projection of `x` onto the span of `e`. -/
noncomputable def coords {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → V) (x : V) : ι → K :=
  (QL.gramOn B e)⁻¹.mulVec (QL.dualCoords B e x)

end LinearMap.BilinForm

namespace QL

open Matrix

section GramDefs
variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] {n : ℕ} {K : Type*} [Field K]

/-- The value `vᵀ M v` of the form `M`. -/
def quad : Matrix ι ι R →ₗ[R] (ι → R) → R where
  toFun M v := M.bilin v v
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The Gram matrix of the form `G` at the rows of `V`; it is `V G Vᵀ`. -/
def gramQ {κ : Type*} (G : Matrix ι ι R) (V : Matrix κ ι R) : Matrix κ κ R := gramOn G.bilin V.row

/-- The Gram matrix of vectors with integer coordinates, the rows of `B`. -/
def rowsGram {κ : Type*} (G : Matrix ι ι K) (B : Matrix κ ι ℤ) : Matrix κ κ K := gramQ G (B.map (Int.castRingHom K))

/-- The Gram matrix of the lattice projected orthogonally to the first basis vector. -/
def schur (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  .of fun i j => G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0

/-- `‖β̃ᵢ‖²`, the squared norms of the Gram-Schmidt vectors. -/
def gsSq : {n : ℕ} → Matrix (Fin n) (Fin n) K → Fin n → K
  | 0, _, i => i.elim0
  | _ + 1, G, i => Fin.cases (G 0 0) (gsSq (schur G)) i

/-- `μⱼᵢ = ⟨βⱼ, β̃ᵢ⟩ / ‖β̃ᵢ‖²` for `i < j`, and 0 otherwise. -/
def gsMu : {n : ℕ} → Matrix (Fin n) (Fin n) K → Fin n → Fin n → K
  | 0, _, j, _ => j.elim0
  | _ + 1, G, j, i =>
    Fin.cases (Fin.cases 0 (fun j' => G j'.succ 0 / G 0 0) j)
      (fun i' => Fin.cases 0 (fun j' => gsMu (schur G) j' i') j) i

/-- The upper unitriangular matrix `U` of the Gram-Schmidt coefficients. -/
def ldlU (G : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  of fun i j => if i = j then 1 else gsMu G j i

/-- The center `cᵢ(x) = -∑_{j>i} μⱼᵢ xⱼ`. -/
def gsCenter (G : Matrix (Fin n) (Fin n) K) (x : Fin n → K) (i : Fin n) : K := -∑ j, gsMu G j i * x j

/-- `⟨y, β̃ᵢ⟩` from the coordinates `yᵢ = ⟨y, βᵢ⟩` of a dual vector. -/
noncomputable def gsDual (G : Matrix (Fin n) (Fin n) K) (y : Fin n → K) : Fin n → K := (ldlU G)ᵀ⁻¹ *ᵥ y

/-- The coefficients of the `i`-th Gram-Schmidt vector in the basis with the Gram matrix `G`. -/
noncomputable def gsCoef (G : Matrix (Fin n) (Fin n) K) (i : Fin n) : Fin n → K := (ldlU G)⁻¹.col i

end GramDefs

/-- `G(p, p̄)` for the `ℂ`-bilinear extension of a real form `G`; for a complex matrix `G`, the Hermitian form. -/
def hermitianProduct {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ] :
    Matrix ι ι 𝕜 →+ (ι → ℂ) → ℝ where
  toFun G p := ((G.map (algebraMap 𝕜 ℂ)).sesq (starRingEnd ℂ) p p).re
  map_zero' := by ext; simp
  map_add' F G := by ext; simp [Matrix.map_add]

section NumberForms
variable {ι : Type*} [Fintype ι]

/-- `u(p)`: the `ℂ`-linear extension of the functional `u` at `p`. -/
noncomputable def complexValue : (ι → ℝ) →ₗ[ℝ] (ι → ℂ) → ℂ where
  toFun u p := castVec (algebraMap ℝ ℂ) u ⬝ᵥ p
  map_add' u w := by ext; simp
  map_smul' c u := by ext; simp [castVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- `‖u‖_Z`, the supremum of `|u(p)|` over `Z`. -/
noncomputable def supFun (Z : Set (ι → ℂ)) (u : ι → ℝ) : ℝ := ⨆ p : Z, ‖complexValue u p‖

/-- `F(p, p')` for the `ℂ`-bilinear extension of the real form `F`. -/
noncomputable def complexBilin : Matrix ι ι ℝ →ₗ[ℝ] (ι → ℂ) → (ι → ℂ) → ℂ where
  toFun F p p' := (F.map (algebraMap ℝ ℂ)).bilin p p'
  map_add' F G := by ext; simp [Matrix.map_add]
  map_smul' c F := by ext; simp [sesq, castVec, dotProduct, mulVec, Finset.mul_sum, mul_assoc, mul_left_comm]

/-- `‖G‖_Z`, the supremum of `G(p, p̄)` over `Z`. -/
noncomputable def supForm (Z : Set (ι → ℂ)) (G : Matrix ι ι ℝ) : ℝ := ⨆ p : Z, hermitianProduct G p

/-- `‖F‖ ≤ ρ` for the operator norm of the bilinear form `F` on the space with the metric `T`. -/
def NormLe (T F : Matrix ι ι ℝ) (ρ : ℝ) : Prop :=
  ∀ x y, |F.bilin x y| ≤ ρ * √(quad T x) * √(quad T y)

end NumberForms

end QL

namespace Matrix

variable {ι κ : Type*}

/-- A matrix as a linear map of Euclidean spaces. -/
noncomputable abbrev lin [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι :=
  toEuclideanLin A

/-- A matrix as an operator between Euclidean spaces; `‖op A‖` is the operator norm. -/
noncomputable def op {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] :
    Matrix ι κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  toEuclideanLin.trans LinearMap.toContinuousLinearMap

/-- A matrix as a vector, with the Frobenius norm. -/
def _root_.QL.matVec : Matrix ι κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (ι × κ) :=
  ofPairs.symm ≪≫ₗ (WithLp.linearEquiv 2 ℝ _).symm

variable [Fintype ι] [Fintype κ]

/-- The Frobenius norm. -/
noncomputable abbrev frob (A : Matrix ι κ ℝ) : ℝ := ‖QL.matVec A‖

/-- The orthogonal projector onto a subspace. -/
noncomputable abbrev projOn {ι : Type} [Fintype ι] (U : Submodule ℝ (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  QL.projOf (U.comap (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap)

end Matrix

example : QL.quad (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 2) = 4 := by
  simp [QL.quad, Matrix.bilin, Matrix.sesq, QL.castVec, dotProduct]
  norm_num
