/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`lattices/proof/QL/LinAlg/Matrix/Select.lean`).
Local modifications: relocated under `MatrixInequalities.FormalMath`; converted Lean `v4.34.1` `module`/`public`/`meta` syntax to non-module Lean `v4.36.0`; added concrete non-vacuity `example` witness.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import MatrixInequalities.FormalMath.Tactic.Small

/-! # Selection of coordinates: the matrices `1.submatrix e id`; vectors that vanish outside the selected coordinates -/


namespace Matrix

variable {R ι κ : Type*} [CommSemiring R] [Fintype ι]

section
variable [DecidableEq ι]

theorem submatrix_one_mul_mul {ι' κ' : Type*} [Fintype κ] [DecidableEq κ] (f : ι' → ι) (g : κ' → κ) (A : Matrix ι κ R) :
    (1 : Matrix ι ι R).submatrix f id * A * ((1 : Matrix κ κ R).submatrix g id)ᵀ = A.submatrix f g := by
  ext i j
  rw [Matrix.mul_apply]
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem submatrix_one_conj (e : κ → ι) (S : Matrix ι ι R) :
    (1 : Matrix ι ι R).submatrix e id * S * ((1 : Matrix ι ι R).submatrix e id)ᵀ = S.submatrix e e :=
  submatrix_one_mul_mul e e S

theorem submatrix_one_mulVec (e : κ → ι) (x : ι → R) : (1 : Matrix ι ι R).submatrix e id *ᵥ x = x ∘ e := by
  ext i
  simp [mulVec, dotProduct, Matrix.one_apply]

theorem range_submatrix_one (e : κ ≃ ι) : LinearMap.range ((1 : Matrix ι ι R).submatrix e id).mulVecLin = ⊤ :=
  top_unique fun x _ => ⟨x ∘ e.symm, (submatrix_one_mulVec ..).trans (by ext; simp)⟩

end

variable [Fintype κ] {e : κ → ι} (he : e.Injective) {y : ι → R}
include he

theorem dotProduct_comp (x : ι → R) (hy : ∀ i ∉ Set.range e, y i = 0) : (x ∘ e) ⬝ᵥ (y ∘ e) = x ⬝ᵥ y :=
  Fintype.sum_of_injective e he _ _ (fun i hi => by rw [hy i hi, mul_zero]) fun _ => rfl

theorem submatrix_mulVec_comp (G : Matrix ι ι R) (hy : ∀ i ∉ Set.range e, y i = 0) :
    G.submatrix e e *ᵥ (y ∘ e) = (G *ᵥ y) ∘ e := funext fun j => dotProduct_comp he (G (e j)) hy

end Matrix

example : Matrix.mulVec ((1 : Matrix (Fin 1) (Fin 1) ℤ).submatrix (id : Fin 1 → Fin 1) id) (fun _ : Fin 1 => (1 : ℤ)) =
    (fun _ : Fin 1 => (1 : ℤ)) ∘ id :=
  Matrix.submatrix_one_mulVec (R := ℤ) (id : Fin 1 → Fin 1) (fun _ => 1)
