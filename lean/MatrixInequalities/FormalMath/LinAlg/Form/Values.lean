/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`lattices/proof/QL/LinAlg/Form/Values.lean`).
Local modifications: relocated under `MatrixInequalities.FormalMath`; converted Lean `v4.34.1` `module`/`public`/`meta` syntax to non-module Lean `v4.36.0`; added concrete non-vacuity `example` witness.
-/
import Mathlib.LinearAlgebra.BilinearForm.Basic
import MatrixInequalities.FormalMath.Tactic.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The values `B x x` of a bilinear form at sums and multiples -/


namespace LinearMap.BilinForm

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (B : LinearMap.BilinForm R V) (x y : V)

theorem self_smul (c : R) : B (c • x) (c • x) = c ^ 2 * B x x := by simp [sq, mul_assoc]

theorem self_neg : B (-x) (-x) = B x x := by simp

/-- The parallelogram law. -/
theorem self_add_add_self_sub : B (x + y) (x + y) + B (x - y) (x - y) = 2 * B x x + 2 * B y y := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

variable {B x y}

theorem self_add (symm : B y x = B x y) : B (x + y) (x + y) = B x x + 2 * B x y + B y y := by
  simp only [map_add, LinearMap.add_apply, symm]
  ring

theorem self_sub (symm : B y x = B x y) : B (x - y) (x - y) = B x x - 2 * B x y + B y y := by
  simp only [map_sub, LinearMap.sub_apply, symm]
  ring

theorem self_add_le [LinearOrder R] [IsStrictOrderedRing R] (nonneg : 0 ≤ B (x - y) (x - y)) :
    B (x + y) (x + y) ≤ 2 * B x x + 2 * B y y := by
  linarith [B.self_add_add_self_sub x y]

end LinearMap.BilinForm

example : (LinearMap.mul ℤ ℤ) (-(1 : ℤ)) (-(1 : ℤ)) = (LinearMap.mul ℤ ℤ) 1 1 :=
  LinearMap.BilinForm.self_neg (LinearMap.mul ℤ ℤ) (1 : ℤ)
