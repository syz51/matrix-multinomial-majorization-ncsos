/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`lattices/proof/QL/LinAlg/Field/Rank.lean`).
Local modifications: relocated under `MatrixInequalities.FormalMath`; converted Lean `v4.34.1` `module`/`public`/`meta` syntax to non-module Lean `v4.36.0`; added concrete non-vacuity `example` witness.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import MatrixInequalities.FormalMath.LinAlg.Span.Rows
import Mathlib.FieldTheory.Finiteness
import MatrixInequalities.FormalMath.LinAlg.Field.Perp
import MatrixInequalities.FormalMath.LinAlg.Matrix.Inverse

/-! # Matrices over a field: rank, one-sided inverses, numbers of solutions -/


namespace Matrix

open Submodule Function Module

variable {K ι κ : Type*} [Field K] {A : Matrix ι κ K}

theorem rank_eq_card_iff_row [Fintype ι] [Fintype κ] : A.rank = Fintype.card ι ↔ LinearIndependent K A.row := by
  rw [rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span, eq_comm, Set.finrank]

theorem rank_eq_card_iff_col [Fintype κ] : A.rank = Fintype.card κ ↔ LinearIndependent K A.col := by
  rw [rank_eq_finrank_span_cols, linearIndependent_iff_card_eq_finrank_span, eq_comm, Set.finrank]

theorem rank_eq_height_iff {m : ℕ} [Fintype κ] {A : Matrix (Fin m) κ K} : A.rank = m ↔ LinearIndependent K A.row := by
  simpa using A.rank_eq_card_iff_row

theorem finrank_ker_add_rank [Fintype κ] (A : Matrix ι κ K) :
    finrank K (LinearMap.ker A.mulVecLin) + A.rank = Fintype.card κ := by
  simpa [add_comm, rank] using A.mulVecLin.finrank_range_add_finrank_ker

theorem rank_add_le [Fintype κ] (A B : Matrix ι κ K) : (A + B).rank ≤ A.rank + B.rank := by
  have h := LinearMap.rank_add_le A.mulVecLin B.mulVecLin
  rw [← mulVecLin_add] at h
  simp only [LinearMap.rank, ← finrank_eq_rank] at h
  exact_mod_cast h

theorem span_row_eq_top_iff [Fintype κ] : span K (Set.range A.row) = ⊤ ↔ LinearIndependent K A.col := by
  rw [← perp_eq_bot_iff, perp_span_row, LinearMap.ker_eq_bot, coe_mulVecLin, mulVec_injective_iff]

theorem vecMul_surjective_iff [Fintype ι] [Fintype κ] : Surjective A.vecMul ↔ LinearIndependent K A.col := by
  rw [← span_row_eq_top_iff, ← range_vecMulLinear, LinearMap.range_eq_top]
  rfl

theorem mulVec_surjective_iff [Fintype ι] [Fintype κ] : Surjective A.mulVec ↔ LinearIndependent K A.row :=
  funext (vecMul_transpose A) ▸ vecMul_surjective_iff (A := Aᵀ)

theorem exists_mul_eq_one_of_col [Fintype ι] [Fintype κ] [DecidableEq κ] (h : LinearIndependent K A.col) :
    ∃ L : Matrix κ ι K, L * A = 1 :=
  vecMul_surjective_iff_exists_left_inverse.1 (vecMul_surjective_iff.2 h)

theorem exists_mul_eq_one_of_row [Fintype ι] [Fintype κ] [DecidableEq ι] (h : LinearIndependent K A.row) :
    ∃ R : Matrix κ ι K, A * R = 1 :=
  mulVec_surjective_iff_exists_right_inverse.1 (mulVec_surjective_iff.2 h)

theorem mulVec_injective_iff_exists_left_inverse [Fintype ι] [Fintype κ] [DecidableEq κ] :
    Injective A.mulVec ↔ ∃ L : Matrix κ ι K, L * A = 1 :=
  ⟨fun h => exists_mul_eq_one_of_col (mulVec_injective_iff.1 h), fun ⟨_, h⟩ => mulVec_injective_of_mul_eq_one h⟩

/-- The number of solutions of a solvable linear system. -/
theorem natCard_solutions [Fintype κ] {b : ι → K} (h : ∃ x, A *ᵥ x = b) :
    Nat.card {x // A *ᵥ x = b} = Nat.card K ^ (Fintype.card κ - A.rank) := by
  obtain ⟨x, rfl⟩ := h
  rw [← Nat.card_congr (α := LinearMap.ker A.mulVecLin) ((Equiv.addLeft x).subtypeEquiv fun z => by simp [mulVec_add]),
    natCard_eq_pow_finrank (K := K), Nat.sub_eq_of_eq_add A.finrank_ker_add_rank.symm]

end Matrix

example : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 0).rank ≤ (1 : Matrix (Fin 1) (Fin 1) ℝ).rank + (0 : Matrix (Fin 1) (Fin 1) ℝ).rank :=
  Matrix.rank_add_le (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
