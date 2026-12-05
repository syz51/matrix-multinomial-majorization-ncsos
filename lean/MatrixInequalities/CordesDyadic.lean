import MatrixInequalities.MatrixMultinomial
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Trace

/-!
# Cordes/ALT Dyadic Sandwich & Compound-Matrix Continuity

Supporting submodule for `ExpMajorizationChainClosure`: proves the elementary dyadic
Cordes/Araki–Lieb–Thirring operator-norm sandwich lemma `‖U V U‖^{2^r} ≤ ‖U^{2^r} V^{2^r} U^{2^r}‖`
and compound-matrix operator-norm continuity.
-/

set_option autoImplicit false

open ContinuousLinearMap InnerProductSpace Matrix Filter Topology
open MatrixInequalities.LibF MatrixInequalities.LibOp
open scoped Matrix BigOperators ComplexOrder

universe u

namespace MatrixInequalities

/-! ## Part 1: Elementary Dyadic Sandwich Lemma (`‖U V U‖_op^{2^r} ≤ ‖U^{2^r} V^{2^r} U^{2^r}‖_op`) -/

section DyadicSandwich

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma opNorm_psd_eq_zero_or_exists_eigenpair {X : Matrix m m ℂ} (hX : X.PosSemidef) :
    ‖matToCLM X‖ = 0 ∨
      ∃ v : EuclideanSpace ℂ m, v ≠ 0 ∧ X *ᵥ v.ofLp = (‖matToCLM X‖ : ℂ) • v.ofLp := by
  by_cases h0 : ‖matToCLM X‖ = 0
  · exact Or.inl h0
  · right
    have hH : X.IsHermitian := hX.isHermitian
    have hnn : ∀ i : m, 0 ≤ hH.eigenvalues i := hH.posSemidef_iff_eigenvalues_nonneg.mp hX
    have hcard : 0 < Fintype.card m := by
      by_contra hc
      have hemp : IsEmpty m := Fintype.card_eq_zero_iff.mp (by omega)
      have hz : matToCLM X = 0 := by ext x i; exact hemp.elim i
      exact h0 (by simp [hz])
    have : Nonempty m := Fintype.card_pos_iff.mp hcard
    obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
    have hnorm_eq : ‖matToCLM X‖ = hH.eigenvalues i0 := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (hnn i0) fun x => ?_
        have hspec : X = (hH.eigenvectorUnitary : Matrix m m ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            ((star hH.eigenvectorUnitary : Matrix.unitaryGroup m ℂ) : Matrix m m ℂ) := by
          simpa [Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
        have hU : ‖matToCLM X‖ = ‖matToCLM (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues))‖ := by
          have hsv := matrixSingularValue_unitary_mul_unitary hH.eigenvectorUnitary
            (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) (star hH.eigenvectorUnitary) 0
          simp only [matrixSingularValue_zero_eq_opNorm] at hsv
          rw [← hspec] at hsv; exact hsv
        have hdiag_le : ‖matToCLM (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues))‖ ≤
            hH.eigenvalues i0 := by
          refine opNorm_matToCLM_diagonal_le _ (hnn i0) fun i => ?_
          simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real,
            Real.norm_of_nonneg (hnn i)]
          exact hi0_max i (Finset.mem_univ i)
        calc ‖matToCLM X x‖ ≤ ‖matToCLM X‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
          _ ≤ hH.eigenvalues i0 * ‖x‖ := mul_le_mul_of_nonneg_right (hU ▸ hdiag_le) (norm_nonneg x)
      · let v := hH.eigenvectorBasis i0
        have hv1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i0
        have heig : matToCLM X v = (hH.eigenvalues i0 : ℂ) • v := by
          ext j
          have h1 := congrFun (hH.mulVec_eigenvectorBasis i0) j
          simpa [matToCLM_apply, Complex.real_smul] using h1
        have hle := (matToCLM X).le_opNorm v
        rw [heig, norm_smul, hv1, mul_one, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hnn i0)] at hle
        exact hle
    refine ⟨hH.eigenvectorBasis i0, ?_, ?_⟩
    · intro hv0
      have hv1 : ‖hH.eigenvectorBasis i0‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i0
      rw [hv0, norm_zero] at hv1; norm_num at hv1
    · rw [hnorm_eq]
      have h1 := hH.mulVec_eigenvectorBasis i0
      ext j
      have hj := congrFun h1 j
      simpa [Complex.real_smul] using hj

/-- **One-Step Cordes / Araki–Lieb–Thirring Operator-Norm Inequality:**
For any Hermitian `U` and PSD `V` on `Matrix m m ℂ`,
`‖matToCLM (U * V * U)‖ ^ 2 ≤ ‖matToCLM ((U * U) * (V * V) * (U * U))‖`. -/
theorem opNorm_psd_sandwich_sq_le {U V : Matrix m m ℂ}
    (hU : U.IsHermitian) (hV : V.PosSemidef) :
    ‖matToCLM (U * V * U)‖ ^ 2 ≤ ‖matToCLM ((U * U) * (V * V) * (U * U))‖ := by
  have hUVU : (U * V * U).PosSemidef := by
    have : U * V * U = Uᴴ * V * U := by rw [hU.eq]
    rw [this]; exact hV.conjTranspose_mul_mul_same U
  rcases opNorm_psd_eq_zero_or_exists_eigenpair hUVU with h0 | ⟨v, hv_ne, heig⟩
  · rw [h0]; norm_num
  · set lam : ℝ := ‖matToCLM (U * V * U)‖
    let w : EuclideanSpace ℂ m := matToCLM U v
    by_cases hw0 : w = 0
    · have hUw : U *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp hw0
      have hmul0 : (U * V * U) *ᵥ v.ofLp = 0 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUw, Matrix.mulVec_zero, Matrix.mulVec_zero]
      rw [hmul0] at heig
      have hlam0 : (lam : ℂ) = 0 := (smul_eq_zero.mp heig.symm).resolve_right (fun h =>
        hv_ne (by ext i; exact congrFun h i))
      have hlam_r : lam = 0 := Complex.ofReal_eq_zero.mp hlam0
      rw [hlam_r]; norm_num
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hU2V_w : matToCLM (U * U * V) w = (lam : ℂ) • w := by
        ext i
        have h1 : (U * U * V) *ᵥ (U *ᵥ v.ofLp) = U *ᵥ ((U * V * U) *ᵥ v.ofLp) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        have h2 := congrFun h1 i
        rw [heig, Matrix.mulVec_smul] at h2
        change ((U * U * V) *ᵥ (U *ᵥ v.ofLp)) i = (lam : ℂ) * (U *ᵥ v.ofLp) i
        exact h2
      have hle_op : lam * ‖w‖ ≤ ‖matToCLM (U * U * V)‖ * ‖w‖ := by
        have h1 := (matToCLM (U * U * V)).le_opNorm w
        rw [hU2V_w, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1
      have hlam_le : lam ≤ ‖matToCLM (U * U * V)‖ :=
        le_of_mul_le_mul_right hle_op hw_pos
      have hsq : lam ^ 2 ≤ ‖matToCLM (U * U * V)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlam_le 2
      have hcstar : ‖matToCLM (U * U * V)‖ ^ 2 = ‖matToCLM ((U * U) * (V * V) * (U * U))‖ := by
        have hadj := LibOp.norm_adjoint_comp_self (matToCLM (U * U * V)).adjoint
        have hadj_norm : ‖(matToCLM (U * U * V)).adjoint‖ = ‖matToCLM (U * U * V)‖ :=
          ContinuousLinearMap.adjoint.norm_map _
        rw [hadj_norm, ContinuousLinearMap.adjoint_adjoint, ← matToCLM_conjTranspose,
          ← matToCLM_mul] at hadj
        have hprod : U * U * V * (U * U * V)ᴴ = (U * U) * (V * V) * (U * U) := by
          simp only [Matrix.conjTranspose_mul, hU.eq, hV.isHermitian.eq, Matrix.mul_assoc]
        rw [hprod] at hadj
        exact hadj.symm
      rw [← hcstar]
      exact hsq

/-- **Dyadic Cordes / Araki–Lieb–Thirring Operator-Norm Inequality (All `r : ℕ`):**
For any Hermitian `U` and PSD `V` on `Matrix m m ℂ`,
`‖matToCLM (U * V * U)‖ ^ (2 ^ r) ≤ ‖matToCLM (U ^ (2 ^ r) * V ^ (2 ^ r) * U ^ (2 ^ r))‖`. -/
theorem opNorm_psd_sandwich_pow_two_pow_le {m : Type u} [Fintype m] [DecidableEq m] (r : ℕ) :
    ∀ {U V : Matrix m m ℂ}, U.IsHermitian → V.PosSemidef →
      ‖matToCLM (U * V * U)‖ ^ (2 ^ r) ≤
        ‖matToCLM (U ^ (2 ^ r) * V ^ (2 ^ r) * U ^ (2 ^ r))‖ := by
  induction r with
  | zero => intro U V _ _; simp
  | succ r ih =>
    intro U V hU hV
    have hU2 : (U * U).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hU.eq]
    have hV2 : (V * V).PosSemidef := by
      have : V * V = Vᴴ * V := by rw [hV.isHermitian.eq]
      rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self V
    have hstep1 := opNorm_psd_sandwich_sq_le hU hV
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    have h1 : ‖matToCLM (U * V * U)‖ ^ (2 ^ (r + 1)) ≤
        ‖matToCLM ((U * U) * (V * V) * (U * U))‖ ^ (2 ^ r) := by
      rw [hpow, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hstep1 (2 ^ r)
    have h2 := ih hU2 hV2
    have hUp : (U * U) ^ (2 ^ r) = U ^ (2 ^ (r + 1)) := by rw [← pow_two, ← pow_mul, hpow]
    have hVp : (V * V) ^ (2 ^ r) = V ^ (2 ^ (r + 1)) := by rw [← pow_two, ← pow_mul, hpow]
    rw [hUp, hVp] at h2
    exact h1.trans h2

lemma opNorm_hermitian_pow {X : Matrix m m ℂ} (hX : X.IsHermitian) {k : ℕ} (hk : 1 ≤ k) :
    ‖matToCLM (X ^ k)‖ = ‖matToCLM X‖ ^ k := by
  set U := (hX.eigenvectorUnitary : Matrix m m ℂ)
  set Us := ((star hX.eigenvectorUnitary : Matrix.unitaryGroup m ℂ) : Matrix m m ℂ)
  have hspec : X = U * Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) * Us := by
    simpa [U, Us, Unitary.conjStarAlgAut_apply] using hX.spectral_theorem
  have hpow_spec : X ^ k = U * Matrix.diagonal (fun i => ((hX.eigenvalues i ^ k : ℝ) : ℂ)) * Us := by
    have hconj : ∀ (r : ℕ), X ^ r = U * (Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) ^ r) * Us := by
      intro r
      induction r with
      | zero => simp [U, Us, Unitary.mul_star_self_of_mem hX.eigenvectorUnitary.2]
      | succ r ihr =>
        rw [pow_succ, pow_succ, ihr]
        conv_lhs => rhs; rw [hspec]
        calc U * Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) ^ r * Us *
              (U * Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) * Us)
            = U * (Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) ^ r * (Us * U) *
                Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)) * Us := by
              simp only [Matrix.mul_assoc]
          _ = _ := by
              have hUsU : Us * U = 1 := Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.2
              rw [hUsU, Matrix.mul_one]
    rw [hconj k, Matrix.diagonal_pow]
    have hdiag : (RCLike.ofReal ∘ hX.eigenvalues) ^ k =
        (fun i => ((hX.eigenvalues i ^ k : ℝ) : ℂ)) := by
      funext i; simp [Complex.ofReal_pow]
    rw [hdiag]
  have hnorm_X : ‖matToCLM X‖ = ‖matToCLM (Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues))‖ := by
    have hsv := matrixSingularValue_unitary_mul_unitary hX.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)) (star hX.eigenvectorUnitary) 0
    simp only [matrixSingularValue_zero_eq_opNorm] at hsv
    rw [← hspec] at hsv; exact hsv
  have hnorm_Xk : ‖matToCLM (X ^ k)‖ =
      ‖matToCLM (Matrix.diagonal (fun i => ((hX.eigenvalues i ^ k : ℝ) : ℂ)))‖ := by
    have hsv := matrixSingularValue_unitary_mul_unitary hX.eigenvectorUnitary
      (Matrix.diagonal (fun i => ((hX.eigenvalues i ^ k : ℝ) : ℂ))) (star hX.eigenvectorUnitary) 0
    simp only [matrixSingularValue_zero_eq_opNorm] at hsv
    rw [← hpow_spec] at hsv; exact hsv
  rw [hnorm_X, hnorm_Xk]
  refine le_antisymm ?_ ?_
  · refine opNorm_matToCLM_diagonal_le _ (pow_nonneg (norm_nonneg _) k) fun i => ?_
    have hi := norm_entry_le_opNorm_matToCLM_diagonal (RCLike.ofReal ∘ hX.eigenvalues) i
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real] at hi
    rw [Complex.norm_real, Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hi) k
  · by_cases hemp : IsEmpty m
    · have hz : matToCLM (Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)) = 0 := by
        ext x i; exact hemp.elim i
      rw [hz, norm_zero, zero_pow (by omega)]; exact norm_nonneg _
    · have : Nonempty m := not_isEmpty_iff.mp hemp
      obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => |hX.eigenvalues i|)
        Finset.univ_nonempty
      have hle_i0 : ‖matToCLM (Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues))‖ ≤ |hX.eigenvalues i0| := by
        refine opNorm_matToCLM_diagonal_le _ (abs_nonneg _) fun i => ?_
        simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real,
          Real.norm_eq_abs]
        exact hi0 i (Finset.mem_univ i)
      have hge_i0 := norm_entry_le_opNorm_matToCLM_diagonal
        (fun i => ((hX.eigenvalues i ^ k : ℝ) : ℂ)) i0
      rw [Complex.norm_real, Real.norm_eq_abs, abs_pow] at hge_i0
      exact (pow_le_pow_left₀ (norm_nonneg _) hle_i0 k).trans hge_i0

end DyadicSandwich

/-! ## Part 2: Thompson All-`d` Log-Majorization & Weyl Weak Majorization -/

section ThompsonLogMajorization

lemma compound_posSemidef {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    (QL.compound k A).PosSemidef := by
  let R := psdSqrt hA
  have hfac : QL.compound k A = (QL.compound k R)ᴴ * QL.compound k R := by
    rw [← QL.compound_conjTranspose, ← QL.compound_mul, (psdSqrt_isHermitian hA).eq,
      psdSqrt_mul_self hA]
  rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _

lemma tendsto_sum_finset {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) (f : ι → ℕ → M) (a : ι → M)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun m => ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma tendsto_prod_finset {ι M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] (s : Finset ι) (f : ι → ℕ → M) (a : ι → M)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun m => ∏ i ∈ s, f i m) atTop (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert x s hx ih =>
    simp_rw [Finset.prod_insert hx]
    exact (hf x (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `A ↦ ‖matToCLM (QL.compound k A)‖` under operator-norm convergence of `matToCLM`. -/
lemma tendsto_opNorm_compound {d k : ℕ} {X : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {L : Matrix (Fin d) (Fin d) ℂ}
    (hX : Tendsto (fun m => matToCLM (X m)) atTop (𝓝 (matToCLM L))) :
    Tendsto (fun m => ‖matToCLM (QL.compound k (X m))‖) atTop
      (𝓝 ‖matToCLM (QL.compound k L)‖) := by
  have hentry : ∀ i j : Fin d, Tendsto (fun m => X m i j) atTop (𝓝 (L i j)) := by
    intro i j
    let φ : (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) →L[ℂ] ℂ :=
      (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℂ _ (EuclideanSpace.basisFun (Fin d) ℂ j))
    have hφ : ∀ M : Matrix (Fin d) (Fin d) ℂ, φ (matToCLM M) = M i j := fun M => by
      change ((matToCLM M (EuclideanSpace.basisFun (Fin d) ℂ j)).ofLp i) = M i j
      simp [matToCLM_apply, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
    have h1 := (φ.continuous.tendsto _).comp hX
    rw [hφ L] at h1
    exact h1.congr fun m => hφ (X m)
  have hcomp_entry : ∀ I J : QL.IndexSubset d k,
      Tendsto (fun m => QL.compound k (X m) I J) atTop (𝓝 (QL.compound k L I J)) := by
    intro I J
    have hdet : ∀ M : Matrix (Fin d) (Fin d) ℂ,
        QL.compound k M I J = (M.submatrix I.increasingList J.increasingList).det := fun _ => rfl
    simp_rw [hdet, Matrix.det_apply]
    refine tendsto_sum_finset Finset.univ _ _ fun σ _ => ?_
    refine Tendsto.const_smul ?_ _
    exact tendsto_prod_finset Finset.univ _ _ fun r _ =>
      hentry (I.increasingList (σ r)) (J.increasingList r)
  have hcomp_clm : Tendsto (fun m => matToCLM (QL.compound k (X m))) atTop
      (𝓝 (matToCLM (QL.compound k L))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ m, ‖matToCLM (QL.compound k (X m)) - matToCLM (QL.compound k L)‖ ≤
        ∑ I : QL.IndexSubset d k, ∑ J : QL.IndexSubset d k,
          ‖QL.compound k (X m) I J - QL.compound k L I J‖ := by
      intro m
      rw [← matToCLM_sub]
      refine ContinuousLinearMap.opNorm_le_bound _
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
      set D := QL.compound k (X m) - QL.compound k L
      have hcoord : ∀ I : QL.IndexSubset d k,
          ‖(matToCLM D x).ofLp I‖ ≤ (∑ J, ‖D I J‖) * ‖x‖ := by
        intro I
        rw [matToCLM_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x J) (norm_nonneg _)
      have hsq : ‖matToCLM D x‖ ≤ ∑ I, ‖(matToCLM D x).ofLp I‖ := by
        rw [EuclideanSpace.norm_eq]
        have hnn : 0 ≤ ∑ I, ‖(matToCLM D x).ofLp I‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        refine Real.sqrt_le_iff.mpr ⟨hnn, ?_⟩
        have hterm : ∀ I, ‖(matToCLM D x).ofLp I‖ ^ 2 ≤
            ‖(matToCLM D x).ofLp I‖ * ∑ J, ‖(matToCLM D x).ofLp J‖ := fun I => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ I)) (norm_nonneg _)
        calc ∑ I, ‖(matToCLM D x).ofLp I‖ ^ 2
            ≤ ∑ I, ‖(matToCLM D x).ofLp I‖ * ∑ J, ‖(matToCLM D x).ofLp J‖ :=
              Finset.sum_le_sum fun I _ => hterm I
          _ = (∑ I, ‖(matToCLM D x).ofLp I‖) ^ 2 := by rw [← Finset.sum_mul, sq]
      calc ‖matToCLM D x‖ ≤ ∑ I, ‖(matToCLM D x).ofLp I‖ := hsq
        _ ≤ ∑ I, (∑ J, ‖D I J‖) * ‖x‖ := Finset.sum_le_sum fun I _ => hcoord I
        _ = (∑ I, ∑ J, ‖D I J‖) * ‖x‖ := by rw [← Finset.sum_mul]
    have hsum0 : Tendsto (fun m => ∑ I : QL.IndexSubset d k, ∑ J : QL.IndexSubset d k,
        ‖QL.compound k (X m) I J - QL.compound k L I J‖) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _I : QL.IndexSubset d k, ∑ _J : QL.IndexSubset d k, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_sum_finset Finset.univ _ _ fun I _ =>
        tendsto_sum_finset Finset.univ _ _ fun J _ => ?_
      exact tendsto_iff_norm_sub_tendsto_zero.mp (hcomp_entry I J)
    exact squeeze_zero (fun _ => norm_nonneg _) hbound hsum0
  exact hcomp_clm.norm

end ThompsonLogMajorization

/-! ## Concrete Non-Vacuity Witness -/

example :
    let I2 : Matrix (Fin 2) (Fin 2) ℂ := 1
    ‖matToCLM (I2 * I2 * I2)‖ ^ 2 ≤ ‖matToCLM ((I2 * I2) * (I2 * I2) * (I2 * I2))‖ :=
  opNorm_psd_sandwich_sq_le Matrix.isHermitian_one Matrix.PosSemidef.one

end MatrixInequalities
