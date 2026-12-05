import MatrixInequalities.CordesDyadic

/-!
# All-`d` Exponential Majorization Chain

Certifies `λ(e^{A+B}) ≺_log λ(e^{A/2} e^B e^{A/2}) ≺ λ(Re(e^A e^B))` for arbitrary
Hermitian `A, B : Matrix (Fin d) (Fin d) ℂ` (`d ≥ 1`).
-/

set_option autoImplicit false

open ContinuousLinearMap InnerProductSpace Matrix Filter Topology
open MatrixInequalities.LibF MatrixInequalities.LibOp
open scoped Matrix BigOperators ComplexOrder

namespace MatrixInequalities

section ThompsonLogMajorization

private lemma tendsto_symm_lie_trotter {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    Tendsto (fun r : ℕ => matToCLM
      ((matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A) *
        matrixExp ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • B) *
        matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A)) ^ (2 ^ r)))
      atTop (𝓝 (matToCLM (matrixExp (A + B)))) := by
  have hsubseq : Tendsto (fun r : ℕ => (2 : ℕ) ^ r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.lt_two_pow_self.le) tendsto_id
  have hlt := (tendsto_lie_trotter A B).comp hsubseq
  have hconj_eq : ∀ r : ℕ,
      (matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A) *
        matrixExp ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • B) *
        matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A)) ^ (2 ^ r) =
      matrixExp (-((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A)) *
        (matrixExp ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • A) *
          matrixExp ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • B)) ^ (2 ^ r) *
        matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A) := by
    intro r
    set a := (((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A
    set b := (((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • B
    have ha2 : a + a = (((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • A := by
      dsimp only [a]; rw [← add_smul]; congr 1
      have h2r : (((2 : ℕ) ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hpow : (((2 : ℕ) ^ (r + 1) : ℕ) : ℂ) = 2 * (((2 : ℕ) ^ r : ℕ) : ℂ) := by
        push_cast; ring
      rw [hpow]; field_simp [h2r]; ring
    have hEa2 : matrixExp a * matrixExp a = matrixExp ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • A) := by
      rw [← matrixExp_add_of_commute (Commute.refl a), ha2]
    have hinv_a : matrixExp (-a) * matrixExp a = 1 := by
      rw [← matrixExp_add_of_commute (by show (-a) * a = a * (-a); simp), neg_add_cancel,
        matrixExp_zero]
    have hpow_conj : ∀ m : ℕ, (matrixExp a * matrixExp b * matrixExp a) ^ m =
        matrixExp (-a) * (matrixExp ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • A) * matrixExp b) ^ m *
          matrixExp a := by
      intro m
      induction m with
      | zero => simp [hinv_a]
      | succ m ihm =>
        rw [pow_succ, pow_succ, ihm]
        calc matrixExp (-a) * (matrixExp ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • A) * matrixExp b) ^ m *
              matrixExp a * (matrixExp a * matrixExp b * matrixExp a)
            = matrixExp (-a) * (matrixExp ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • A) * matrixExp b) ^ m *
              ((matrixExp a * matrixExp a) * matrixExp b) * matrixExp a := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hEa2]; simp only [Matrix.mul_assoc]
    exact hpow_conj (2 ^ r)
  have hcoeff0 : Tendsto (fun r : ℕ => ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun r : ℕ => (((2 : ℕ) ^ (r + 1) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun r => Nat.lt_two_pow_self.le) (tendsto_add_atTop_nat 1))
    have hreal : Tendsto (fun r : ℕ => ((((2 : ℕ) ^ (r + 1) : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsub
    have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
    rw [Complex.ofReal_zero] at hcomp
    exact hcomp.congr fun r => by simp
  let : NormedAlgebra ℚ (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :=
    NormedAlgebra.restrictScalars ℚ ℂ (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
  have hEa_lim : Tendsto (fun r : ℕ => matToCLM (matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A)))
      atTop (𝓝 1) := by
    have harg : Tendsto (fun r : ℕ => ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹) • matToCLM A)
        atTop (𝓝 0) := by
      have h0 : (0 : ℂ) • matToCLM A = 0 := zero_smul ℂ (matToCLM A)
      rw [← h0]
      exact hcoeff0.smul_const (matToCLM A)
    have hexp : Tendsto (fun r : ℕ => NormedSpace.exp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • matToCLM A))
        atTop (𝓝 (NormedSpace.exp (0 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)))) :=
      (NormedSpace.exp_continuous.tendsto 0).comp harg
    rw [NormedSpace.exp_zero] at hexp
    refine hexp.congr fun r => ?_
    rw [matToCLM_matrixExp, matToCLM_smul]
  have hEna_lim : Tendsto (fun r : ℕ => matToCLM (matrixExp (-((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A))))
      atTop (𝓝 1) := by
    have harg : Tendsto (fun r : ℕ => -(((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹) • matToCLM A))
        atTop (𝓝 0) := by
      have h0 : -((0 : ℂ) • matToCLM A) = 0 := by
        rw [zero_smul ℂ (matToCLM A), neg_zero]
      rw [← h0]
      exact (hcoeff0.smul_const (matToCLM A)).neg
    have hexp : Tendsto (fun r : ℕ => NormedSpace.exp (-(((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹) • matToCLM A)))
        atTop (𝓝 (NormedSpace.exp (0 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)))) :=
      (NormedSpace.exp_continuous.tendsto 0).comp harg
    rw [NormedSpace.exp_zero] at hexp
    refine hexp.congr fun r => ?_
    rw [matToCLM_matrixExp, matToCLM_neg, matToCLM_smul]
  have hprod := (hEna_lim.mul hlt).mul hEa_lim
  simp only [one_mul, mul_one] at hprod
  refine hprod.congr fun r => ?_
  change (matToCLM _ ∘L matToCLM _) ∘L matToCLM _ = _
  rw [← matToCLM_mul, ← matToCLM_mul, hconj_eq r]

private lemma compound_pow {d k : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) :
    QL.compound k (M ^ m) = (QL.compound k M) ^ m := by
  induction m with
  | zero => simp [QL.compound_one]
  | succ m ihm => rw [pow_succ, pow_succ, QL.compound_mul, ihm]

private lemma opNorm_compound_sandwich_dyadic {d k : ℕ}
    {U V : Matrix (Fin d) (Fin d) ℂ}
    (hU : U.IsHermitian) (hV : V.PosSemidef) (r : ℕ) :
    ‖matToCLM (QL.compound k ((U * V * U) ^ (2 ^ r)))‖ ≤
      ‖matToCLM (QL.compound k (U ^ (2 ^ r) * V ^ (2 ^ r) * U ^ (2 ^ r)))‖ := by
  have hUc : (QL.compound k U).IsHermitian := by
    rw [Matrix.IsHermitian, ← QL.compound_conjTranspose, hU.eq]
  have hVc : (QL.compound k V).PosSemidef := compound_posSemidef hV
  have hUVUc : (QL.compound k U * QL.compound k V * QL.compound k U).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hUc.eq, hVc.isHermitian.eq, Matrix.mul_assoc]
  calc ‖matToCLM (QL.compound k ((U * V * U) ^ (2 ^ r)))‖
      = ‖matToCLM ((QL.compound k U * QL.compound k V * QL.compound k U) ^ (2 ^ r))‖ := by
        rw [compound_pow, QL.compound_mul, QL.compound_mul]
    _ = ‖matToCLM (QL.compound k U * QL.compound k V * QL.compound k U)‖ ^ (2 ^ r) :=
        opNorm_hermitian_pow hUVUc Nat.one_le_two_pow
    _ ≤ ‖matToCLM (QL.compound k U ^ (2 ^ r) * QL.compound k V ^ (2 ^ r) * QL.compound k U ^ (2 ^ r))‖ :=
        opNorm_psd_sandwich_pow_two_pow_le r hUc hVc
    _ = ‖matToCLM (QL.compound k (U ^ (2 ^ r) * V ^ (2 ^ r) * U ^ (2 ^ r)))‖ := by
        rw [← compound_pow, ← compound_pow, ← QL.compound_mul, ← QL.compound_mul]

private lemma thompson_dyadic_step {d k : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (r : ℕ) :
    ‖matToCLM (QL.compound k
      ((matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A) *
        matrixExp ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • B) *
        matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A)) ^ (2 ^ r)))‖ ≤
      ‖matToCLM (QL.compound k (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)))‖ := by
  have hAr_h : ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]; congr 1; simp
  have hBr_h : ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hB.eq]; congr 1; simp
  have hU_pow : (matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A)) ^ (2 ^ r) =
      matrixExp ((2 : ℂ)⁻¹ • A) := by
    have hscal : (((2 : ℕ) ^ r : ℕ) : ℂ) * (((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      have h2r : (((2 : ℕ) ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have h2r1 : (((2 : ℕ) ^ (r + 1) : ℕ) : ℂ) = 2 * (((2 : ℕ) ^ r : ℕ) : ℂ) := by
        push_cast; ring
      rw [h2r1]; field_simp [h2r]
    rw [← matrixExp_nsmul, smul_smul, hscal]
  have hV_pow : (matrixExp ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • B)) ^ (2 ^ r) = matrixExp B := by
    have hscal : (((2 : ℕ) ^ r : ℕ) : ℂ) * (((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by positivity))
    rw [← matrixExp_nsmul, smul_smul, hscal, one_smul]
  have hbd := opNorm_compound_sandwich_dyadic (k := k)
    (matrixExp_isHermitian hAr_h) (matrixExp_posSemidef hBr_h) r
  rwa [hU_pow, hV_pow] at hbd

private lemma exp_mid_isHermitian {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian := by
  have hA2 : ((2 : ℂ)⁻¹ • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]; congr 1; simp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (matrixExp_isHermitian hA2).eq, (matrixExp_isHermitian hB).eq, Matrix.mul_assoc]

private lemma exp_re_isHermitian {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((2 : ℂ)⁻¹ • (matrixExp A * matrixExp B + matrixExp B * matrixExp A)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (matrixExp_isHermitian hA).eq, (matrixExp_isHermitian hB).eq, add_comm]
  congr 1; simp

private lemma thompson_exp_log_majorization_aux {d k : ℕ} (hkd : k ≤ d)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (matrixExp (A + B)).IsHermitian)
    (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian) :
    ∏ j : Fin k, hAB.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ≤
      ∏ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) := by
  have hA2_herm : ((2 : ℂ)⁻¹ • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]; congr 1; simp
  have hAB_psd : (matrixExp (A + B)).PosSemidef := matrixExp_posSemidef (hA.add hB)
  have hMid_psd : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).PosSemidef := by
    have hfac : matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A) =
        (matrixExp ((2 : ℂ)⁻¹ • A))ᴴ * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A) := by
      rw [(matrixExp_isHermitian hA2_herm).eq]
    rw [hfac]; exact (matrixExp_posSemidef hB).conjTranspose_mul_mul_same _
  have hlhs : ∏ j : Fin k, hAB.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) =
      ‖matToCLM (QL.compound k (matrixExp (A + B)))‖ := by
    rw [opNorm_matToCLM_compound hkd]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (matrixSingularValue_eq_eigenvalues₀_of_posSemidef hAB_psd
      ((j.castLE hkd).cast (Fintype.card_fin d).symm)).symm
  have hrhs : ∏ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) =
      ‖matToCLM (QL.compound k (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)))‖ := by
    rw [opNorm_matToCLM_compound hkd]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (matrixSingularValue_eq_eigenvalues₀_of_posSemidef hMid_psd
      ((j.castLE hkd).cast (Fintype.card_fin d).symm)).symm
  rw [hlhs, hrhs]
  exact le_of_tendsto (tendsto_opNorm_compound (tendsto_symm_lie_trotter A B))
    (Filter.Eventually.of_forall fun r => thompson_dyadic_step hA hB r)

/-- **Thompson's All-`d` Weak Log-Majorization Inequality:**
For all `d : ℕ`, all Hermitian `A, B : Matrix (Fin d) (Fin d) ℂ`, and all `k ≤ d`,
proves Hermiticity and `∏_{j < k} λ_j(e^{A + B}) ≤ ∏_{j < k} λ_j(e^{A / 2} e^B e^{A / 2})`. -/
theorem thompson_exp_log_majorization {d k : ℕ} (hkd : k ≤ d)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (hAB : (matrixExp (A + B)).IsHermitian)
      (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian),
      ∏ j : Fin k, hAB.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ≤
        ∏ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) :=
  ⟨matrixExp_isHermitian (hA.add hB), exp_mid_isHermitian hA hB,
    thompson_exp_log_majorization_aux hkd hA hB _ _⟩

private lemma thompson_exp_det_eq_aux {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (matrixExp (A + B)).IsHermitian)
    (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian) :
    ∏ j : Fin d, hAB.eigenvalues₀ (j.cast (Fintype.card_fin d).symm) =
      ∏ j : Fin d, hMid.eigenvalues₀ (j.cast (Fintype.card_fin d).symm) := by
  have hsub : Subsingleton (QL.IndexSubset d d) := ⟨fun S T => Subtype.ext <| by
    have hS : S.1 = Finset.univ := Finset.eq_univ_of_card S.1 (by rw [S.2, Fintype.card_fin])
    have hT : T.1 = Finset.univ := Finset.eq_univ_of_card T.1 (by rw [T.2, Fintype.card_fin])
    exact hS.trans hT.symm⟩
  have hcomm_top : ∀ X Y : Matrix (QL.IndexSubset d d) (QL.IndexSubset d d) ℂ, Commute X Y := by
    intro X Y; show X * Y = Y * X
    ext I J; rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Subsingleton.elim I K, Subsingleton.elim J K, mul_comm]
  have hconst : ∀ r : ℕ,
      QL.compound d
        ((matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A) *
          matrixExp ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • B) *
          matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A)) ^ (2 ^ r)) =
      QL.compound d (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)) := by
    intro r
    have hU_pow : (matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A)) ^ (2 ^ r) =
        matrixExp ((2 : ℂ)⁻¹ • A) := by
      have hscal : (((2 : ℕ) ^ r : ℕ) : ℂ) * (((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
        have h2r : (((2 : ℕ) ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        have h2r1 : (((2 : ℕ) ^ (r + 1) : ℕ) : ℂ) = 2 * (((2 : ℕ) ^ r : ℕ) : ℂ) := by
          push_cast; ring
        rw [h2r1]; field_simp [h2r]
      rw [← matrixExp_nsmul, smul_smul, hscal]
    have hV_pow : (matrixExp ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • B)) ^ (2 ^ r) = matrixExp B := by
      have hscal : (((2 : ℕ) ^ r : ℕ) : ℂ) * (((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ = 1 :=
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by positivity))
      rw [← matrixExp_nsmul, smul_smul, hscal, one_smul]
    rw [compound_pow, QL.compound_mul, QL.compound_mul]
    have hcUV := hcomm_top (QL.compound d (matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A)))
      (QL.compound d (matrixExp ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • B)))
    have hcUVU := hcomm_top
      (QL.compound d (matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A)) *
        QL.compound d (matrixExp ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • B)))
      (QL.compound d (matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A)))
    rw [hcUVU.mul_pow, hcUV.mul_pow, ← compound_pow, ← compound_pow, ← QL.compound_mul,
      ← QL.compound_mul, hU_pow, hV_pow]
  have hA2_herm : ((2 : ℂ)⁻¹ • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]; congr 1; simp
  have hAB_psd : (matrixExp (A + B)).PosSemidef := matrixExp_posSemidef (hA.add hB)
  have hMid_psd : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).PosSemidef := by
    have hfac : matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A) =
        (matrixExp ((2 : ℂ)⁻¹ • A))ᴴ * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A) := by
      rw [(matrixExp_isHermitian hA2_herm).eq]
    rw [hfac]; exact (matrixExp_posSemidef hB).conjTranspose_mul_mul_same _
  have hlhs : ∏ j : Fin d, hAB.eigenvalues₀ (j.cast (Fintype.card_fin d).symm) =
      ‖matToCLM (QL.compound d (matrixExp (A + B)))‖ := by
    rw [opNorm_matToCLM_compound (le_refl d)]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (matrixSingularValue_eq_eigenvalues₀_of_posSemidef hAB_psd
      (j.cast (Fintype.card_fin d).symm)).symm
  have hrhs : ∏ j : Fin d, hMid.eigenvalues₀ (j.cast (Fintype.card_fin d).symm) =
      ‖matToCLM (QL.compound d (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)))‖ := by
    rw [opNorm_matToCLM_compound (le_refl d)]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (matrixSingularValue_eq_eigenvalues₀_of_posSemidef hMid_psd
      (j.cast (Fintype.card_fin d).symm)).symm
  rw [hlhs, hrhs]
  have hlim1 := tendsto_opNorm_compound (k := d) (tendsto_symm_lie_trotter A B)
  have hlim2 : Tendsto (fun r : ℕ => ‖matToCLM (QL.compound d
      ((matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A) *
        matrixExp ((((2 : ℕ) ^ r : ℕ) : ℂ)⁻¹ • B) *
        matrixExp ((((2 : ℕ) ^ (r + 1) : ℕ) : ℂ)⁻¹ • A)) ^ (2 ^ r)))‖)
      atTop (𝓝 ‖matToCLM (QL.compound d
        (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)))‖) := by
    simp_rw [hconst]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Top-Compound Determinant Equality (`k = d`) for Full Log-Majorization:**
For all `d : ℕ` and all Hermitian `A, B : Matrix (Fin d) (Fin d) ℂ`, proves Hermiticity and
`∏_{j < d} λ_j(e^{A + B}) = ∏_{j < d} λ_j(e^{A / 2} e^B e^{A / 2})`. -/
theorem thompson_exp_det_eq {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (hAB : (matrixExp (A + B)).IsHermitian)
      (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian),
      ∏ j : Fin d, hAB.eigenvalues₀ (j.cast (Fintype.card_fin d).symm) =
        ∏ j : Fin d, hMid.eigenvalues₀ (j.cast (Fintype.card_fin d).symm) :=
  ⟨matrixExp_isHermitian (hA.add hB), exp_mid_isHermitian hA hB,
    thompson_exp_det_eq_aux hA hB _ _⟩

private lemma thompson_exp_rpow_weak_majorization_aux {d k : ℕ} (hkd : k ≤ d) {p : ℝ} (hp : 0 < p)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (matrixExp (A + B)).IsHermitian)
    (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian) :
    ∑ j : Fin k, hAB.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ^ p ≤
      ∑ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ^ p := by
  let a : ℕ → ℝ := fun j =>
    if h : j < d then hAB.eigenvalues₀ ((⟨j, h⟩ : Fin d).cast (Fintype.card_fin d).symm) else 0
  let b : ℕ → ℝ := fun j =>
    if h : j < d then hMid.eigenvalues₀ ((⟨j, h⟩ : Fin d).cast (Fintype.card_fin d).symm) else 0
  have hAB_psd : (matrixExp (A + B)).PosSemidef := matrixExp_posSemidef (hA.add hB)
  have hA2_herm : ((2 : ℂ)⁻¹ • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]; congr 1; simp
  have hMid_psd : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).PosSemidef := by
    have : matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A) =
        (matrixExp ((2 : ℂ)⁻¹ • A))ᴴ * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A) := by
      rw [(matrixExp_isHermitian hA2_herm).eq]
    rw [this]; exact (matrixExp_posSemidef hB).conjTranspose_mul_mul_same _
  have ha_nn : ∀ j, 0 ≤ a j := fun j => by
    dsimp only [a]; split_ifs with h
    · rw [← matrixSingularValue_eq_eigenvalues₀_of_posSemidef hAB_psd
        ((⟨j, h⟩ : Fin d).cast (Fintype.card_fin d).symm)]
      exact matrixSingularValue_nonneg _ _
    · exact le_rfl
  have hb_nn : ∀ j, 0 ≤ b j := fun j => by
    dsimp only [b]; split_ifs with h
    · rw [← matrixSingularValue_eq_eigenvalues₀_of_posSemidef hMid_psd
        ((⟨j, h⟩ : Fin d).cast (Fintype.card_fin d).symm)]
      exact matrixSingularValue_nonneg _ _
    · exact le_rfl
  have ha_anti : Antitone a := by
    intro i j hij
    by_cases hj : j < d
    · have hi : i < d := lt_of_le_of_lt hij hj
      dsimp only [a]
      rw [dite_eq_left hi, dite_eq_left hj]
      exact hAB.eigenvalues₀_antitone (Fin.le_def.mpr hij)
    · have h0 : a j = 0 := by dsimp only [a]; rw [dite_eq_right hj]
      rw [h0]; exact ha_nn i
  have hlog : ∀ m ≤ k, ∏ j ∈ Finset.range m, a j ≤ ∏ j ∈ Finset.range m, b j := by
    intro m hm
    have hmd : m ≤ d := hm.trans hkd
    have h1 := thompson_exp_log_majorization_aux hmd hA hB hAB hMid
    have hprod_a : ∏ j ∈ Finset.range m, a j =
        ∏ j : Fin m, hAB.eigenvalues₀ ((j.castLE hmd).cast (Fintype.card_fin d).symm) := by
      rw [← Fin.prod_univ_eq_prod_range a m]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [a]; rw [dite_eq_left (lt_of_lt_of_le j.2 hmd)]; rfl
    have hprod_b : ∏ j ∈ Finset.range m, b j =
        ∏ j : Fin m, hMid.eigenvalues₀ ((j.castLE hmd).cast (Fintype.card_fin d).symm) := by
      rw [← Fin.prod_univ_eq_prod_range b m]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [b]; rw [dite_eq_left (lt_of_lt_of_le j.2 hmd)]; rfl
    rw [hprod_a, hprod_b]; exact h1
  have hsum := sum_rpow_le_of_log_submajorizes hp ha_nn hb_nn ha_anti hlog
  have hsa : ∑ j ∈ Finset.range k, a j ^ p =
      ∑ j : Fin k, hAB.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ^ p := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => a j ^ p) k]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [a]; rw [dite_eq_left (lt_of_lt_of_le j.2 hkd)]; rfl
  have hsb : ∑ j ∈ Finset.range k, b j ^ p =
      ∑ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ^ p := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => b j ^ p) k]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [b]; rw [dite_eq_left (lt_of_lt_of_le j.2 hkd)]; rfl
  rwa [hsa, hsb] at hsum

/-- **Weyl Log-to-`L_p` Weak Majorization (`p > 0`, All `k ≤ d`):**
Proves Hermiticity and `∑_{j < k} λ_j(e^{A + B})^p ≤ ∑_{j < k} λ_j(e^{A / 2} e^B e^{A / 2})^p`. -/
theorem thompson_exp_rpow_weak_majorization {d k : ℕ} (hkd : k ≤ d) {p : ℝ} (hp : 0 < p)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (hAB : (matrixExp (A + B)).IsHermitian)
      (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian),
      ∑ j : Fin k, hAB.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ^ p ≤
        ∑ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ^ p :=
  ⟨matrixExp_isHermitian (hA.add hB), exp_mid_isHermitian hA hB,
    thompson_exp_rpow_weak_majorization_aux hkd hp hA hB _ _⟩

/-- **Thompson All-`d` Weak Majorization (`p = 1`):**
Proves Hermiticity and `∑_{j < k} λ_j(e^{A + B}) ≤ ∑_{j < k} λ_j(e^{A / 2} e^B e^{A / 2})`. -/
theorem thompson_exp_weak_majorization {d k : ℕ} (hkd : k ≤ d)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (hAB : (matrixExp (A + B)).IsHermitian)
      (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian),
      ∑ j : Fin k, hAB.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ≤
        ∑ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) :=
  ⟨matrixExp_isHermitian (hA.add hB), exp_mid_isHermitian hA hB, by
    simpa only [Real.rpow_one] using
      thompson_exp_rpow_weak_majorization_aux hkd zero_lt_one hA hB _ _⟩

end ThompsonLogMajorization

/-! ## Part 3: Schur Majorization `λ(e^{A/2} e^B e^{A/2}) ≺ λ(Re(e^A e^B))` & Full Chain -/

section SchurRealPartMajorization

/-- Given `k` linearly independent eigenvectors `w_0, …, w_{k-1}` of a matrix `X` with real
eigenvalues `μ_0, …, μ_{k-1}`, there exists a rank-`k` orthogonal projection `P` such that
`(P * X).trace = ∑ j, μ_j`. -/
private lemma exists_proj_trace_eq_sum_eigenvalues {d k : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    (w : Fin k → EuclideanSpace ℂ (Fin d)) (μ : Fin k → ℝ)
    (hw_li : LinearIndependent ℂ w)
    (hw_eig : ∀ j : Fin k, matToCLM X (w j) = (μ j : ℂ) • w j) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ,
      P.IsHermitian ∧ P * P = P ∧ (P.trace).re = (k : ℝ) ∧
        (P * X).trace = ∑ j : Fin k, (μ j : ℂ) := by
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := Submodule.span ℂ (Set.range w)
  have hfinW : Module.finrank ℂ W = k := by
    rw [finrank_span_eq_card hw_li, Fintype.card_fin]
  have hW_inv : ∀ y ∈ W, matToCLM X y ∈ W := by
    intro y hy
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨c, rfl⟩ := hy
    rw [map_sum]
    refine Submodule.sum_mem W fun j _ => ?_
    rw [map_smul, hw_eig j]
    exact W.smul_mem _ (W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
  let T : W →ₗ[ℂ] W :=
    { toFun := fun y => ⟨matToCLM X y.1, hW_inv y.1 y.2⟩
      map_add' := fun a b => Subtype.ext (map_add _ a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul _ c a.1) }
  let bw : Module.Basis (Fin k) ℂ W := Module.Basis.span hw_li
  have hT_bw : ∀ j : Fin k, T (bw j) = (μ j : ℂ) • bw j := by
    intro j; apply Subtype.ext
    change matToCLM X (bw j : EuclideanSpace ℂ (Fin d)) = (μ j : ℂ) • (bw j : EuclideanSpace ℂ (Fin d))
    have hbw : (bw j : EuclideanSpace ℂ (Fin d)) = w j :=
      congrArg Subtype.val (Module.Basis.span_apply hw_li j)
    rw [hbw, hw_eig j]
  have htrace_T : LinearMap.trace ℂ W T = ∑ j : Fin k, (μ j : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ bw T]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.toMatrix_apply, hT_bw j, map_smul, bw.repr_self]
    simp
  let u0 := stdOrthonormalBasis ℂ W
  let eW : Fin k ≃ Fin (Module.finrank ℂ W) := finCongr hfinW.symm
  let u : OrthonormalBasis (Fin k) ℂ W := u0.reindex eW.symm
  let Q : Matrix (Fin d) (Fin k) ℂ := Matrix.of fun a r => (u r : EuclideanSpace ℂ (Fin d)).ofLp a
  let P : Matrix (Fin d) (Fin d) ℂ := Q * Qᴴ
  have hQQ : Qᴴ * Q = 1 := by
    ext r s
    simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have horth : inner ℂ (u r : EuclideanSpace ℂ (Fin d)) (u s : EuclideanSpace ℂ (Fin d)) =
        if r = s then 1 else 0 := orthonormal_iff_ite.mp u.orthonormal r s
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at horth
    simpa [dotProduct, Complex.star_def] using horth
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp only [P]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hP_id : P * P = P := by
    dsimp only [P]
    calc Q * Qᴴ * (Q * Qᴴ) = Q * (Qᴴ * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * Qᴴ := by rw [hQQ, Matrix.mul_one]
  have hP_tr : (P.trace).re = (k : ℝ) := by
    dsimp only [P]
    rw [Matrix.trace_mul_comm, hQQ, Matrix.trace_one, Fintype.card_fin]
    simp
  have htr_PX : (P * X).trace = LinearMap.trace ℂ W T := by
    rw [LinearMap.trace_eq_matrix_trace ℂ u.toBasis T]
    dsimp only [P]
    calc (Q * Qᴴ * X).trace = (Q * (Qᴴ * X)).trace := by simp only [Matrix.mul_assoc]
      _ = (Qᴴ * X * Q).trace := Matrix.trace_mul_comm Q (Qᴴ * X)
      _ = (LinearMap.toMatrix u.toBasis u.toBasis T).trace := by
          simp only [Matrix.trace, Matrix.diag]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hcoord : LinearMap.toMatrix u.toBasis u.toBasis T r r =
              inner ℂ (u r) (T (u r)) := by
            rw [LinearMap.toMatrix_apply, u.coe_toBasis_repr_apply, u.repr_apply_apply,
              u.coe_toBasis]
          rw [hcoord]
          change (Qᴴ * X * Q) r r = inner ℂ (u r : EuclideanSpace ℂ (Fin d)) (matToCLM X (u r).1)
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
            matToCLM_apply, Matrix.mulVec, dotProduct, Pi.star_apply, Complex.star_def,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  exact ⟨P, hP_herm, hP_id, hP_tr, htr_PX.trans htrace_T⟩

/-- **Schur Real-Part Majorization , Step 2):**
For all `d : ℕ`, all Hermitian `A, B : Matrix (Fin d) (Fin d) ℂ`, and all `k ≤ d`:
`∑_{j < k} λ_j(e^{A/2} e^B e^{A/2}) ≤ ∑_{j < k} λ_j((e^A e^B + e^B e^A) / 2)`. -/
private lemma exp_product_real_part_majorization_aux {d k : ℕ} (hkd : k ≤ d)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian)
    (hRe : ((2 : ℂ)⁻¹ • (matrixExp A * matrixExp B + matrixExp B * matrixExp A)).IsHermitian) :
    ∑ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ≤
      ∑ j : Fin k, hRe.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) := by
  let Ea2 : Matrix (Fin d) (Fin d) ℂ := matrixExp ((2 : ℂ)⁻¹ • A)
  let En2 : Matrix (Fin d) (Fin d) ℂ := matrixExp (-((2 : ℂ)⁻¹ • A))
  let X : Matrix (Fin d) (Fin d) ℂ := matrixExp A * matrixExp B
  let M : Matrix (Fin d) (Fin d) ℂ := Ea2 * matrixExp B * Ea2
  have hEa2_mul : Ea2 * Ea2 = matrixExp A := by
    dsimp only [Ea2]
    rw [← matrixExp_add_of_commute (Commute.refl _), ← add_smul]
    norm_num
  have hEa2_inv : En2 * Ea2 = 1 := by
    dsimp only [En2, Ea2]
    rw [← matrixExp_add_of_commute (by show (-_) * _ = _ * (-_); simp), neg_add_cancel,
      matrixExp_zero]
  have hX_sim : X * Ea2 = Ea2 * M := by
    dsimp only [X, M]
    rw [← hEa2_mul]; simp only [Matrix.mul_assoc]
  let e0 : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  let idx : Fin k → Fin d := fun j => e0 ((j.castLE hkd).cast (Fintype.card_fin d).symm)
  let w : Fin k → EuclideanSpace ℂ (Fin d) := fun j => matToCLM Ea2 (hMid.eigenvectorBasis (idx j))
  let μ : Fin k → ℝ := fun j => hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm)
  have hw_eig : ∀ j : Fin k, matToCLM X (w j) = (μ j : ℂ) • w j := by
    intro j
    ext a
    have h1 : X *ᵥ (Ea2 *ᵥ (hMid.eigenvectorBasis (idx j)).ofLp) =
        Ea2 *ᵥ (M *ᵥ (hMid.eigenvectorBasis (idx j)).ofLp) := by
      rw [Matrix.mulVec_mulVec, hX_sim, ← Matrix.mulVec_mulVec]
    have h2 : M *ᵥ (hMid.eigenvectorBasis (idx j)).ofLp =
        (μ j : ℂ) • (hMid.eigenvectorBasis (idx j)).ofLp := by
      have hm := hMid.mulVec_eigenvectorBasis (idx j)
      have hev : hMid.eigenvalues (idx j) = μ j := by
        simp [Matrix.IsHermitian.eigenvalues, idx, e0, μ]
      rw [hev] at hm
      ext b; have hb := congrFun hm b; simpa [Complex.real_smul] using hb
    rw [h2, Matrix.mulVec_smul] at h1
    change (X *ᵥ (Ea2 *ᵥ (hMid.eigenvectorBasis (idx j)).ofLp)) a =
      (μ j : ℂ) * (Ea2 *ᵥ (hMid.eigenvectorBasis (idx j)).ofLp) a
    exact congrFun h1 a
  have hw_li : LinearIndependent ℂ w := by
    have hidx_inj : Function.Injective idx := by
      intro a b hab
      have h1 := e0.injective hab
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    have hv_li : LinearIndependent ℂ (fun j : Fin k => hMid.eigenvectorBasis (idx j)) :=
      (hMid.eigenvectorBasis.orthonormal.linearIndependent).comp idx hidx_inj
    have hEa2_inj : LinearMap.ker (matToCLM Ea2).toLinearMap = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have h0 : Ea2 *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hx
      ext a
      have h1 : x.ofLp = En2 *ᵥ (Ea2 *ᵥ x.ofLp) := by
        rw [Matrix.mulVec_mulVec, hEa2_inv, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at h1
      exact congrFun h1 a
    exact hv_li.map' (matToCLM Ea2).toLinearMap hEa2_inj
  obtain ⟨P, hP_herm, hP_id, hP_tr, htr_PX⟩ :=
    exists_proj_trace_eq_sum_eigenvalues X w μ hw_li hw_eig
  have hX_conj : Xᴴ = matrixExp B * matrixExp A := by
    dsimp only [X]
    rw [Matrix.conjTranspose_mul, (matrixExp_isHermitian hA).eq, (matrixExp_isHermitian hB).eq]
  have hRe_tr : ((P * ((2 : ℂ)⁻¹ • (matrixExp A * matrixExp B + matrixExp B * matrixExp A))).trace).re =
      ((P * X).trace).re := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add, Matrix.trace_add]
    have h1 : ((P * (matrixExp B * matrixExp A)).trace).re = ((P * X).trace).re := by
      rw [← hX_conj]
      have hconj : P * Xᴴ = (X * P)ᴴ := by
        symm; rw [Matrix.conjTranspose_mul, hP_herm.eq]
      rw [hconj, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re,
        Matrix.trace_mul_comm]
    have h2 : ((2 : ℂ)⁻¹ * ((P * X).trace + (P * (matrixExp B * matrixExp A)).trace)).re =
        (((P * X).trace).re + ((P * (matrixExp B * matrixExp A)).trace).re) / 2 := by
      simp [Complex.mul_re, Complex.add_re]; ring
    rw [h2, h1]; ring
  have hkf := re_trace_proj_mul_le_sum_eigenvalues₀ hP_herm hP_id hP_tr hRe
  rw [hRe_tr, htr_PX, Complex.re_sum] at hkf
  have hlhs_eq : (∑ j : Fin k, ((μ j : ℂ)).re) = ∑ j : Fin k, μ j := by
    refine Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
  have hrhs_eq : (∑ r : Fin (Fintype.card (Fin d)), if r.1 < k then hRe.eigenvalues₀ r else 0) =
      ∑ j : Fin k, hRe.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r hr => (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun r1 _ r2 _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      (fun j _ => ⟨(j.castLE hkd).cast (Fintype.card_fin d).symm,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
      (fun _ _ => by congr 1)
  rw [hlhs_eq, hrhs_eq] at hkf
  exact hkf

/-- **Schur Real-Part Majorization Link (`λ(e^{A/2} e^B e^{A/2}) ≺_w λ(Re(e^A e^B))`):**
Proves Hermiticity and `∑_{j < k} λ_j(e^{A/2} e^B e^{A/2}) ≤ ∑_{j < k} λ_j(Re(e^A e^B))`. -/
theorem exp_product_real_part_majorization {d k : ℕ} (hkd : k ≤ d)
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian)
      (hRe : ((2 : ℂ)⁻¹ • (matrixExp A * matrixExp B + matrixExp B * matrixExp A)).IsHermitian),
      ∑ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ≤
        ∑ j : Fin k, hRe.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) :=
  ⟨exp_mid_isHermitian hA hB, exp_re_isHermitian hA hB,
    exp_product_real_part_majorization_aux hkd hA hB _ _⟩

/-- **Full All-`d` Exponential Majorization Chain:**
For EVERY `d : ℕ` and EVERY pair of Hermitian matrices `A, B : Matrix (Fin d) (Fin d) ℂ`,
proves Hermiticity of `e^{A+B}`, `e^{A/2} e^B e^{A/2}`, and `Re(e^A e^B)`, together with:
1. Full log-majorization `λ(e^{A + B}) ≺_log λ(e^{A / 2} e^B e^{A / 2})` (including `k = d` det equality);
2. Weak majorization `λ(e^{A + B}) ≺_w λ(e^{A / 2} e^B e^{A / 2}) ≺ λ(Re(e^A e^B))`;
3. Full trace equality on the second link. -/
theorem all_dim_exp_majorization_chain {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (hAB : (matrixExp (A + B)).IsHermitian)
      (hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian)
      (hRe : ((2 : ℂ)⁻¹ • (matrixExp A * matrixExp B + matrixExp B * matrixExp A)).IsHermitian),
      (∀ (k : ℕ) (hkd : k ≤ d),
        ∏ j : Fin k, hAB.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ≤
          ∏ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm)) ∧
      (∏ j : Fin d, hAB.eigenvalues₀ (j.cast (Fintype.card_fin d).symm) =
        ∏ j : Fin d, hMid.eigenvalues₀ (j.cast (Fintype.card_fin d).symm)) ∧
      (∀ (k : ℕ) (hkd : k ≤ d),
        ∑ j : Fin k, hAB.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ≤
          ∑ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ∧
        ∑ j : Fin k, hMid.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm) ≤
          ∑ j : Fin k, hRe.eigenvalues₀ ((j.castLE hkd).cast (Fintype.card_fin d).symm)) ∧
      ((matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).trace).re =
        (((2 : ℂ)⁻¹ • (matrixExp A * matrixExp B + matrixExp B * matrixExp A)).trace).re := by
  have hAB : (matrixExp (A + B)).IsHermitian := matrixExp_isHermitian (hA.add hB)
  have hMid : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).IsHermitian :=
    exp_mid_isHermitian hA hB
  have hRe : ((2 : ℂ)⁻¹ • (matrixExp A * matrixExp B + matrixExp B * matrixExp A)).IsHermitian :=
    exp_re_isHermitian hA hB
  refine ⟨hAB, hMid, hRe,
    fun k hkd => thompson_exp_log_majorization_aux hkd hA hB hAB hMid,
    thompson_exp_det_eq_aux hA hB hAB hMid,
    fun k hkd => ⟨by simpa only [Real.rpow_one] using
        thompson_exp_rpow_weak_majorization_aux hkd zero_lt_one hA hB hAB hMid,
      exp_product_real_part_majorization_aux hkd hA hB hMid hRe⟩, ?_⟩
  have hEa2 : matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp ((2 : ℂ)⁻¹ • A) = matrixExp A := by
    rw [← matrixExp_add_of_commute (Commute.refl _), ← add_smul]; norm_num
  have h1 : (matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).trace =
      (matrixExp A * matrixExp B).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hEa2]
  have h2 : (matrixExp B * matrixExp A).trace = (matrixExp A * matrixExp B).trace :=
    Matrix.trace_mul_comm _ _
  rw [h1, Matrix.trace_smul, Matrix.trace_add, h2, smul_eq_mul]
  have h3 : (2 : ℂ)⁻¹ * ((matrixExp A * matrixExp B).trace + (matrixExp A * matrixExp B).trace) =
      (matrixExp A * matrixExp B).trace := by ring
  rw [h3]

end SchurRealPartMajorization

/-! ## Concrete Non-Vacuity Witness (`2 × 2` Non-Commuting Pauli Matrices) -/

example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    A * B ≠ B * A ∧
      ((matrixExp ((2 : ℂ)⁻¹ • A) * matrixExp B * matrixExp ((2 : ℂ)⁻¹ • A)).trace).re =
        (((2 : ℂ)⁻¹ • (matrixExp A * matrixExp B + matrixExp B * matrixExp A)).trace).re := by
  intro A B
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply]
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.conjTranspose_apply]
  obtain ⟨_, _, _, _, _, _, htr⟩ := all_dim_exp_majorization_chain hA hB
  refine ⟨?_, htr⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end MatrixInequalities
