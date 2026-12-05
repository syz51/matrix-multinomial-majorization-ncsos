/-
Foundations of `LibF` (`matrix-inequalities`):
Compound Matrix Operator Norm, Horn Multiplicative Weak Log-Majorization,
and Weyl–Horn Weak Log-to-`L_p` Majorization.

Builds directly atop `KyFanDominance` and `QL.compound` (`FormalMath.LinAlg.Tensor.Exterior`):
1. `compound_mem_unitaryGroup`: compound matrices preserve unitarity (`U ∈ U(d) → C_k(U) ∈ U(C(d,k))`).
2. `opNorm_matToCLM_compound`: exact operator norm of the `k`-th compound matrix equals the top-`k`
   singular-value product `‖C_k(A)‖_op = ∏_{j < k} σ_j(A)`.
3. **Horn's Multiplicative Weak Log-Majorization (`horn_prod_singularValue_mul_le`):**
   `∏_{j < k} σ_j(A B) ≤ (∏_{j < k} σ_j(A)) * (∏_{j < k} σ_j(B))` for all `k ≤ d`.
4. **Weak Log-Majorization → Weak `L_p` Majorization (`sum_rpow_le_of_log_submajorizes`):**
   `∏_{j < m} a_j ≤ ∏_{j < m} b_j` (`∀ m ≤ N`) implies `∑_{j < N} a_j^p ≤ ∑_{j < N} b_j^p`
   for every `p > 0` (via Karamata on `exp(p · t)` after cutting off at zero entries).
5. **Weyl–Horn Multiplicative-to-Additive `S_p` Bounds (`weyl_horn_sum_rpow_singularValue_mul_le`,
   `weyl_horn_schatten_mul_le`):** `‖A B‖_{S_p}^p ≤ ∑_j σ_j(A)^p σ_j(B)^p` for all `p > 0`.
-/
import MatrixInequalities.LibF.KyFanDominance
import MatrixInequalities.FormalMath.LinAlg.Tensor.Exterior

set_option autoImplicit false

namespace MatrixInequalities.LibF

open ContinuousLinearMap InnerProductSpace Matrix
open MatrixInequalities.LibOp
open scoped Matrix BigOperators InnerProduct ComplexOrder

section HornWeakLogMajorization

/-- Compound matrix functor preserves unitarity: `U ∈ U(d) → C_k(U) ∈ U(C(d, k))`. -/
theorem compound_mem_unitaryGroup {d k : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    QL.compound k (U : Matrix (Fin d) (Fin d) ℂ) ∈ Matrix.unitaryGroup (QL.IndexSubset d k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change QL.compound k (U : Matrix (Fin d) (Fin d) ℂ) *
      (QL.compound k (U : Matrix (Fin d) (Fin d) ℂ))ᴴ = 1
  rw [← QL.compound_conjTranspose, ← QL.compound_mul]
  have hUU : (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem U.2
  rw [hUU, QL.compound_one]

/-- Operator norm of a diagonal matrix is bounded above by `M` whenever every entry has norm `≤ M`. -/
lemma opNorm_matToCLM_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℂ) {M : ℝ} (hM : 0 ≤ M) (ht : ∀ i, ‖t i‖ ≤ M) :
    ‖matToCLM (Matrix.diagonal t)‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  have hsq : ‖matToCLM (Matrix.diagonal t) x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [matToCLM_apply, Matrix.mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ht i) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (matToCLM (Matrix.diagonal t) x), mul_nonneg hM (norm_nonneg x)]

/-- Every diagonal entry norm is bounded above by the operator norm of the diagonal matrix. -/
lemma norm_entry_le_opNorm_matToCLM_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℂ) (i : ι) :
    ‖t i‖ ≤ ‖matToCLM (Matrix.diagonal t)‖ := by
  let e := EuclideanSpace.basisFun ι ℂ i
  have h1 := (matToCLM (Matrix.diagonal t)).le_opNorm e
  have he_norm : ‖e‖ = 1 := (EuclideanSpace.basisFun ι ℂ).orthonormal.1 i
  have hact : matToCLM (Matrix.diagonal t) e = t i • e := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [matToCLM_apply, Matrix.mulVec_diagonal, e, EuclideanSpace.basisFun_apply]
    · simp [matToCLM_apply, Matrix.mulVec_diagonal, e, EuclideanSpace.basisFun_apply, hji]
  rw [hact, norm_smul, he_norm, mul_one, mul_one] at h1
  exact h1

/-- Product of `k` elements of an antitone nonnegative sequence on `Fin d` is maximized on
the first `k` indices `0, ..., k - 1`. -/
private lemma prod_subset_le_prod_head {d k : ℕ} (hkd : k ≤ d) {a : Fin d → ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (ha_anti : Antitone a) (S : QL.IndexSubset d k) :
    ∏ i ∈ S.1, a i ≤ ∏ j : Fin k, a (j.castLE hkd) := by
  rw [S.prod_eq_prod_increasingList a]
  have hle_pt : ∀ j : Fin k, a (S.increasingList j) ≤ a (j.castLE hkd) := fun j => by
    have hle : j.1 ≤ (S.increasingList j).1 := by
      have hind : ∀ (r : ℕ) (hr : r < k), r ≤ (S.increasingList ⟨r, hr⟩).1 := by
        intro r
        induction r with
        | zero => intro _; exact Nat.zero_le _
        | succ r ih =>
          intro hr
          have hlt : (S.increasingList ⟨r, by omega⟩).1 < (S.increasingList ⟨r + 1, hr⟩).1 :=
            Fin.lt_def.mp (S.increasingList.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))
          have hprev := ih (by omega)
          omega
      exact hind j.1 j.2
    exact ha_anti (Fin.le_def.mpr hle)
  have hprod_le : ∀ (t : Finset (Fin k)),
      ∏ j ∈ t, a (S.increasingList j) ≤ ∏ j ∈ t, a (j.castLE hkd) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      exact mul_le_mul (hle_pt x) ih
        (Finset.prod_nonneg fun j _ => ha_nn _) (ha_nn _)
  exact hprod_le Finset.univ

/-- **Exact Operator Norm of the `k`-th Compound Matrix:**
`‖matToCLM (QL.compound k A)‖ = ∏ j : Fin k, matrixSingularValue A j.1` for all `k ≤ d`. -/
theorem opNorm_matToCLM_compound {d k : ℕ} (hkd : k ≤ d) (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖matToCLM (QL.compound k A)‖ = ∏ j : Fin k, matrixSingularValue A j.1 := by
  have hAA : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH : (Aᴴ * A).IsHermitian := hAA.isHermitian
  have hμ_nn : ∀ i : Fin d, 0 ≤ hH.eigenvalues i := hH.posSemidef_iff_eigenvalues_nonneg.mp hAA
  obtain ⟨e, _, hlt, _⟩ := exists_equiv_singularValue_eq_sqrt_of_eigenbasis
    (matToCLM A) hH.eigenvectorBasis hH.eigenvalues hμ_nn
    (adjoint_comp_matToCLM_eigenvectorBasis A hH)
  have he_card : Fintype.card (Fin d) = d := Fintype.card_fin d
  let σ : Fin d → ℝ := fun j => matrixSingularValue A j.1
  have hσ_nn : ∀ j : Fin d, 0 ≤ σ j := fun j => matrixSingularValue_nonneg A j.1
  have hσ_anti : Antitone σ := fun a b hab => antitone_matrixSingularValue A hab
  let e' : Fin d ≃ Fin d := (finCongr he_card.symm).trans e
  have hσ_sq : ∀ j : Fin d, σ j ^ 2 = hH.eigenvalues (e' j) := fun j => by
    have h1 := hlt j.1 (by omega)
    change singularValue (matToCLM A) j.1 ^ 2 = _
    rw [h1, Real.sq_sqrt (hμ_nn _)]
    rfl
  let Pperm : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => if i = e' j then 1 else 0
  have hP_unit : Pperm ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Pperm, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e'.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show j ≠ i from Ne.symm hij]
    · intro r _ hr
      have hne : i ≠ e' r := fun h => hr (e'.injective (by simpa using h.symm))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  set U0 : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set U : Matrix (Fin d) (Fin d) ℂ := U0 * Pperm
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    mul_mem hH.eigenvectorUnitary.2 hP_unit
  let Uu : Matrix.unitaryGroup (Fin d) ℂ := ⟨U, hU_mem⟩
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun j => ((σ j ^ 2 : ℝ) : ℂ))
  have hspec_sorted : Aᴴ * A = U * D * star U := by
    have h1 : Aᴴ * A = U0 * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U0 := by
      simpa [U0, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have hP_diag : Pperm * D * star Pperm = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      ext i j
      simp only [Pperm, D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.of_apply, Function.comp_apply]
      rw [Finset.sum_eq_single (e'.symm j)]
      · rw [Finset.sum_eq_single (e'.symm j)]
        · by_cases hij : i = j
          · subst hij; simp [hσ_sq]
          · simp [hij]
        · intro r _ hr
          simp [hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr
        have hne : j ≠ e' r := fun h => hr (e'.injective (by simpa using h.symm))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    calc Aᴴ * A = U0 * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U0 := h1
      _ = U0 * (Pperm * D * star Pperm) * star U0 := by rw [hP_diag]
      _ = U * D * star U := by simp only [U, StarMul.star_mul, Matrix.mul_assoc]
  have hcomp_AA : (QL.compound k A)ᴴ * QL.compound k A =
      QL.compound k U * QL.compound k D * (QL.compound k U)ᴴ := by
    rw [← QL.compound_conjTranspose, ← QL.compound_mul, hspec_sorted,
      QL.compound_mul, QL.compound_mul, Matrix.star_eq_conjTranspose, QL.compound_conjTranspose]
  have hCU_mem : QL.compound k U ∈ Matrix.unitaryGroup (QL.IndexSubset d k) ℂ :=
    compound_mem_unitaryGroup Uu
  let CUu : Matrix.unitaryGroup (QL.IndexSubset d k) ℂ := ⟨QL.compound k U, hCU_mem⟩
  have hnorm_sq : ‖matToCLM (QL.compound k A)‖ ^ 2 = ‖matToCLM (QL.compound k D)‖ := by
    rw [← LibOp.norm_adjoint_comp_self (matToCLM (QL.compound k A)),
      ← matToCLM_conjTranspose, ← matToCLM_mul, hcomp_AA]
    have hsv0 := matrixSingularValue_unitary_mul_unitary CUu (QL.compound k D) (star CUu) 0
    simp only [matrixSingularValue_zero_eq_opNorm] at hsv0
    exact hsv0
  have hCD : QL.compound k D = Matrix.diagonal (fun S : QL.IndexSubset d k =>
      ((∏ i ∈ S.1, σ i ^ 2 : ℝ) : ℂ)) := by
    dsimp only [D]
    rw [QL.compound_diagonal]
    congr 1; ext S
    rw [Complex.ofReal_prod]
  have hnorm_CD : ‖matToCLM (QL.compound k D)‖ = (∏ j : Fin k, σ (j.castLE hkd)) ^ 2 := by
    rw [hCD]
    refine le_antisymm ?_ ?_
    · refine opNorm_matToCLM_diagonal_le _ (sq_nonneg _) fun S => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _),
        Finset.prod_pow]
      exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => hσ_nn i)
        (prod_subset_le_prod_head hkd hσ_nn hσ_anti S) 2
    · have h1 := norm_entry_le_opNorm_matToCLM_diagonal
        (fun S : QL.IndexSubset d k => ((∏ i ∈ S.1, σ i ^ 2 : ℝ) : ℂ)) (QL.head hkd)
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _)] at h1
      have hhead : ∏ i ∈ (QL.head hkd).1, σ i ^ 2 = (∏ j : Fin k, σ (j.castLE hkd)) ^ 2 := by
        rw [(QL.head hkd).prod_eq_prod_increasingList (fun i => σ i ^ 2), ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [QL.increasingList_head]
        rfl
      rwa [hhead] at h1
  have hprod_nn : 0 ≤ ∏ j : Fin k, matrixSingularValue A j.1 :=
    Finset.prod_nonneg fun j _ => matrixSingularValue_nonneg A j.1
  have hsq_eq : ‖matToCLM (QL.compound k A)‖ ^ 2 = (∏ j : Fin k, matrixSingularValue A j.1) ^ 2 := by
    rw [hnorm_sq, hnorm_CD]
    rfl
  nlinarith [norm_nonneg (matToCLM (QL.compound k A)), hprod_nn]

/-- **Horn's Multiplicative Weak Log-Majorization Inequality:**
For all `A, B : Matrix (Fin d) (Fin d) ℂ` and all `k ≤ d`,
`∏_{j < k} σ_j(A B) ≤ (∏_{j < k} σ_j(A)) * (∏_{j < k} σ_j(B))`. -/
theorem horn_prod_singularValue_mul_le {d k : ℕ} (hkd : k ≤ d)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    ∏ j : Fin k, matrixSingularValue (A * B) j.1 ≤
      (∏ j : Fin k, matrixSingularValue A j.1) * (∏ j : Fin k, matrixSingularValue B j.1) := by
  rw [← opNorm_matToCLM_compound hkd (A * B),
    ← opNorm_matToCLM_compound hkd A,
    ← opNorm_matToCLM_compound hkd B,
    QL.compound_mul, matToCLM_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- **Weak Log-Majorization Implies Weak `L_p` Majorization (`p > 0`):**
If `a, b : ℕ → ℝ` are nonnegative with `a` antitone and
`∏_{j < m} a_j ≤ ∏_{j < m} b_j` for all `m ≤ N`, then for every `p > 0`,
`∑_{j < N} a_j^p ≤ ∑_{j < N} b_j^p`. -/
theorem sum_rpow_le_of_log_submajorizes {a b : ℕ → ℝ} {N : ℕ} {p : ℝ} (hp : 0 < p)
    (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k) (ha_anti : Antitone a)
    (hlog : ∀ m ≤ N, ∏ j ∈ Finset.range m, a j ≤ ∏ j ∈ Finset.range m, b j) :
    ∑ j ∈ Finset.range N, a j ^ p ≤ ∑ j ∈ Finset.range N, b j ^ p := by
  classical
  let S : Finset ℕ := (Finset.range N).filter (fun j => 0 < a j)
  let r : ℕ := S.card
  have hrN : r ≤ N := (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)
  have hS_eq : S = Finset.range r := by
    have hdown : ∀ k < N, 0 < a k → ∀ j ≤ k, 0 < a j := fun k _ hk j hjk =>
      lt_of_lt_of_le hk (ha_anti hjk)
    ext k
    simp only [Finset.mem_range, S, Finset.mem_filter]
    by_cases hmem : k < N ∧ 0 < a k
    · refine ⟨fun _ => ?_, fun _ => hmem⟩
      have hsub : Finset.range (k + 1) ⊆ S := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hmem.1),
          hdown k hmem.1 hmem.2 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_range] at hcard
    · refine ⟨fun h => absurd h hmem, fun hkr => ?_⟩
      by_contra hnot
      have hsub : S ⊆ Finset.range k := fun j hj => by
        obtain ⟨hjN, hjpos⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_range] at hjN ⊢
        by_contra hkj
        exact hnot ⟨lt_of_le_of_lt (Nat.le_of_not_lt hkj) hjN, hdown j hjN hjpos k (Nat.le_of_not_lt hkj)⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      omega
  have ha_pos : ∀ j < r, 0 < a j := fun j hj => by
    have : j ∈ S := by rw [hS_eq]; exact Finset.mem_range.mpr hj
    exact (Finset.mem_filter.mp this).2
  have ha_zero : ∀ j, r ≤ j → j < N → a j = 0 := fun j hjr hjN => by
    have hnot : j ∉ S := by rw [hS_eq, Finset.mem_range]; omega
    have hle : a j ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, hpos⟩)
    exact le_antisymm hle (ha_nn j)
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hA0 : ∑ j ∈ Finset.range N, a j ^ p = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [ha_zero j (by omega) (Finset.mem_range.mp hj), Real.zero_rpow hp.ne']
    rw [hA0]
    exact Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hb_nn j) p
  · have hb_pos : ∀ j < r, 0 < b j := by
      have hprod_pos : 0 < ∏ j ∈ Finset.range r, b j :=
        lt_of_lt_of_le (Finset.prod_pos fun j hj => ha_pos j (Finset.mem_range.mp hj)) (hlog r hrN)
      intro j hj
      by_contra hle; push Not at hle
      have hb0 : b j = 0 := le_antisymm hle (hb_nn j)
      have hprod0 : ∏ i ∈ Finset.range r, b i = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hj) hb0
      linarith
    let c : ℝ := min (Real.log (a (r - 1)))
      ((Finset.range r).inf' (Finset.nonempty_range_iff.mpr hr_pos.ne') (fun j => Real.log (b j)))
    let a' : ℕ → ℝ := fun j => if j < r then Real.log (a j) else c
    let b' : ℕ → ℝ := fun j => if j < r then Real.log (b j) else c
    have ha'_ge : ∀ j, c ≤ a' j := fun j => by
      dsimp only [a']
      split_ifs with hj
      · exact (min_le_left _ _).trans (Real.log_le_log (ha_pos (r - 1) (by omega))
          (ha_anti (by omega)))
      · exact le_rfl
    have hb'_ge : ∀ j, c ≤ b' j := fun j => by
      dsimp only [b']
      split_ifs with hj
      · exact (min_le_right _ _).trans (Finset.inf'_le (fun j => Real.log (b j))
          (Finset.mem_range.mpr hj))
      · exact le_rfl
    have ha'_anti : Antitone a' := fun i j hij => by
      dsimp only [a']
      split_ifs with hj hi hi
      · exact Real.log_le_log (ha_pos j hj) (ha_anti hij)
      · omega
      · exact (min_le_left _ _).trans (Real.log_le_log (ha_pos (r - 1) (by omega))
          (ha_anti (by omega)))
      · exact le_rfl
    have hmaj : ∀ m ≤ r, ∑ j ∈ Finset.range m, a' j ≤ ∑ j ∈ Finset.range m, b' j := fun m hm => by
      have hA : ∑ j ∈ Finset.range m, a' j = Real.log (∏ j ∈ Finset.range m, a j) := by
        rw [Real.log_prod fun j hj => (ha_pos j (lt_of_lt_of_le (Finset.mem_range.mp hj) hm)).ne']
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [a', lt_of_lt_of_le (Finset.mem_range.mp hj) hm]
      have hB : ∑ j ∈ Finset.range m, b' j = Real.log (∏ j ∈ Finset.range m, b j) := by
        rw [Real.log_prod fun j hj => (hb_pos j (lt_of_lt_of_le (Finset.mem_range.mp hj) hm)).ne']
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [b', lt_of_lt_of_le (Finset.mem_range.mp hj) hm]
      rw [hA, hB]
      exact Real.log_le_log (Finset.prod_pos fun j hj =>
        ha_pos j (lt_of_lt_of_le (Finset.mem_range.mp hj) hm)) (hlog m (hm.trans hrN))
    have hconv : ConvexOn ℝ (Set.Ici c) (fun t => Real.exp (p * t)) := by
      refine ⟨convex_Ici c, fun x _ y _ u v hu hv huv => ?_⟩
      dsimp only
      have hlin : p * (u • x + v • y) = u • (p * x) + v • (p * y) := by
        simp only [smul_eq_mul]; ring
      rw [hlin]
      exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv
    have hmono : MonotoneOn (fun t => Real.exp (p * t)) (Set.Ici c) := fun x _ y _ hxy =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hp.le)
    have hkar := sum_comp_le_of_submajorizes_Ici hconv hmono ha'_ge hb'_ge ha'_anti hmaj
    have hLHS : ∑ j ∈ Finset.range N, a j ^ p = ∑ j ∈ Finset.range r, Real.exp (p * a' j) := by
      rw [← Finset.sum_range_add_sum_Ico _ hrN]
      have htail : ∑ j ∈ Finset.Ico r N, a j ^ p = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [ha_zero j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2, Real.zero_rpow hp.ne']
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : j < r := Finset.mem_range.mp hj
      simp only [a', ite_eq_left hjr, Real.rpow_def_of_pos (ha_pos j hjr), mul_comm p]
    have hRHS : ∑ j ∈ Finset.range r, Real.exp (p * b' j) ≤ ∑ j ∈ Finset.range N, b j ^ p := by
      have heq : ∑ j ∈ Finset.range r, Real.exp (p * b' j) = ∑ j ∈ Finset.range r, b j ^ p := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjr : j < r := Finset.mem_range.mp hj
        simp only [b', ite_eq_left hjr, Real.rpow_def_of_pos (hb_pos j hjr), mul_comm p]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrN)
        fun j _ _ => Real.rpow_nonneg (hb_nn j) p
    exact hLHS.le.trans (hkar.trans hRHS)

/-- **Weyl–Horn Multiplicative-to-Additive `L_p` Majorization (`p > 0`):**
`∑_{j < k} σ_j(A B)^p ≤ ∑_{j < k} (σ_j(A) σ_j(B))^p` for all `k ≤ d` and `p > 0`. -/
theorem weyl_horn_sum_rpow_singularValue_mul_le {d k : ℕ} (hkd : k ≤ d)
    {p : ℝ} (hp : 0 < p) (A B : Matrix (Fin d) (Fin d) ℂ) :
    ∑ j ∈ Finset.range k, matrixSingularValue (A * B) j ^ p ≤
      ∑ j ∈ Finset.range k, (matrixSingularValue A j * matrixSingularValue B j) ^ p := by
  refine sum_rpow_le_of_log_submajorizes hp
    (matrixSingularValue_nonneg (A * B))
    (fun j => mul_nonneg (matrixSingularValue_nonneg A j) (matrixSingularValue_nonneg B j))
    (antitone_matrixSingularValue (A * B)) fun m hm => ?_
  rw [Finset.prod_mul_distrib,
    ← Fin.prod_univ_eq_prod_range (fun j => matrixSingularValue (A * B) j),
    ← Fin.prod_univ_eq_prod_range (fun j => matrixSingularValue A j),
    ← Fin.prod_univ_eq_prod_range (fun j => matrixSingularValue B j)]
  exact horn_prod_singularValue_mul_le (hm.trans hkd) A B

/-- **Weyl–Horn Schatten `S_p` Product Bound (`p > 0`):**
`‖A B‖_{S_p}^p ≤ ∑_{j : Fin d} σ_j(A)^p σ_j(B)^p`. -/
theorem weyl_horn_schatten_mul_le {d : ℕ} {p : ℝ} (hp : 0 < p)
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    matrixSchattenNorm p (A * B) ^ p ≤
      ∑ j : Fin d, matrixSingularValue A j.1 ^ p * matrixSingularValue B j.1 ^ p := by
  have h := weyl_horn_sum_rpow_singularValue_mul_le (le_refl d) hp A B
  rw [matrixSchattenNorm_rpow_eq_sum hp (A * B)]
  have hcard : Fintype.card (Fin d) = d := Fintype.card_fin d
  rw [Fin.sum_univ_eq_sum_range (fun j => matrixSingularValue (A * B) j ^ p), hcard]
  refine h.trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => (matrixSingularValue A j * matrixSingularValue B j) ^ p)]
  refine Finset.sum_congr rfl fun j _ =>
    Real.mul_rpow (matrixSingularValue_nonneg A j.1) (matrixSingularValue_nonneg B j.1)

end HornWeakLogMajorization

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Horn's multiplicative weak log-majorization and Weyl–Horn `S_3`
product bound on non-commuting `2×2` matrices `A = !![2, 1; 0, 1]` and `B = !![1, 0; 2, 1]`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 2, 1]
    A * B ≠ B * A ∧
      (∏ j : Fin 2, matrixSingularValue (A * B) j.1 ≤
        (∏ j : Fin 2, matrixSingularValue A j.1) * (∏ j : Fin 2, matrixSingularValue B j.1)) ∧
      (matrixSchattenNorm 3 (A * B) ^ (3 : ℝ) ≤
        ∑ j : Fin 2, matrixSingularValue A j.1 ^ (3 : ℝ) * matrixSingularValue B j.1 ^ (3 : ℝ)) := by
  intro A B
  refine ⟨?_, horn_prod_singularValue_mul_le le_rfl A B,
    weyl_horn_schatten_mul_le (by norm_num) A B⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00

end MatrixInequalities.LibF
