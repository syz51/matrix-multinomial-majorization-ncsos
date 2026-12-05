import MatrixInequalities.MultinomialCore

/-!
# Complex Symmetric Binomial Operator & Simultaneous `2 × 2` Bloch Reduction

Provides raw complex matrix definitions (`symmBinomialOpC`, `weakMaj2`), exact `2 × 2`
eigenvalue characterization (`eigenvalues₀_2x2_of_center_rad`, `eigenvalues₀_2x2_unitary_conj`),
and simultaneous unitary Bloch-plane reduction (`exists_unitary_bloch_plane`) for arbitrary
`2 × 2` Hermitian matrix pairs.
-/

set_option autoImplicit false

open scoped Matrix BigOperators ComplexOrder

namespace MatrixInequalities

section MatrixOperatorsAndQubitSpectrum

lemma symmBinomialOpC_isHermitian {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (k : ℕ) :
    (symmBinomialOpC A B k).IsHermitian := by
  rw [Matrix.IsHermitian]
  unfold symmBinomialOpC
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, Matrix.conjTranspose_pow,
      hA.eq, hB.eq, add_comm]
    simp

lemma symmBinomialOpC_unitary_conj {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (A B : Matrix m m ℂ) (k : ℕ) :
    symmBinomialOpC (star (U : Matrix m m ℂ) * A * (U : Matrix m m ℂ))
        (star (U : Matrix m m ℂ) * B * (U : Matrix m m ℂ)) k =
      star (U : Matrix m m ℂ) * symmBinomialOpC A B k * (U : Matrix m m ℂ) := by
  set u : Matrix m m ℂ := (U : Matrix m m ℂ)
  have hUU : u * star u = 1 := Unitary.mul_star_self_of_mem U.2
  have hUsU : star u * u = 1 := Unitary.star_mul_self_of_mem U.2
  have hpow : ∀ (M : Matrix m m ℂ) (r : ℕ),
      (star u * M * u) ^ r = star u * M ^ r * u := by
    intro M r
    induction r with
    | zero => simp [hUsU]
    | succ r ih =>
      rw [pow_succ, pow_succ, ih]
      calc star u * M ^ r * u * (star u * M * u)
          = star u * M ^ r * (u * star u) * M * u := by simp only [Matrix.mul_assoc]
        _ = star u * (M ^ r * M) * u := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  unfold symmBinomialOpC
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : star u * A ^ p * u * (star u * B ^ (k - p) * u) =
      star u * (A ^ p * B ^ (k - p)) * u := by
    calc star u * A ^ p * u * (star u * B ^ (k - p) * u)
        = star u * A ^ p * (u * star u) * B ^ (k - p) * u := by simp only [Matrix.mul_assoc]
      _ = star u * (A ^ p * B ^ (k - p)) * u := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : star u * B ^ (k - p) * u * (star u * A ^ p * u) =
      star u * (B ^ (k - p) * A ^ p) * u := by
    calc star u * B ^ (k - p) * u * (star u * A ^ p * u)
        = star u * B ^ (k - p) * (u * star u) * A ^ p * u := by simp only [Matrix.mul_assoc]
      _ = star u * (B ^ (k - p) * A ^ p) * u := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    hpow A p, hpow B (k - p), h1, h2]

private lemma sum_eigenvalues_fin2 {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    (g : ℝ → ℝ) :
    ∑ i : Fin 2, g (hM.eigenvalues i) = g (hM.eigenvalues₀ 0) + g (hM.eigenvalues₀ 1) := by
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have h1 : ∑ i : Fin 2, g (hM.eigenvalues i) =
      ∑ r : Fin (Fintype.card (Fin 2)), g (hM.eigenvalues₀ r) := by
    refine Fintype.sum_equiv (Fintype.equivOfCardEq hcard).symm _ _ fun i => ?_
    simp only [Matrix.IsHermitian.eigenvalues]; rfl
  rw [h1]
  have h2 : ∑ r : Fin (Fintype.card (Fin 2)), g (hM.eigenvalues₀ r) =
      ∑ r : Fin 2, g (hM.eigenvalues₀ (r.cast hcard.symm)) :=
    (Fintype.sum_equiv (finCongr hcard) _ _ fun r => by simp only [finCongr_apply]; rfl).symm
  rw [h2, Fin.sum_univ_two]
  rfl

private lemma diagonal_const_fin2 (x : ℂ) :
    Matrix.diagonal (fun _ : Fin 2 => x) = x • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- Exact `2 × 2` eigenvalue determination from trace and traceless square:
if `M` is Hermitian with `Re tr(M) = 2 * center` and `(M - center • 1)² = radSq • 1` (`0 ≤ radSq`),
then `λ_0(M) = center + √radSq` and `λ_0(M) + λ_1(M) = 2 * center`. -/
lemma eigenvalues₀_2x2_of_center_rad {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    {center radSq : ℝ} (_hrad : 0 ≤ radSq)
    (htr : (M.trace).re = 2 * center)
    (hsq : (M - (center : ℂ) • 1) * (M - (center : ℂ) • 1) = (radSq : ℂ) • 1) :
    hM.eigenvalues₀ 0 = center + Real.sqrt radSq ∧
      hM.eigenvalues₀ 0 + hM.eigenvalues₀ 1 = 2 * center := by
  have hsum_ev : hM.eigenvalues₀ 0 + hM.eigenvalues₀ 1 = 2 * center := by
    have htr_ev := hM.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re htr_ev
    rw [Complex.re_sum] at hre
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at hre
    rw [sum_eigenvalues_fin2 hM (fun x => x)] at hre
    linarith
  have htr_sq : ((M - (center : ℂ) • 1) * (M - (center : ℂ) • 1)).trace.re =
      (hM.eigenvalues₀ 0 - center) ^ 2 + (hM.eigenvalues₀ 1 - center) ^ 2 := by
    set U := (hM.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
    have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
    have hUsU : star U * U = 1 := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
    have hspec : M = U * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
    have hsub : M - (center : ℂ) • 1 =
        U * Matrix.diagonal (fun i => ((hM.eigenvalues i - center : ℝ) : ℂ)) * star U := by
      have h1 : (center : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          U * Matrix.diagonal (fun _ : Fin 2 => (center : ℂ)) * star U := by
        rw [diagonal_const_fin2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      conv_lhs => rw [hspec, h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext a b; simp [Matrix.diagonal_apply]; split_ifs <;> simp
    have hsq_spec : (M - (center : ℂ) • 1) * (M - (center : ℂ) • 1) =
        U * Matrix.diagonal (fun i => (((hM.eigenvalues i - center) ^ 2 : ℝ) : ℂ)) * star U := by
      rw [hsub]
      calc U * Matrix.diagonal (fun i => ((hM.eigenvalues i - center : ℝ) : ℂ)) * star U *
            (U * Matrix.diagonal (fun i => ((hM.eigenvalues i - center : ℝ) : ℂ)) * star U)
          = U * (Matrix.diagonal (fun i => ((hM.eigenvalues i - center : ℝ) : ℂ)) * (star U * U) *
              Matrix.diagonal (fun i => ((hM.eigenvalues i - center : ℝ) : ℂ))) * star U := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hUsU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext a b; simp [Matrix.diagonal_apply, sq]
    rw [hsq_spec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUsU, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    have hre : (∑ i : Fin 2, ((((hM.eigenvalues i - center) ^ 2 : ℝ) : ℂ)).re) =
        ∑ i : Fin 2, (hM.eigenvalues i - center) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
    rw [hre]
    exact sum_eigenvalues_fin2 hM (fun x => (x - center) ^ 2)
  have htr_rhs : ((M - (center : ℂ) • 1) * (M - (center : ℂ) • 1)).trace.re = 2 * radSq := by
    rw [hsq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp [mul_comm]
  have hanti : hM.eigenvalues₀ 1 ≤ hM.eigenvalues₀ 0 := hM.eigenvalues₀_antitone (by decide)
  have hdiff_nn : 0 ≤ hM.eigenvalues₀ 0 - center := by linarith
  have hdiff_sq : (hM.eigenvalues₀ 0 - center) ^ 2 = radSq := by
    have h1 : hM.eigenvalues₀ 1 - center = -(hM.eigenvalues₀ 0 - center) := by linarith
    rw [h1] at htr_sq
    linarith
  have hdiff_eq : hM.eigenvalues₀ 0 - center = Real.sqrt radSq := by
    rw [← hdiff_sq, Real.sqrt_sq hdiff_nn]
  exact ⟨by linarith, hsum_ev⟩

/-- Unitary invariance of `eigenvalues₀` for `2 × 2` Hermitian matrices. -/
lemma eigenvalues₀_2x2_unitary_conj (U : Matrix.unitaryGroup (Fin 2) ℂ)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    (hUM : (star (U : Matrix (Fin 2) (Fin 2) ℂ) * M * (U : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian) :
    hUM.eigenvalues₀ 0 = hM.eigenvalues₀ 0 ∧ hUM.eigenvalues₀ 1 = hM.eigenvalues₀ 1 := by
  have hUU : (U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Unitary.mul_star_self_of_mem U.2
  have hUsU : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem U.2
  set c := (M.trace).re / 2
  set r := (hM.eigenvalues₀ 0 - hM.eigenvalues₀ 1) / 2
  have htr : (M.trace).re = 2 * c := by ring
  have htr_u : ((star (U : Matrix (Fin 2) (Fin 2) ℂ) * M * (U : Matrix (Fin 2) (Fin 2) ℂ)).trace).re =
      2 * c := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]; exact htr
  -- Since `M` is `2×2` Hermitian, `(M - c I)^2 = r^2 I`!
  have hsq_M : (M - (c : ℂ) • 1) * (M - (c : ℂ) • 1) = ((r ^ 2 : ℝ) : ℂ) • 1 := by
    have hsum : hM.eigenvalues₀ 0 + hM.eigenvalues₀ 1 = 2 * c := by
      have htr_ev := hM.trace_eq_sum_eigenvalues
      have hre := congrArg Complex.re htr_ev
      rw [Complex.re_sum] at hre
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at hre
      rw [sum_eigenvalues_fin2 hM (fun x => x)] at hre; linarith
    set V := (hM.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
    have hVV : V * star V = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
    have hVsV : star V * V = 1 := Unitary.star_mul_self_of_mem hM.eigenvectorUnitary.2
    have hspec : M = V * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star V := by
      simpa [V, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
    have hsub : M - (c : ℂ) • 1 =
        V * Matrix.diagonal (fun i => ((hM.eigenvalues i - c : ℝ) : ℂ)) * star V := by
      have h1 : (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          V * Matrix.diagonal (fun _ : Fin 2 => (c : ℂ)) * star V := by
        rw [diagonal_const_fin2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV]
      conv_lhs => rw [hspec, h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext a b; simp [Matrix.diagonal_apply]; split_ifs <;> simp
    rw [hsub]
    calc V * Matrix.diagonal (fun i => ((hM.eigenvalues i - c : ℝ) : ℂ)) * star V *
          (V * Matrix.diagonal (fun i => ((hM.eigenvalues i - c : ℝ) : ℂ)) * star V)
        = V * (Matrix.diagonal (fun i => ((hM.eigenvalues i - c : ℝ) : ℂ)) * (star V * V) *
            Matrix.diagonal (fun i => ((hM.eigenvalues i - c : ℝ) : ℂ))) * star V := by
          simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun _ : Fin 2 => ((r ^ 2 : ℝ) : ℂ)) * star V := by
          rw [hVsV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext a b; simp only [Matrix.diagonal_apply]
          split_ifs with hab
          · subst hab
            have hval : (hM.eigenvalues a - c) ^ 2 = r ^ 2 := by
              have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
              set idx : Fin (Fintype.card (Fin 2)) := (Fintype.equivOfCardEq hcard).symm a
              have ha_eq : hM.eigenvalues a = hM.eigenvalues₀ idx := by
                simp only [Matrix.IsHermitian.eigenvalues, idx]; rfl
              rw [ha_eq]
              have hcases : idx = 0 ∨ idx = 1 := by
                have hlt : idx.val < 2 := Nat.lt_of_lt_of_eq idx.isLt hcard
                rcases (by omega : idx.val = 0 ∨ idx.val = 1) with h0 | h1
                · left; exact Fin.ext h0
                · right; exact Fin.ext h1
              rcases hcases with h0 | h1
              · rw [h0]
                have hdiff : hM.eigenvalues₀ 0 - c = r := by dsimp only [r]; linarith [hsum]
                rw [hdiff]
              · rw [h1]
                have hdiff : hM.eigenvalues₀ 1 - c = -r := by dsimp only [r]; linarith [hsum]
                rw [hdiff, neg_sq]
            rw [← Complex.ofReal_mul, ← sq, hval]
          · rfl
      _ = ((r ^ 2 : ℝ) : ℂ) • 1 := by
          rw [diagonal_const_fin2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV]
  have hsq_u : (star (U : Matrix (Fin 2) (Fin 2) ℂ) * M * (U : Matrix (Fin 2) (Fin 2) ℂ) - (c : ℂ) • 1) *
      (star (U : Matrix (Fin 2) (Fin 2) ℂ) * M * (U : Matrix (Fin 2) (Fin 2) ℂ) - (c : ℂ) • 1) =
      ((r ^ 2 : ℝ) : ℂ) • 1 := by
    have hsub : star (U : Matrix (Fin 2) (Fin 2) ℂ) * M * (U : Matrix (Fin 2) (Fin 2) ℂ) - (c : ℂ) • 1 =
        star (U : Matrix (Fin 2) (Fin 2) ℂ) * (M - (c : ℂ) • 1) * (U : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUsU]
    rw [hsub]
    calc star (U : Matrix (Fin 2) (Fin 2) ℂ) * (M - (c : ℂ) • 1) * (U : Matrix (Fin 2) (Fin 2) ℂ) *
          (star (U : Matrix (Fin 2) (Fin 2) ℂ) * (M - (c : ℂ) • 1) * (U : Matrix (Fin 2) (Fin 2) ℂ))
        = star (U : Matrix (Fin 2) (Fin 2) ℂ) * (M - (c : ℂ) • 1) *
          ((U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ)) *
          (M - (c : ℂ) • 1) * (U : Matrix (Fin 2) (Fin 2) ℂ) := by simp only [Matrix.mul_assoc]
      _ = star (U : Matrix (Fin 2) (Fin 2) ℂ) * ((M - (c : ℂ) • 1) * (M - (c : ℂ) • 1)) *
          (U : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((r ^ 2 : ℝ) : ℂ) • 1 := by
          rw [hsq_M, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUsU]
  have h1 := eigenvalues₀_2x2_of_center_rad hM (sq_nonneg r) htr hsq_M
  have h2 := eigenvalues₀_2x2_of_center_rad hUM (sq_nonneg r) htr_u hsq_u
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.1, h1.2, h2.1, h2.2]⟩

private lemma polar_pair_identities (x y : ℝ) :
    let β := Real.sqrt (x ^ 2 + y ^ 2)
    let c := if β = 0 then (1 : ℝ) else x / β
    let s := if β = 0 then (0 : ℝ) else y / β
    0 ≤ β ∧ c ^ 2 + s ^ 2 = 1 ∧ β * c = x ∧ β * s = y := by
  intro β c s
  refine ⟨Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · dsimp only [c, s]; split_ifs with hβ0
    · norm_num
    · have hβ2 : β ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hβ0]; linarith
  · dsimp only [c]; split_ifs with hβ0
    · have hsq0 : x ^ 2 + y ^ 2 = 0 := by
        have h1 := Real.sq_sqrt (show 0 ≤ x ^ 2 + y ^ 2 by positivity)
        change β ^ 2 = x ^ 2 + y ^ 2 at h1; rw [hβ0] at h1; linarith
      have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      rw [hβ0, hx0]; ring
    · field_simp [hβ0]
  · dsimp only [s]; split_ifs with hβ0
    · have hsq0 : x ^ 2 + y ^ 2 = 0 := by
        have h1 := Real.sq_sqrt (show 0 ≤ x ^ 2 + y ^ 2 by positivity)
        change β ^ 2 = x ^ 2 + y ^ 2 at h1; rw [hβ0] at h1; linarith
      have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      rw [hβ0, hy0]; ring
    · field_simp [hβ0]

/-- **Simultaneous Unitary Bloch-Plane Reduction for Arbitrary `2 × 2` Hermitian Pairs:**
For ANY Hermitian `A, B : Matrix (Fin 2) (Fin 2) ℂ`, there exist a unitary `U` and reals
`cA, cB, α, β, cosθ, sinθ` with `0 ≤ α`, `0 ≤ β`, `cosθ² + sinθ² = 1` such that
`Uᴴ A U = diag(cA + α, cA - α)` and
`Uᴴ B U = !![cB + β cosθ, β sinθ; β sinθ, cB - β cosθ]`. -/
theorem exists_unitary_bloch_plane {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (U : Matrix.unitaryGroup (Fin 2) ℂ) (cA cB α β cosθ sinθ : ℝ),
      0 ≤ α ∧ 0 ≤ β ∧ cosθ ^ 2 + sinθ ^ 2 = 1 ∧
      star (U : Matrix (Fin 2) (Fin 2) ℂ) * A * (U : Matrix (Fin 2) (Fin 2) ℂ) =
        !![(cA + α : ℂ), 0; 0, (cA - α : ℂ)] ∧
      star (U : Matrix (Fin 2) (Fin 2) ℂ) * B * (U : Matrix (Fin 2) (Fin 2) ℂ) =
        !![(cB + β * cosθ : ℂ), (β * sinθ : ℂ); (β * sinθ : ℂ), (cB - β * cosθ : ℂ)] := by
  -- Step 1: Diagonalize `A` by `U0 = hA.eigenvectorUnitary`, sorting the two eigenvalues if needed
  set U0 := (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  have hU0_spec : star U0 * A * U0 = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    have h1 : A = U0 * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U0 := by
      simpa [U0, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
    conv_lhs => rw [h1]
    calc star U0 * (U0 * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U0) * U0
        = (star U0 * U0) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (star U0 * U0) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
          rw [Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, Matrix.one_mul, Matrix.mul_one]
  -- Swap matrix if `hA.eigenvalues 0 < hA.eigenvalues 1`
  let Pswap : Matrix (Fin 2) (Fin 2) ℂ :=
    if hA.eigenvalues 0 < hA.eigenvalues 1 then !![0, 1; 1, 0] else 1
  have hPswap_mem : Pswap ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    dsimp only [Pswap]; split_ifs
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply]
    · simp
  let U1 : Matrix.unitaryGroup (Fin 2) ℂ := hA.eigenvectorUnitary * ⟨Pswap, hPswap_mem⟩
  set l0 : ℝ := max (hA.eigenvalues 0) (hA.eigenvalues 1)
  set l1 : ℝ := min (hA.eigenvalues 0) (hA.eigenvalues 1)
  have hA1 : star (U1 : Matrix (Fin 2) (Fin 2) ℂ) * A * (U1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(l0 : ℂ), 0; 0, (l1 : ℂ)] := by
    have hU1_eq : (U1 : Matrix (Fin 2) (Fin 2) ℂ) = U0 * Pswap := rfl
    rw [hU1_eq, StarMul.star_mul]
    calc star Pswap * star U0 * A * (U0 * Pswap)
        = star Pswap * (star U0 * A * U0) * Pswap := by simp only [Matrix.mul_assoc]
      _ = star Pswap * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Pswap := by rw [hU0_spec]
      _ = !![(l0 : ℂ), 0; 0, (l1 : ℂ)] := by
          dsimp only [Pswap, l0, l1]
          split_ifs with hlt
          · rw [max_eq_right hlt.le, min_eq_left hlt.le]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
                Matrix.diagonal_apply, Fin.sum_univ_two]
          · rw [max_eq_left (not_lt.mp hlt), min_eq_right (not_lt.mp hlt)]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp
  -- Step 2: Phase-rotate off-diagonal of `B1 = U1ᴴ B U1` to real nonnegative
  let B1 : Matrix (Fin 2) (Fin 2) ℂ :=
    star (U1 : Matrix (Fin 2) (Fin 2) ℂ) * B * (U1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hB1_h : B1.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp only [B1]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hB.eq, Matrix.mul_assoc]
  let z : ℂ := B1 0 1
  let ph : ℂ := if z = 0 then 1 else star z / (‖z‖ : ℂ)
  have hph_unit : star ph * ph = 1 := by
    dsimp only [ph]; split_ifs with hz
    · simp
    · have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hmul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
      calc z / (‖z‖ : ℂ) * ((starRingEnd ℂ) z / (‖z‖ : ℂ))
          = (z * star z) / ((‖z‖ : ℂ) * (‖z‖ : ℂ)) := by rw [Complex.star_def]; ring
        _ = ((‖z‖ ^ 2 : ℝ) : ℂ) / ((‖z‖ : ℂ) * (‖z‖ : ℂ)) := by rw [hmul]
        _ = 1 := by push_cast; field_simp [hnorm_ne]
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, ph]
  have hD_mem : D ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hph' : ph * (starRingEnd ℂ) ph = 1 := by rw [← Complex.star_def, mul_comm]; exact hph_unit
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, hph']
  let U : Matrix.unitaryGroup (Fin 2) ℂ := U1 * ⟨D, hD_mem⟩
  let cA : ℝ := (l0 + l1) / 2
  let α : ℝ := (l0 - l1) / 2
  let b00 : ℝ := (B1 0 0).re
  let b11 : ℝ := (B1 1 1).re
  let cB : ℝ := (b00 + b11) / 2
  let dB : ℝ := (b00 - b11) / 2
  let eB : ℝ := ‖z‖
  let β : ℝ := Real.sqrt (dB ^ 2 + eB ^ 2)
  let cosθ : ℝ := if β = 0 then 1 else dB / β
  let sinθ : ℝ := if β = 0 then 0 else eB / β
  have hα : 0 ≤ α := by dsimp only [α, l0, l1]; linarith [min_le_max (a := hA.eigenvalues 0) (b := hA.eigenvalues 1)]
  have hpol := polar_pair_identities dB eB
  have hβ : 0 ≤ β := hpol.1
  have hcs : cosθ ^ 2 + sinθ ^ 2 = 1 := hpol.2.1
  have hβcos : β * cosθ = dB := hpol.2.2.1
  have hβsin : β * sinθ = eB := hpol.2.2.2
  have hb00_eq : B1 0 0 = (b00 : ℂ) := by
    have him : (B1 0 0).im = 0 := by
      have := congrFun (congrFun hB1_h.eq 0) 0
      exact Complex.conj_eq_iff_im.mp (by simpa [Matrix.conjTranspose_apply] using this)
    exact Complex.ext rfl (by simp [him])
  have hb11_eq : B1 1 1 = (b11 : ℂ) := by
    have him : (B1 1 1).im = 0 := by
      have := congrFun (congrFun hB1_h.eq 1) 1
      exact Complex.conj_eq_iff_im.mp (by simpa [Matrix.conjTranspose_apply] using this)
    exact Complex.ext rfl (by simp [him])
  have hb10_eq : B1 1 0 = star z := by
    have := congrFun (congrFun hB1_h.eq 1) 0
    simpa [z, Matrix.conjTranspose_apply] using this.symm
  have hzph : z * ph = (eB : ℂ) := by
    dsimp only [ph, eB]; split_ifs with hz
    · simp [hz]
    · have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hmul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [mul_div_assoc', hmul]; push_cast; field_simp [hnorm_ne]
  have hszph : (starRingEnd ℂ) ph * (starRingEnd ℂ) z = (eB : ℂ) := by
    have h1 := congrArg (starRingEnd ℂ) hzph
    rw [map_mul, Complex.conj_ofReal, mul_comm] at h1
    exact h1
  refine ⟨U, cA, cB, α, β, cosθ, sinθ, hα, hβ, hcs, ?_, ?_⟩
  · have hU_eq : (U : Matrix (Fin 2) (Fin 2) ℂ) = (U1 : Matrix (Fin 2) (Fin 2) ℂ) * D := rfl
    rw [hU_eq, StarMul.star_mul]
    calc star D * star (U1 : Matrix (Fin 2) (Fin 2) ℂ) * A * ((U1 : Matrix (Fin 2) (Fin 2) ℂ) * D)
        = star D * (star (U1 : Matrix (Fin 2) (Fin 2) ℂ) * A * (U1 : Matrix (Fin 2) (Fin 2) ℂ)) * D := by
          simp only [Matrix.mul_assoc]
      _ = star D * !![(l0 : ℂ), 0; 0, (l1 : ℂ)] * D := by rw [hA1]
      _ = !![(cA + α : ℂ), 0; 0, (cA - α : ℂ)] := by
          have hph' : (starRingEnd ℂ) ph * ph = 1 := by simpa only [Complex.star_def] using hph_unit
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [D, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
              Fin.sum_univ_two]
          · dsimp only [cA, α]; push_cast; ring
          · rw [show (starRingEnd ℂ) ph * (l1 : ℂ) * ph = (l1 : ℂ) * ((starRingEnd ℂ) ph * ph) by ring,
              hph', mul_one]
            dsimp only [cA, α]; push_cast; ring
  · have hU_eq : (U : Matrix (Fin 2) (Fin 2) ℂ) = (U1 : Matrix (Fin 2) (Fin 2) ℂ) * D := rfl
    rw [hU_eq, StarMul.star_mul]
    calc star D * star (U1 : Matrix (Fin 2) (Fin 2) ℂ) * B * ((U1 : Matrix (Fin 2) (Fin 2) ℂ) * D)
        = star D * B1 * D := by simp only [B1, Matrix.mul_assoc]
      _ = !![(cB + β * cosθ : ℂ), (β * sinθ : ℂ); (β * sinθ : ℂ), (cB - β * cosθ : ℂ)] := by
          have hph' : (starRingEnd ℂ) ph * ph = 1 := by simpa only [Complex.star_def] using hph_unit
          have hβcosC : (β : ℂ) * (cosθ : ℂ) = (dB : ℂ) := by exact_mod_cast hβcos
          have hβsinC : (β : ℂ) * (sinθ : ℂ) = (eB : ℂ) := by exact_mod_cast hβsin
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [D, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
              Fin.sum_univ_two, hb00_eq, hb11_eq, hb10_eq, hβcosC, hβsinC]
          · dsimp only [cB, dB]; push_cast; ring
          · exact hzph
          · exact hszph
          · rw [show (starRingEnd ℂ) ph * (b11 : ℂ) * ph = (b11 : ℂ) * ((starRingEnd ℂ) ph * ph) by ring,
              hph', mul_one]
            dsimp only [cB, dB]; push_cast; ring

end MatrixOperatorsAndQubitSpectrum

/-! ## Concrete Non-Vacuity Witness -/

example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    (symmBinomialOpC A B 2).IsHermitian := by
  intro A B
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply]
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.conjTranspose_apply]
  exact symmBinomialOpC_isHermitian hA hB 2

end MatrixInequalities
