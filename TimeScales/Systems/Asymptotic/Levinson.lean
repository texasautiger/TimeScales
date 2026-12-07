/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Asymptotic.Dichotomy

/-!
# Levinson's perturbation lemma (Bohner & Peterson, §5.4, second part)

## Main definitions

* `TimeScale.Systems.sExp T p t s`: the scalar exponential `e_p(t, s)` for `p : ℝ → 𝕂` (the `1 × 1` case of
  the matrix exponential).
* `TimeScale.Systems.levW T lam t₀ i j`: the functions `w_ij = e_{λ_j ⊖ λ_i}(·, t₀)` of (5.58).
* `TimeScale.Systems.LevinsonDichotomy`, `TimeScale.Systems.GrowthCondition`: the dichotomy condition (5.61) and the
  growth condition (5.60) (Remark 5.78).

## Main statements

* `TimeScale.Systems.mExp_diagonal`: the matrix exponential of a diagonal matrix function.
* Exercise 5.75: `TimeScale.Systems.mExp_levLam`.
* Remark 5.77: `TimeScale.Systems.levinson_column`.
* Theorem 5.76 (Levinson's perturbation lemma): `TimeScale.Systems.levinson`.
-/

@[expose] public section
open Set Filter Topology MeasureTheory Matrix

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n]
variable {T : TimeScale}

/-! ### Scalar exponentials -/

section Scalar

variable {p : ℝ → 𝕂}

/-- A scalar function as a `1 × 1` matrix function. -/
def unitMat (p : ℝ → 𝕂) (t : ℝ) : Matrix Unit Unit 𝕂 := Matrix.of fun _ _ ↦ p t

/-- The exponential function `e_p(t, s)` of a regressive `p : ℝ → 𝕂`, as the `1 × 1` matrix
exponential. -/
noncomputable def sExp (T : TimeScale) (p : ℝ → 𝕂) (t s : ℝ) : 𝕂 :=
  mExp T (unitMat p) t s () ()

theorem _root_.TimeScale.IsRegressive.isMRegressive_unitMat (hp : T.IsRegressive p) :
    IsMRegressive T (unitMat p) where
  rdContinuous := hp.rdContinuous.comp_continuous (h := fun c : 𝕂 ↦ Matrix.of fun _ _ ↦ c)
    (continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_id)
  isUnit t ht := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique, isUnit_iff_ne_zero]
    simpa [unitMat] using hp.regressive t ht

theorem hasDeltaDerivAt_sExp (hp : T.IsRegressive p) {s t : ℝ} (hs : s ∈ T)
    (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (fun r ↦ sExp T p r s) (p t * sExp T p t s) t := by
  have h := hasMDerivAt_mExp hp.isMRegressive_unitMat hs ht () ()
  simpa [Matrix.mul_apply, unitMat, sExp] using h

theorem sExp_self (hp : T.IsRegressive p) {s : ℝ} (hs : s ∈ T) : sExp T p s s = 1 := by
  simp [sExp, mExp_self hp.isMRegressive_unitMat hs]

theorem sExp_mul_sExp (hp : T.IsRegressive p) {r s t : ℝ} (hr : r ∈ T) (hs : s ∈ T)
    (ht : t ∈ T) : sExp T p t s * sExp T p s r = sExp T p t r := by
  have h := congrFun (congrFun (mExp_mul_mExp hp.isMRegressive_unitMat hr hs ht) ()) ()
  simpa [Matrix.mul_apply, sExp] using h

theorem sExp_ne_zero (hp : T.IsRegressive p) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    sExp T p t s ≠ 0 := by
  intro h
  have h1 := sExp_mul_sExp hp ht hs ht
  rw [h, zero_mul, sExp_self hp ht] at h1
  exact zero_ne_one h1

theorem sExp_inv (hp : T.IsRegressive p) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    sExp T p s t = (sExp T p t s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [sExp_mul_sExp hp hs ht hs, sExp_self hp hs])

theorem sExp_sigma (hp : T.IsRegressive p) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    sExp T p (T.σ t) s = (1 + T.μ t • p t) * sExp T p t s := by
  have h := congrFun (congrFun (mExp_sigma hp.isMRegressive_unitMat hs ht) ()) ()
  simpa [Matrix.mul_apply, sExp, unitMat, Matrix.one_apply] using h

end Scalar

/-! ### Diagonal matrix exponentials -/

section Diagonal

/-- `e_A` only depends on `A` on `T`. -/
theorem mExp_congr {A B : ℝ → Matrix n n 𝕂} (hA : IsMRegressive T A) (hB : IsMRegressive T B)
    (h : ∀ t ∈ T, A t = B t) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    mExp T A t s = mExp T B t s := by
  refine (eq_mExp hA (Y := fun r ↦ mExp T B r s) (fun r hr ↦ ?_) hs (mExp_self hB hs) t ht).symm
  rw [h r (T.kappa_subset hr)]
  exact isMSolution_mExp hB hs r hr

theorem isMRegressive_diagonal {d : n → ℝ → 𝕂} (hd : ∀ k, T.IsRegressive (d k)) :
    IsMRegressive T (fun r ↦ diagonal fun k ↦ d k r) where
  rdContinuous := by
    rw [isRdContinuous_matrix_iff]
    intro i j
    by_cases h : i = j
    · subst h
      simpa using (hd i).rdContinuous
    · simpa [diagonal_apply_ne _ h] using isRdContinuous_const T (0 : 𝕂)
  isUnit t ht := by
    have : 1 + T.μ t • diagonal (fun k ↦ d k t) = diagonal fun k ↦ 1 + T.μ t • d k t := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [diagonal_apply_ne _ h, one_apply_ne h]
    rw [this, Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hd k).regressive t ht

/-- The matrix exponential of a diagonal matrix function is the diagonal matrix of the scalar
exponentials. -/
theorem mExp_diagonal {d : n → ℝ → 𝕂} (hd : ∀ k, T.IsRegressive (d k)) {s t : ℝ} (hs : s ∈ T)
    (ht : t ∈ T) :
    mExp T (fun r ↦ diagonal fun k ↦ d k r) t s = diagonal fun k ↦ sExp T (d k) t s := by
  refine (eq_mExp (isMRegressive_diagonal hd) (Y := fun r ↦ diagonal fun k ↦ sExp T (d k) r s)
    (fun r hr i j ↦ ?_) hs ?_ t ht).symm
  · rw [diagonal_mul_diagonal]
    by_cases h : i = j
    · subst h
      simpa using hasDeltaDerivAt_sExp (hd i) hs hr
    · simpa [diagonal_apply_ne _ h] using hasDeltaDerivAt_const T (0 : 𝕂) r
  · ext i j
    by_cases h : i = j
    · subst h; simp [sExp_self (hd i) hs]
    · simp [diagonal_apply_ne _ h, one_apply_ne h]

omit [DecidableEq n] in
/-- `‖M v‖ ≤ (∑ⱼ ∑ₖ |M_jk|) ‖v‖` for the sup norm. -/
theorem norm_mulVec_le_sum (M : Matrix n n 𝕂) (v : n → 𝕂) :
    ‖M *ᵥ v‖ ≤ (∑ j, ∑ k, ‖M j k‖) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  calc ‖(M *ᵥ v) j‖ = ‖∑ k, M j k * v k‖ := rfl
    _ ≤ ∑ k, ‖M j k‖ * ‖v‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) (norm_nonneg _))
    _ = (∑ k, ‖M j k‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ j, ∑ k, ‖M j k‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j ↦ ∑ k, ‖M j k‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)) (norm_nonneg _)

/-- `‖diag(d) v‖ ≤ C ‖v‖` when `|d_k| ≤ C`. -/
theorem norm_diagonal_mulVec_le {d : n → 𝕂} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ k, ‖d k‖ ≤ C)
    (v : n → 𝕂) : ‖diagonal d *ᵥ v‖ ≤ C * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
  rw [mulVec_diagonal, norm_mul]
  exact mul_le_mul (hd k) (norm_le_pi_norm v k) (norm_nonneg _) hC

end Diagonal

/-! ### Exercise 5.75 -/

section Levinson

variable {lam : n → ℝ → 𝕂} {t₀ : ℝ}

/-- The coefficient matrix `Λ_i = diag{λ_1 ⊖ λ_i, …, λ_n ⊖ λ_i}` of (5.63). -/
noncomputable def levLam (T : TimeScale) (lam : n → ℝ → 𝕂) (i : n) (t : ℝ) : Matrix n n 𝕂 :=
  diagonal fun j ↦ T.circleSub (lam j) (lam i) t

/-- The functions `w_ij = e_{λ_j ⊖ λ_i}(·, t₀)` of (5.58). -/
noncomputable def levW (T : TimeScale) (lam : n → ℝ → 𝕂) (t₀ : ℝ) (i j : n) (t : ℝ) : 𝕂 :=
  sExp T (T.circleSub (lam j) (lam i)) t t₀

theorem isMRegressive_levLam (hlam : ∀ k, T.IsRegressive (lam k)) (i : n) :
    IsMRegressive T (levLam T lam i) :=
  isMRegressive_diagonal fun j ↦ (hlam j).circleSub (hlam i)

omit [Fintype n] in
/-- **Exercise 5.75.** `Λ_i = (Λ - λ_i I) / (1 + μ λ_i)`, and `W_i = e_{Λ_i}(·, t₀)` is
`diag{w_i1, …, w_in}`. -/
theorem levLam_eq (hlam : ∀ k, T.IsRegressive (lam k)) (i : n) {t : ℝ} (ht : t ∈ T) :
    levLam T lam i t = (1 + T.μ t • lam i t)⁻¹ • (diagonal (fun k ↦ lam k t) - lam i t • 1) := by
  ext j k
  by_cases h : j = k
  · subst h
    simp [levLam, T.circleSub_apply _ _ ((hlam i).one_add_mu_smul_ne_zero ht), div_eq_inv_mul]
  · simp [levLam, diagonal_apply_ne _ h, one_apply_ne h]

theorem mExp_levLam (hlam : ∀ k, T.IsRegressive (lam k)) (i : n) {s t : ℝ} (hs : s ∈ T)
    (ht : t ∈ T) :
    mExp T (levLam T lam i) t s = diagonal fun j ↦ sExp T (T.circleSub (lam j) (lam i)) t s :=
  mExp_diagonal (fun j ↦ (hlam j).circleSub (hlam i)) hs ht

omit [Fintype n] [DecidableEq n] in
theorem levW_self (hlam : ∀ k, T.IsRegressive (lam k)) (ht₀ : t₀ ∈ T) (i : n) {t : ℝ}
    (ht : t ∈ T) : levW T lam t₀ i i t = 1 := by
  have h0 : ∀ τ ∈ T, unitMat (T.circleSub (lam i) (lam i)) τ = (0 : ℝ → Matrix Unit Unit 𝕂) τ :=
    fun τ hτ ↦ by
      ext
      simp [unitMat, T.circleSub_apply _ _ ((hlam i).one_add_mu_smul_ne_zero hτ)]
  rw [levW, sExp, mExp_congr ((hlam i).circleSub (hlam i)).isMRegressive_unitMat
    isMRegressive_zero h0 ht₀ ht, mExp_zero ht₀ t ht, one_apply_eq]

/-! ### Levinson's perturbation lemma -/

/-- Case (a) of the dichotomy condition (5.61) for the pair `(i, j)`:
`w_ij(t) → 0` and `|w_ij(s) / w_ij(t)| ≥ m` for `t₀ ≤ s ≤ t`. -/
def LevCaseA (T : TimeScale) (lam : n → ℝ → 𝕂) (t₀ m : ℝ) (i j : n) : Prop :=
  Tendsto (levW T lam t₀ i j) (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 0) ∧
    ∀ s ∈ T, ∀ t ∈ T, t₀ ≤ s → s ≤ t → m ≤ ‖levW T lam t₀ i j s / levW T lam t₀ i j t‖

/-- Case (b) of the dichotomy condition (5.61) for the pair `(i, j)`:
`|w_ij(s) / w_ij(t)| ≤ K` for `t₀ ≤ s ≤ t`. -/
def LevCaseB (T : TimeScale) (lam : n → ℝ → 𝕂) (t₀ K : ℝ) (i j : n) : Prop :=
  ∀ s ∈ T, ∀ t ∈ T, t₀ ≤ s → s ≤ t → ‖levW T lam t₀ i j s / levW T lam t₀ i j t‖ ≤ K

/-- **Remark 5.78.** `Λ = diag{λ_1, …, λ_n}` satisfies the dichotomy condition (5.61). -/
def LevinsonDichotomy (T : TimeScale) (lam : n → ℝ → 𝕂) (t₀ : ℝ) : Prop :=
  ∃ K m : ℝ, 0 < m ∧ ∀ i j, i ≠ j → LevCaseA T lam t₀ m i j ∨ LevCaseB T lam t₀ K i j

/-- **Remark 5.78.** `R` satisfies the growth condition (5.60) with respect to
`Λ = diag{λ_1, …, λ_n}` (stated entrywise, which is equivalent for any matrix norm). -/
def GrowthCondition (T : TimeScale) (lam : n → ℝ → 𝕂) (R : ℝ → Matrix n n 𝕂) (t₀ : ℝ) :
    Prop :=
  ∀ i j k, IntegrableOn (fun τ ↦ ‖R τ j k / (1 + T.μ τ • lam i τ)‖) (Ici t₀) T.deltaMeasure

/-- **Remark 5.77.** The `i`-th column of Theorem 5.76: under the `i`-th parts of (5.60) and
(5.61), `x^Δ = [Λ(t) + R(t)] x` has a solution `x_i = e_{λ_i}(·, t₀) v_i` for large `t`, with
`v_i(t) → u_i` (the `i`-th unit vector). -/
theorem levinson_column (hlam : ∀ k, T.IsRegressive (lam k)) {R : ℝ → Matrix n n 𝕂}
    (hR : T.IsRdContinuous R) (ht₀ : t₀ ∈ T) (hT : ¬BddAbove (T : Set ℝ)) (i : n)
    (hRi : ∀ j k, IntegrableOn (fun τ ↦ ‖R τ j k / (1 + T.μ τ • lam i τ)‖) (Ici t₀)
      T.deltaMeasure)
    {K m : ℝ} (hm : 0 < m)
    (hdich : ∀ j, i ≠ j → LevCaseA T lam t₀ m i j ∨ LevCaseB T lam t₀ K i j) :
    ∃ v : ℝ → n → 𝕂,
      (∀ᶠ t in atTop ⊓ 𝓟 (T : Set ℝ), T.HasDeltaDerivAt (fun r ↦ sExp T (lam i) r t₀ • v r)
        ((diagonal (fun k ↦ lam k t) + R t) *ᵥ (sExp T (lam i) t t₀ • v t)) t) ∧
      Tendsto v (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 (Pi.single i 1)) := by
  classical
  set A := levLam T lam i with hAdef
  have hA := isMRegressive_levLam hlam i
  set c : ℝ → 𝕂 := fun τ ↦ 1 + T.μ τ • lam i τ with hcdef
  have hc : ∀ τ ∈ T, c τ ≠ 0 := fun τ hτ ↦ (hlam i).one_add_mu_smul_ne_zero hτ
  have hcinv : T.IsRdContinuous (fun τ ↦ (c τ)⁻¹) :=
    ((isRdContinuous_const T 1).add
      (T.isRdContinuous_mu.smul (hlam i).circleMinus.rdContinuous)).congr
      fun τ hτ ↦ T.one_add_mu_smul_circleMinus _ (hc τ hτ)
  set R' : ℝ → Matrix n n 𝕂 := fun τ ↦ (c τ)⁻¹ • R τ with hR'def
  have hR' : T.IsRdContinuous R' := hcinv.smul hR
  set f : ℝ → (n → 𝕂) → n → 𝕂 := fun τ x ↦ R' τ *ᵥ x with hfdef
  set γ : ℝ → ℝ := fun τ ↦ ∑ j, ∑ k, ‖R τ j k / c τ‖ with hγdef
  set p : n → 𝕂 := fun j ↦ if i ≠ j ∧ LevCaseA T lam t₀ m i j then 1 else 0 with hpdef
  have hp1 : ∀ j, i ≠ j ∧ LevCaseA T lam t₀ m i j → p j = 1 := fun j hp ↦ by
    simp only [hpdef]
    split_ifs
    rfl
  have hp0 : ∀ j, ¬(i ≠ j ∧ LevCaseA T lam t₀ m i j) → p j = 0 := fun j hp ↦ by
    simp only [hpdef]
    split_ifs
    rfl
  set P₁ : Matrix n n 𝕂 := diagonal p with hP₁
  set K' := max (max K m⁻¹) 1 with hK'def
  have hK' : 0 ≤ K' := zero_le_one.trans (le_max_right _ _)
  have hW : ∀ t ∈ T, mExp T A t t₀ = diagonal fun j ↦ levW T lam t₀ i j t :=
    fun t ht ↦ mExp_levLam hlam i ht₀ ht
  have hWinv : ∀ s ∈ T, mExp T A t₀ s = diagonal fun j ↦ (levW T lam t₀ i j s)⁻¹ :=
    fun s hs ↦ by
      rw [mExp_levLam hlam i hs ht₀]
      congr 1
      funext j
      exact sExp_inv ((hlam j).circleSub (hlam i)) ht₀ hs
  have hP₂ : (1 : Matrix n n 𝕂) - P₁ = diagonal fun j ↦ 1 - p j := by
    rw [hP₁, ← diagonal_one, diagonal_sub]
  have hD : IsDichotomy T A P₁ (1 - P₁) t₀ K' := by
    refine ⟨add_sub_cancel _ _, hK', fun s hs t ht h₀s hst v ↦ ?_, fun s hs t ht h₀t hts v ↦ ?_⟩
    · rw [hW t ht, hWinv s hs, hP₁, diagonal_mul_diagonal, diagonal_mul_diagonal]
      refine norm_diagonal_mulVec_le hK' (fun j ↦ ?_) v
      by_cases hp : i ≠ j ∧ LevCaseA T lam t₀ m i j
      · rw [hp1 j hp, mul_one, ← div_eq_mul_inv, ← inv_div, norm_inv]
        exact (inv_anti₀ hm (hp.2.2 s hs t ht h₀s hst)).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · rw [hp0 j hp, mul_zero, zero_mul, norm_zero]
        exact hK'
    · rw [hW t ht, hWinv s hs, hP₂, diagonal_mul_diagonal, diagonal_mul_diagonal]
      refine norm_diagonal_mulVec_le hK' (fun j ↦ ?_) v
      by_cases hp : i ≠ j ∧ LevCaseA T lam t₀ m i j
      · rw [hp1 j hp, sub_self, mul_zero, zero_mul, norm_zero]
        exact hK'
      · rw [hp0 j hp, sub_zero, mul_one]
        by_cases hij : i = j
        · subst hij
          rw [levW_self hlam ht₀ i ht, levW_self hlam ht₀ i hs, inv_one, mul_one, norm_one]
          exact le_max_right _ _
        · have hb : LevCaseB T lam t₀ K i j :=
            (hdich j hij).resolve_left fun ha ↦ hp ⟨hij, ha⟩
          rw [← div_eq_mul_inv]
          exact (hb t ht s hs h₀t hts).trans ((le_max_left _ _).trans (le_max_left _ _))
  have H : PerturbationHyp T A P₁ (1 - P₁) f γ t₀ K' :=
    { regressive := hA
      t₀_mem := ht₀
      dichotomy := hD
      rdContinuous := fun x hx ↦
        (hR'.comp_continuous continuous_mulVecCLM).clm_apply (IsRdContinuous.of_continuousOn hx)
      integrable_zero := by
        simp only [hfdef, mulVec_zero]
        exact integrableOn_zero
      lipschitz := fun τ _ _ x₁ x₂ ↦ by
        rw [← mulVec_sub]
        refine (norm_mulVec_le_sum _ _).trans_eq ?_
        simp only [hR'def, hγdef, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
      γ_nonneg := fun τ _ _ ↦ by positivity
      integrable_γ := integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hRi j k }
  obtain ⟨t₁, ht₁, h₀₁, hθ⟩ := H.exists_t₁ hT
  have hy : IsSolFrom T A (fun t _ ↦ (0 : ℝ → n → 𝕂) t) t₁ (fun _ ↦ Pi.single i 1) :=
    fun t ht _ ↦ by
      convert hasDeltaDerivAt_const T (Pi.single i 1 : n → 𝕂) t using 1
      ext k
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, mulVec_diagonal, hAdef, levLam]
      by_cases h : k = i
      · subst h
        simp [T.circleSub_apply _ _ (hc t ht)]
      · simp [h]
  obtain ⟨x, hx, hxb, hxe⟩ := exists_isSolFrom_add_dichOp H hT ht₁ h₀₁ hθ (b := 0) hy
    ⟨1, fun t _ _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
      by_cases h : k = i <;> simp [h]⟩
  have hlim : Tendsto (fun t ↦ mExp T A t t₀ * P₁) (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ diagonal fun j ↦ levW T lam t₀ i j t * p j)
        (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 0) := by
      rw [← diagonal_zero]
      refine ((continuous_id.matrix_diagonal).tendsto _).comp (tendsto_pi_nhds.mpr fun j ↦ ?_)
      by_cases hp : i ≠ j ∧ LevCaseA T lam t₀ m i j
      · simpa only [hp1 j hp, mul_one] using hp.2.1
      · simpa only [hp0 j hp, mul_zero] using tendsto_const_nhds
    refine h1.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self (T : Set ℝ))] with t ht
    rw [hW t ht, hP₁, diagonal_mul_diagonal]
  have hTx := tendsto_dichOp H hT ht₁ h₀₁ hlim hx.continuousOn hxb
  have hev : ∀ᶠ t in atTop ⊓ 𝓟 (T : Set ℝ), t₁ ≤ t ∧ t ∈ T :=
    ((eventually_ge_atTop t₁).filter_mono inf_le_left).and
      (mem_inf_of_right (mem_principal_self _))
  refine ⟨x, ?_, ?_⟩
  · filter_upwards [hev] with t ⟨h₁t, ht⟩
    have he := hasDeltaDerivAt_sExp (hlam i) ht₀ (mem_kappa_of_not_bddAbove hT ht)
    have hxt := hasDeltaDerivAt_pi.mp (hx t ht h₁t)
    rw [hasDeltaDerivAt_pi]
    intro k
    have h := he.mul (hxt k) ht
    rw [sExp_sigma (hlam i) ht₀ ht] at h
    convert h using 1
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, add_mulVec, mulVec_smul, Pi.smul_apply,
      smul_eq_mul, mulVec_diagonal, hfdef, hR'def, smul_mulVec, hAdef, levLam]
    rw [T.circleSub_apply _ _ (hc t ht)]
    have hct := hc t ht
    simp only [hcdef] at hct ⊢
    field_simp
    ring
  · have h2 := (tendsto_const_nhds (x := (Pi.single i 1 : n → 𝕂))).add hTx
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hev] with t ⟨h₁t, ht⟩
    exact (hxe t ht h₁t).symm

/-- **Theorem 5.76 (Levinson's Perturbation Lemma).** Assume (5.57), the growth condition
(5.60) and the dichotomy condition (5.61). Then `x^Δ = [Λ(t) + R(t)] x` has a matrix solution
`X(t) = V(t) e_Λ(t, t₀)` for large `t`, with `V(t) = I + o(1)` (5.62); `X(t)` is invertible for
large `t`. -/
theorem levinson (hlam : ∀ k, T.IsRegressive (lam k)) {R : ℝ → Matrix n n 𝕂}
    (hR : T.IsRdContinuous R) (ht₀ : t₀ ∈ T) (hT : ¬BddAbove (T : Set ℝ))
    (hgrowth : GrowthCondition T lam R t₀) (hdich : LevinsonDichotomy T lam t₀) :
    ∃ V : ℝ → Matrix n n 𝕂,
      (∀ᶠ t in atTop ⊓ 𝓟 (T : Set ℝ),
        HasMDerivAt T (fun r ↦ V r * mExp T (fun r ↦ diagonal fun k ↦ lam k r) r t₀)
          ((diagonal (fun k ↦ lam k t) + R t) *
            (V t * mExp T (fun r ↦ diagonal fun k ↦ lam k r) t t₀)) t) ∧
      Tendsto V (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 1) ∧
      ∀ᶠ t in atTop ⊓ 𝓟 (T : Set ℝ),
        IsUnit (V t * mExp T (fun r ↦ diagonal fun k ↦ lam k r) t t₀) := by
  obtain ⟨K, m, hm, hd⟩ := hdich
  choose v hv hvlim using fun i ↦
    levinson_column hlam hR ht₀ hT i (hgrowth i) hm fun j hij ↦ hd i j hij
  set V : ℝ → Matrix n n 𝕂 := fun t ↦ Matrix.of fun k i ↦ v i t k with hV
  have hE : ∀ t ∈ T, mExp T (fun r ↦ diagonal fun k ↦ lam k r) t t₀ =
      diagonal fun k ↦ sExp T (lam k) t t₀ := fun t ht ↦ mExp_diagonal hlam ht₀ ht
  have hX : ∀ t ∈ T, ∀ k i, (V t * mExp T (fun r ↦ diagonal fun k ↦ lam k r) t t₀) k i =
      (sExp T (lam i) t t₀ • v i t) k := fun t ht k i ↦ by
    rw [hE t ht, mul_diagonal]
    simp [hV, mul_comm]
  have hVlim : Tendsto V (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 1) := by
    refine tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun i ↦ ?_
    have h := tendsto_pi_nhds.mp (hvlim i) k
    by_cases hki : k = i
    · subst hki
      simpa [hV] using h
    · simpa [hV, one_apply_ne hki, Pi.single_apply, hki] using h
  have hTev : ∀ᶠ t in atTop ⊓ 𝓟 (T : Set ℝ), t ∈ T := mem_inf_of_right (mem_principal_self _)
  refine ⟨V, ?_, hVlim, ?_⟩
  · filter_upwards [Filter.eventually_all.mpr hv, hTev] with t hvt ht
    intro k i
    have h := hasDeltaDerivAt_pi.mp (hvt i) k
    convert h.congr ht fun s hs ↦ (hX s hs k i).symm using 1
    rw [Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hX t ht j i]
  · have hdet : Tendsto (fun t ↦ (V t).det) (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 1) := by
      simpa [Function.comp_def] using ((continuous_id.matrix_det).tendsto 1).comp hVlim
    filter_upwards [hdet.eventually (isOpen_ne.mem_nhds one_ne_zero), hTev] with t hdt ht
    exact ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdt)).mul
      (isUnit_mExp (isMRegressive_diagonal hlam) ht₀ ht)

end Levinson

end TimeScale.Systems
