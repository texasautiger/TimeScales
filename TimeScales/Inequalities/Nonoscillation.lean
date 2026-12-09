/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Inequalities.Disconjugacy
public import TimeScales.Inequalities.Wirtinger

/-!
# A Wirtinger-based nonoscillation criterion (Bohner & Peterson, Theorem 6.35)

## Main statements

* `TimeScale.Inequalities.wirtinger_piecewise`: Theorem 6.33 for piecewise `C¹_rd` functions.
* `TimeScale.Inequalities.wirtinger_inv_piecewise`: the case `M(t) = 1/t` (Example 6.34) for
  piecewise `C¹_rd` functions.
* `TimeScale.Inequalities.nonoscillatory_of_wirtinger` (Theorem 6.35): if `T ⊆ (0, ∞)` is
  unbounded above, `σ(t)/t ≤ K₁` and `μ(t)/t ≤ K₂` for `t ≥ N`, and `λ Ψ < 1` with
  `Ψ = (√K₁ + √(K₁ + K₂))²`, then every nontrivial solution of
  `x^ΔΔ + λ/(t σ(t)) x^σ = 0` has at most one generalized zero in `[N, ∞)`; in particular the
  equation is nonoscillatory.

## Implementation notes

The book states Theorem 6.35 with `Φ_N` built from suprema over `[N, ∞)` and the hypothesis
`0 < limsup Φ_N = Φ < ∞`, `λ < 1/Φ`. Since `Φ_N` is nonincreasing in `N`, this hypothesis gives
an `N` with `λ Φ_N < 1`, which is exactly what the proof uses; the Lean statement takes such
`N` and bounds `K₁ ≥ σ(t)/t`, `K₂ ≥ μ(t)/t` on `[N, ∞)` directly.
-/

@[expose] public section

open Set Finset MeasureTheory TimeScale.SelfAdjoint

namespace TimeScale.Inequalities

variable {T : TimeScale}

/-- **Theorem 6.33 for piecewise `C¹_rd` functions.** Hypotheses on `M` as in `wirtinger`; `u` is
piecewise `C¹_rd` on `[a, b]` with derivative `u'` and `u(a) = u(b) = 0`. -/
theorem wirtinger_piecewise {M M' u u' : ℝ → ℝ} (hM' : T.IsRdContinuous M')
    (hM : ∀ t ∈ T.kappa, T.HasDeltaDerivAt M (M' t) t)
    (hinv : T.IsRdContinuous (fun t ↦ (M' t)⁻¹)) {a b : ℝ}
    (hpw : IsPiecewiseC1rd T u u' a b) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hMpos : ∀ t ∈ (T : Set ℝ) ∩ Icc a b, 0 < M t)
    (hsign : (∀ t ∈ (T : Set ℝ) ∩ Ico a b, 0 < M' t) ∨ (∀ t ∈ (T : Set ℝ) ∩ Ico a b, M' t < 0))
    {K₁ K₂ : ℝ} (hK₁ : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, M t / M (T.σ t) ≤ K₁)
    (hK₂ : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, T.μ t * |M' t| / M (T.σ t) ≤ K₂)
    (hua : u a = 0) (hub : u b = 0) :
    T.deltaIntegral (fun t ↦ |M' t| * u (T.σ t) ^ 2) a b ≤
      wirtingerConst K₁ K₂ *
        T.deltaIntegral (fun t ↦ M t * M (T.σ t) / |M' t| * u' t ^ 2) a b := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hMrd : T.IsRdContinuous M :=
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt hM)
  have hm : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, 0 < |M' t| := fun t ht ↦ by
    rcases hsign with h | h
    · exact abs_pos.mpr (h t ht).ne'
    · exact abs_pos.mpr (h t ht).ne
  have hMσ : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, 0 < M (T.σ t) := fun t ⟨htT, hat, htb⟩ ↦
    hMpos _ ⟨T.sigma_mem htT, hat.trans (T.le_sigma t), T.sigma_le_of_lt hb htb⟩
  have hMt : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, 0 < M t := fun t ⟨htT, hat, htb⟩ ↦
    hMpos _ ⟨htT, hat, htb.le⟩
  have hK₁pos : 0 < K₁ := lt_of_lt_of_le (div_pos (hMt a ⟨ha, le_rfl, hab'⟩)
    (hMσ a ⟨ha, le_rfl, hab'⟩)) (hK₁ a ⟨ha, le_rfl, hab'⟩)
  have hK₂nn : 0 ≤ K₂ := le_trans (div_nonneg (mul_nonneg (T.mu_nonneg a) (abs_nonneg _))
      (hMσ a ⟨ha, le_rfl, hab'⟩).le) (hK₂ a ⟨ha, le_rfl, hab'⟩)
  have hWrd' : T.IsRdContinuous (fun t ↦ M t * M (T.σ t) / |M' t|) := by
    refine ((hMrd.mul hMrd.sigmaComp).mul hinv.abs).congr fun t _ ↦ ?_
    simp only [TimeScale.sigmaComp, abs_inv, div_eq_mul_inv]
  -- split everything along the partition
  obtain ⟨n, τ, v, v', hτ0, hτn, hτT, hmono, hpc⟩ := hpw
  have hτab : ∀ i ≤ n, a ≤ τ i ∧ τ i ≤ b := fun i hi ↦
    ⟨hτ0 ▸ chain_le hmono (Nat.zero_le i) hi, hτn ▸ chain_le hmono hi le_rfl⟩
  have hvrd : ∀ i < n, T.IsRdContinuous (v i) := fun i hi ↦
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt (hpc i hi).2.1)
  have hpiece : ∀ i < n, ∀ t ∈ T, τ i ≤ t → t < τ (i + 1) →
      t ∈ (T : Set ℝ) ∩ Ico a b ∧ u (T.σ t) = v i (T.σ t) := fun i hi t ht h1 h2 ↦
    ⟨⟨ht, (hτab i hi.le).1.trans h1, h2.trans_le (hτab (i + 1) hi).2⟩,
      (hpc i hi).2.2.1 _ (T.sigma_mem ht) (h1.trans (T.le_sigma t))
        (T.sigma_le_of_lt (hτT (i + 1) hi) h2)⟩
  obtain ⟨-, -, hA⟩ := deltaIntegral_eq_sum_pieces (H := fun t ↦ |M' t| * u (T.σ t) ^ 2)
    (F := fun i t ↦ |M' t| * v i (T.σ t) ^ 2) n hτT hmono
    (fun i hi ↦ hM'.abs.mul ((hvrd i hi).sigmaComp.pow 2))
    (fun i hi t ht h1 h2 ↦ by rw [(hpiece i hi t ht h1 h2).2])
  obtain ⟨-, -, hB⟩ := deltaIntegral_eq_sum_pieces
    (H := fun t ↦ M t * M (T.σ t) / |M' t| * u' t ^ 2)
    (F := fun i t ↦ M t * M (T.σ t) / |M' t| * v' i t ^ 2) n hτT hmono
    (fun i hi ↦ hWrd'.mul ((hpc i hi).1.pow 2))
    (fun i hi t ht h1 h2 ↦ by rw [(hpc i hi).2.2.2 t ht h1 h2])
  rw [hτ0, hτn] at hA hB
  set A := T.deltaIntegral (fun t ↦ |M' t| * u (T.σ t) ^ 2) a b
  set B := T.deltaIntegral (fun t ↦ M t * M (T.σ t) / |M' t| * u' t ^ 2) a b
  -- integration by parts on each piece; the boundary terms telescope to `0`
  let D1 : ℕ → ℝ → ℝ := fun i t ↦ M t * ((v i t + v i (T.σ t)) * v' i t)
  let D2 : ℕ → ℝ → ℝ := fun i t ↦ M' t * v i (T.σ t) ^ 2
  have hD1 : ∀ i < n, T.IsRdContinuous (D1 i) := fun i hi ↦
    hMrd.mul (((hvrd i hi).add (hvrd i hi).sigmaComp).mul (hpc i hi).1)
  have hD2 : ∀ i < n, T.IsRdContinuous (D2 i) := fun i hi ↦
    hM'.mul ((hvrd i hi).sigmaComp.pow 2)
  have hftc : ∀ i < n, T.deltaIntegral (D1 i) (τ i) (τ (i + 1)) +
      T.deltaIntegral (D2 i) (τ i) (τ (i + 1)) =
        M (τ (i + 1)) * u (τ (i + 1)) ^ 2 - M (τ i) * u (τ i) ^ 2 := fun i hi ↦ by
    have hTi := hτT i hi.le
    have hTi1 := hτT (i + 1) hi
    rw [← T.deltaIntegral_add (hD1 i hi) (hD2 i hi) hTi hTi1,
      T.deltaIntegral_eq_sub_of_hasDeltaDerivAt ((hD1 i hi).add (hD2 i hi))
        (fun t ht ↦ (hM t ht).mul' (hasDeltaDerivAt_sq ((hpc i hi).2.1 t ht) ht.1) ht.1)
        hTi hTi1,
      (hpc i hi).2.2.1 _ hTi1 (hmono i hi) le_rfl, (hpc i hi).2.2.1 _ hTi le_rfl (hmono i hi)]
  have htel : ∑ i ∈ range n, (T.deltaIntegral (D1 i) (τ i) (τ (i + 1)) +
      T.deltaIntegral (D2 i) (τ i) (τ (i + 1))) = 0 := by
    rw [sum_congr rfl fun i hi ↦ hftc i (mem_range.mp hi),
      sum_range_sub (fun i ↦ M (τ i) * u (τ i) ^ 2), hτn, hτ0, hua, hub]
    ring
  -- `A = ± ∑ ∫ D2`, hence `A ≤ ∑ ∫ |D1|`
  have hA_le : A ≤ ∑ i ∈ range n, T.deltaIntegral (fun t ↦ |D1 i t|) (τ i) (τ (i + 1)) := by
    have hsum1 : ∑ i ∈ range n, T.deltaIntegral (D2 i) (τ i) (τ (i + 1)) =
        -∑ i ∈ range n, T.deltaIntegral (D1 i) (τ i) (τ (i + 1)) := by
      rw [sum_add_distrib] at htel; linarith
    have hAeq : A = ∑ i ∈ range n, T.deltaIntegral (D2 i) (τ i) (τ (i + 1)) ∨
        A = -∑ i ∈ range n, T.deltaIntegral (D2 i) (τ i) (τ (i + 1)) := by
      rw [hA]
      rcases hsign with h | h
      · left
        refine sum_congr rfl fun i hi ↦ T.deltaIntegral_congr_Ico fun t ht ↦ ?_
        have hi' := mem_range.mp hi
        rw [min_eq_left (hmono i hi'), max_eq_right (hmono i hi')] at ht
        simp only [D2, abs_of_pos (h t (hpiece i hi' t ht.1 ht.2.1 ht.2.2).1)]
      · right
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i hi ↦ ?_
        rw [← T.deltaIntegral_neg]
        refine T.deltaIntegral_congr_Ico fun t ht ↦ ?_
        have hi' := mem_range.mp hi
        rw [min_eq_left (hmono i hi'), max_eq_right (hmono i hi')] at ht
        simp only [D2, abs_of_neg (h t (hpiece i hi' t ht.1 ht.2.1 ht.2.2).1)]
        ring
    have hbound : |∑ i ∈ range n, T.deltaIntegral (D1 i) (τ i) (τ (i + 1))| ≤
        ∑ i ∈ range n, T.deltaIntegral (fun t ↦ |D1 i t|) (τ i) (τ (i + 1)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
      have h := T.norm_deltaIntegral_le_deltaIntegral_norm (f := D1 i)
        (hmono i (mem_range.mp hi))
      simpa only [Real.norm_eq_abs] using h
    rcases hAeq with h | h <;> rw [h, hsum1]
    · exact (neg_le_abs _).trans hbound
    · rw [neg_neg]; exact (le_abs_self _).trans hbound
  refine le_wirtingerConst_mul hK₁pos hK₂nn fun lam hlam ↦ hA_le.trans ?_
  rw [hA, hB, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  have hTi := hτT i hi'.le
  have hTi1 := hτT (i + 1) hi'
  have hWi : T.IsRdContinuous (fun t ↦ M t * M (T.σ t) / |M' t| * v' i t ^ 2) :=
    hWrd'.mul ((hpc i hi').1.pow 2)
  have hAi : T.IsRdContinuous (fun t ↦ |M' t| * v i (T.σ t) ^ 2) :=
    hM'.abs.mul ((hvrd i hi').sigmaComp.pow 2)
  have h := T.deltaIntegral_mono (hD1 i hi').abs ((hWi.const_mul (lam + K₂)).add
    (hAi.const_mul (K₁ / lam))) hTi hTi1 (hmono i hi') fun t ⟨ht, h1, h2⟩ ↦ by
      have hab_t := (hpiece i hi' t ht h1 h2).1
      have htk : t ∈ T.kappa := T.mem_kappa_of_lt ht hTi1 h2
      have hσ := ((hpc i hi').2.1 t htk).apply_sigma ht
      rw [smul_eq_mul] at hσ
      exact wirtinger_pointwise_bound (hMt t hab_t) (hMσ t hab_t) (hm t hab_t) hlam
        (T.mu_nonneg t) (hK₁ t hab_t) (by simpa [mul_div_assoc] using hK₂ t hab_t) hσ
  rwa [T.deltaIntegral_add (hWi.const_mul _) (hAi.const_mul _) hTi hTi1,
    T.deltaIntegral_const_mul, T.deltaIntegral_const_mul] at h

/-- **Example 6.34 for piecewise `C¹_rd` functions.** Let `T ⊆ (0, ∞)`, `a ≤ b` in `T`,
`K₁ ≥ σ(t)/t` and `K₂ ≥ μ(t)/t` on `[a, b)`. If `u` is piecewise `C¹_rd` on `[a, b]` with
`u(a) = u(b) = 0`, then `∫_a^b (u^σ)²/(t σ(t)) Δt ≤ (√K₁ + √(K₁ + K₂))² ∫_a^b (u^Δ)² Δt`. -/
theorem wirtinger_inv_piecewise {u u' : ℝ → ℝ} (hT : ∀ t ∈ T, 0 < t) {a b : ℝ}
    (hpw : IsPiecewiseC1rd T u u' a b) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {K₁ K₂ : ℝ}
    (hK₁ : ∀ t ∈ (T : Set ℝ) ∩ Set.Ico a b, T.σ t / t ≤ K₁)
    (hK₂ : ∀ t ∈ (T : Set ℝ) ∩ Set.Ico a b, T.μ t / t ≤ K₂) (hua : u a = 0) (hub : u b = 0) :
    T.deltaIntegral (fun t ↦ u (T.σ t) ^ 2 / (t * T.σ t)) a b ≤
      wirtingerConst K₁ K₂ * T.deltaIntegral (fun t ↦ u' t ^ 2) a b := by
  have hσ : ∀ t ∈ T, 0 < T.σ t := fun t ht ↦ hT _ (T.sigma_mem ht)
  have hinvrd : T.IsRdContinuous (fun t : ℝ ↦ t⁻¹) := IsRdContinuous.of_continuousOn
    (continuousOn_inv₀.mono fun t ht ↦ (hT t ht).ne')
  set M' : ℝ → ℝ := fun t ↦ -(t⁻¹ * (T.σ t)⁻¹) with hM'def
  have hM'rd : T.IsRdContinuous M' := (hinvrd.mul hinvrd.sigmaComp).neg
  have hM : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (fun t ↦ t⁻¹) (M' t) t := fun t ht ↦ by
    have h := (T.hasDeltaDerivAt_id t).inv ht.1 (hT t ht.1).ne' (hσ t ht.1).ne'
    convert h using 1
    simp only [hM'def, one_div, mul_inv]
  have hinv : T.IsRdContinuous (fun t ↦ (M' t)⁻¹) := by
    refine ((isRdContinuous_id T).mul (isRdContinuous_id T).sigmaComp).neg.congr ?_
    intro t ht
    simp only [hM'def, TimeScale.sigmaComp, inv_neg, mul_inv, inv_inv]
  have hW := wirtinger_piecewise (M := fun t ↦ t⁻¹) hM'rd hM hinv hpw ha hb hab
    (fun t ht ↦ inv_pos.mpr (hT t ht.1))
    (Or.inr fun t ht ↦ by
      simp only [hM'def, neg_lt_zero]
      exact mul_pos (inv_pos.mpr (hT t ht.1)) (inv_pos.mpr (hσ t ht.1)))
    (K₁ := K₁) (K₂ := K₂)
    (fun t ht ↦ by rw [inv_div_inv]; exact hK₁ t ht)
    (fun t ht ↦ by
      have h1 := hT t ht.1; have h2 := hσ t ht.1
      have := hK₂ t ht
      rw [hM'def, abs_neg, abs_of_pos (by positivity)]
      convert this using 1
      field_simp)
    hua hub
  have e1 : T.deltaIntegral (fun t ↦ |M' t| * u (T.σ t) ^ 2) a b =
      T.deltaIntegral (fun t ↦ u (T.σ t) ^ 2 / (t * T.σ t)) a b :=
    T.deltaIntegral_congr_on (fun t ht ↦ by
      have h1 := hT t ht; have h2 := hσ t ht
      rw [hM'def, abs_neg, abs_of_pos (by positivity)]
      field_simp) a b
  have e2 : T.deltaIntegral (fun t ↦ t⁻¹ * (T.σ t)⁻¹ / |M' t| * u' t ^ 2) a b =
      T.deltaIntegral (fun t ↦ u' t ^ 2) a b :=
    T.deltaIntegral_congr_on (fun t ht ↦ by
      have h1 := hT t ht; have h2 := hσ t ht
      rw [hM'def, abs_neg, abs_of_pos (by positivity)]
      field_simp) a b
  rw [e1, e2] at hW
  exact hW

/-- The coefficient `λ/(t σ(t))` of Theorem 6.35. -/
noncomputable def eulerCoeff (T : TimeScale) (lam : ℝ) (t : ℝ) : ℝ :=
  lam * (t⁻¹ * (T.σ t)⁻¹)

theorem selfAdjointHyp_eulerCoeff (hT : ∀ t ∈ T, 0 < t) (lam : ℝ) :
    SelfAdjointHyp T (fun _ ↦ 1) (eulerCoeff T lam) := by
  have hinvrd : T.IsRdContinuous (fun t : ℝ ↦ t⁻¹) := IsRdContinuous.of_continuousOn
    (continuousOn_inv₀.mono fun t ht ↦ (hT t ht).ne')
  exact ⟨isRdContinuous_const T 1, (isRdContinuous_const T lam).mul
    (hinvrd.mul hinvrd.sigmaComp), fun _ _ ↦ one_ne_zero, by
      simpa using isRdContinuous_const T (1 : ℝ)⟩

/-- The positive definiteness step of Theorem 6.35: under its hypotheses, the functional
`ℱ(u) = ∫ ((u^Δ)² - λ (u^σ)²/(t σ(t))) Δt` is positive definite on `[N, σ²(b₀)]`. -/
theorem posDefOn_eulerCoeff {lam : ℝ} (hT : ∀ t ∈ T, 0 < t) {N b₀ : ℝ} (hN : N ∈ T)
    (hb₀ : b₀ ∈ kappa2 T) (hNb : N ≤ b₀) {K₁ K₂ : ℝ}
    (hK₁ : ∀ t ∈ T, N ≤ t → T.σ t / t ≤ K₁) (hK₂ : ∀ t ∈ T, N ≤ t → T.μ t / t ≤ K₂)
    (hlam : lam * wirtingerConst K₁ K₂ < 1) :
    IsPosDefOn T (fun _ ↦ 1) (eulerCoeff T lam) N b₀ := by
  rintro u u' ⟨hpw, huN, huB⟩
  set B := T.σ (T.σ b₀) with hBdef
  have hb₀T : b₀ ∈ T := T.kappa_subset hb₀.1
  have hBT : B ∈ T := T.sigma_mem (T.sigma_mem hb₀T)
  have hNB : N ≤ B := hNb.trans ((T.le_sigma b₀).trans (T.le_sigma _))
  have hσ : ∀ t ∈ T, 0 < T.σ t := fun t ht ↦ hT _ (T.sigma_mem ht)
  have hFeq := quadFunctional_one_eq (b₀ := b₀)
    (selfAdjointHyp_eulerCoeff hT lam).rdContinuous_q hpw
  set I := T.deltaIntegral (fun t ↦ u' t ^ 2) N B
  set W := T.deltaIntegral (fun t ↦ u (T.σ t) ^ 2 / (t * T.σ t)) N B
  have hJ : T.deltaIntegral (fun t ↦ eulerCoeff T lam t * u (T.σ t) ^ 2) N B = lam * W := by
    rw [← T.deltaIntegral_const_mul]
    refine T.deltaIntegral_congr_on (fun t ht ↦ ?_) N B
    have := hT t ht; have := hσ t ht
    simp only [eulerCoeff]
    field_simp
  rw [hJ] at hFeq
  have hI0 : 0 ≤ I := deltaIntegral_nonneg_of_forall hNB fun _ _ _ _ ↦ sq_nonneg _
  have hW0 : 0 ≤ W := deltaIntegral_nonneg_of_forall hNB fun t ht _ _ ↦ by
    have := hT t ht; have := hσ t ht; positivity
  have hWI : W ≤ wirtingerConst K₁ K₂ * I :=
    wirtinger_inv_piecewise hT hpw hN hBT hNB (fun t ht ↦ hK₁ t ht.1 ht.2.1)
      (fun t ht ↦ hK₂ t ht.1 ht.2.1) huN huB
  -- `ℱ(u) ≥ 0`, and `ℱ(u) = 0` forces `∫ (u^Δ)² = 0`
  have hkey : 0 ≤ quadFunctional T (fun _ ↦ 1) (eulerCoeff T lam) N b₀ u u' ∧
      (quadFunctional T (fun _ ↦ 1) (eulerCoeff T lam) N b₀ u u' = 0 → I = 0) := by
    rw [hFeq]
    rcases le_or_gt 0 lam with hl | hl
    · have h1 : lam * W ≤ lam * wirtingerConst K₁ K₂ * I := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hWI hl
      have h2 : 0 ≤ (1 - lam * wirtingerConst K₁ K₂) * I :=
        mul_nonneg (by linarith) hI0
      refine ⟨by nlinarith, fun h ↦ ?_⟩
      have : (1 - lam * wirtingerConst K₁ K₂) * I ≤ 0 := by nlinarith
      have hc : 0 < 1 - lam * wirtingerConst K₁ K₂ := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right this hc) hI0
    · have : 0 ≤ -lam * W := mul_nonneg (by linarith) hW0
      exact ⟨by nlinarith, fun h ↦ by nlinarith⟩
  refine ⟨hkey.1, fun h t ht hNt htB ↦ ?_⟩
  have hI : I = 0 := hkey.2 h
  obtain ⟨hi1, hl1⟩ := sq_sub_le_mul_deltaIntegral_of_piecewise hpw hN ht le_rfl hNt htB
  obtain ⟨hi2, -⟩ := sq_sub_le_mul_deltaIntegral_of_piecewise hpw ht hBT hNt htB le_rfl
  obtain ⟨-, hsplit⟩ := deltaIntegral_add_adjacent_of_integrableOn hNt htB hi1 hi2
  have hrest : 0 ≤ T.deltaIntegral (fun t ↦ u' t ^ 2) t B :=
    deltaIntegral_nonneg_of_forall htB fun _ _ _ _ ↦ sq_nonneg _
  have hle : T.deltaIntegral (fun t ↦ u' t ^ 2) N t ≤ 0 := by
    have : T.deltaIntegral (fun t ↦ u' t ^ 2) N t + T.deltaIntegral (fun t ↦ u' t ^ 2) t B = 0 :=
      hsplit.trans hI
    linarith
  rw [huN, sub_zero] at hl1
  have : u t ^ 2 ≤ 0 := hl1.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) hle)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))

/-- **Theorem 6.35** (a nonoscillation criterion). Let `T ⊆ (0, ∞)` be unbounded above,
`N ∈ T`, `σ(t)/t ≤ K₁` and `μ(t)/t ≤ K₂` for `t ≥ N`, and `λ Ψ < 1` with
`Ψ = (√K₁ + √(K₁ + K₂))²`. Then every nontrivial solution of `x^ΔΔ + λ/(t σ(t)) x^σ = 0` has at
most one generalized zero in `[N, ∞)`. -/
theorem genZero_subsingleton_of_wirtinger {lam : ℝ} (hT : ∀ t ∈ T, 0 < t)
    (hunb : ∀ t, ∃ s ∈ T, t < s) {N : ℝ} (hN : N ∈ T) {K₁ K₂ : ℝ}
    (hK₁ : ∀ t ∈ T, N ≤ t → T.σ t / t ≤ K₁) (hK₂ : ∀ t ∈ T, N ≤ t → T.μ t / t ≤ K₂)
    (hlam : lam * wirtingerConst K₁ K₂ < 1) {x : ℝ → ℝ}
    (hx : IsSolution T (fun _ ↦ 1) (eulerCoeff T lam) 0 x) (hnt : ∃ t ∈ T, x t ≠ 0) :
    {t | IsGenZeroFrom T (fun _ ↦ 1) x N t}.Subsingleton := by
  have hyp := selfAdjointHyp_eulerCoeff hT lam
  have key : ∀ t₁ t₂, t₁ < t₂ → IsGenZeroFrom T (fun _ ↦ 1) x N t₁ →
      IsGenZeroFrom T (fun _ ↦ 1) x N t₂ → False := by
    intro t₁ t₂ h12 g1 g2
    have hb₀ := mem_kappa2_of_unbounded hunb g2.1
    have hdis := disconjugate_of_posDefOn hyp hN hb₀
      (posDefOn_eulerCoeff hT hN hb₀ g2.2.1 hK₁ hK₂ hlam)
    have hle : t₂ ≤ T.σ (T.σ t₂) := (T.le_sigma t₂).trans (T.le_sigma _)
    obtain ⟨t, ht, hxt⟩ := hnt
    exact hxt (hdis x hx ⟨t₁, t₂, h12, ⟨g1.1, g1.2.1, h12.le.trans hle, g1.2.2⟩,
      ⟨g2.1, g2.2.1, hle, g2.2.2⟩⟩ t ht)
  intro t₁ g1 t₂ g2
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key t₁ t₂ h g1 g2
  · exact key t₂ t₁ h g2 g1

/-- **Theorem 6.35** (nonoscillation). Under the hypotheses of
`genZero_subsingleton_of_wirtinger`, `x^ΔΔ + λ/(t σ(t)) x^σ = 0` is not oscillatory on
`[N, ∞)`. -/
theorem not_isOscillatory_of_wirtinger {lam : ℝ} (hT : ∀ t ∈ T, 0 < t)
    (hunb : ∀ t, ∃ s ∈ T, t < s) {N : ℝ} (hN : N ∈ T) {K₁ K₂ : ℝ}
    (hK₁ : ∀ t ∈ T, N ≤ t → T.σ t / t ≤ K₁) (hK₂ : ∀ t ∈ T, N ≤ t → T.μ t / t ≤ K₂)
    (hlam : lam * wirtingerConst K₁ K₂ < 1) :
    ¬IsOscillatory T (fun _ ↦ 1) (eulerCoeff T lam) N := by
  intro hosc
  have hNκ : N ∈ T.kappa := (mem_kappa2_of_unbounded hunb hN).1
  obtain ⟨x, hx, hxN, -⟩ := exists_isSolution (selfAdjointHyp_eulerCoeff hT lam)
    (isRdContinuous_const T 0) hNκ 1 0
  have hnt : ∃ t ∈ T, x t ≠ 0 := ⟨N, hN, by rw [hxN]; exact one_ne_zero⟩
  exact hosc x hx hnt
    (genZero_subsingleton_of_wirtinger hT hunb hN hK₁ hK₂ hlam hx hnt).finite

end TimeScale.Inequalities
