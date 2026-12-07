/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Higher.Wronskian
public import TimeScales.Examples

/-!
# Sufficient conditions for the dichotomy condition (Bohner & Peterson, §5.4, Examples 5.85, 5.86)

For complex `λ_k`, write `f_k = ξ_μ(λ_k)` for the cylinder transformation
(`f_k = λ_k` where `μ = 0`, `f_k = log(1 + μ λ_k) / μ` where `μ > 0`). Then
`|w_ij(s) / w_ij(t)| = exp ∫_s^t Re[f_i - f_j] Δτ`, and the separation condition (5.75)
implies the dichotomy condition (5.61) on every time scale.

## Main statements

* `TimeScale.Systems.sExp_eq_deltaExp`: the scalar exponential of Chapter 5 is `e_p(t, s)` of Chapter 2.
* `TimeScale.Systems.norm_deltaExp`: `|e_p(t, s)| = exp ∫_s^t Re ξ_μ(p) Δτ` for `s ≤ t`.
* `TimeScale.Systems.cylRe_circleSub`: `Re ξ_μ(p ⊖ q) = Re ξ_μ(p) - Re ξ_μ(q)`.
* Examples 5.85 and 5.86, condition (5.75): `TimeScale.Systems.levinsonDichotomy_of_sep` (any time scale),
  `TimeScale.Systems.levinsonDichotomy_reals` (`T = ℝ`), `TimeScale.Systems.levinsonDichotomy_integers` (`T = ℤ`).
* Example 5.85, condition (5.76): `TimeScale.Systems.exists_levinsonDichotomy_integers_of_tendsto`.
-/

@[expose] public section
open Set Filter Topology MeasureTheory

namespace TimeScale.Systems

open TimeScale

variable {T : TimeScale}

/-- The scalar exponential `sExp` (via the matrix exponential) is the exponential `e_p(t, s)` of
Chapter 2. -/
theorem sExp_eq_deltaExp {p : ℝ → ℂ} (hp : T.IsRegressive p) {s t : ℝ} (hs : s ∈ T)
    (ht : t ∈ T) : sExp T p t s = T.deltaExp p t s := by
  have := eq_sExp_mul hp (fun r hr ↦ T.hasDeltaDerivAt_deltaExp hp hs (T.kappa_subset hr)) hs t ht
  rw [this, T.deltaExp_self, mul_one]

/-- `Re ξ_{μ(τ)}(p(τ))`: `Re p(τ)` where `μ(τ) = 0`, and `log|1 + μ(τ) p(τ)| / μ(τ)` otherwise. -/
noncomputable def cylRe (T : TimeScale) (p : ℝ → ℂ) (τ : ℝ) : ℝ :=
  (cylinder (T.μ τ) (p τ)).re

theorem isRdContinuous_cylRe {p : ℝ → ℂ} (hp : T.IsRdContinuous p) :
    T.IsRdContinuous (cylRe T p) :=
  (T.isRdContinuous_cylinder hp).comp_continuous Complex.continuous_re

/-- `|e_p(t, s)| = exp ∫_s^t Re ξ_μ(p) Δτ` for `s ≤ t`. -/
theorem norm_deltaExp {p : ℝ → ℂ} (hp : T.IsRdContinuous p) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T)
    (hst : s ≤ t) : ‖T.deltaExp p t s‖ = Real.exp (T.deltaIntegral (cylRe T p) s t) := by
  rw [deltaExp, Complex.norm_exp, T.deltaIntegral_of_le _ hst, T.deltaIntegral_of_le _ hst]
  congr 1
  exact (Complex.reCLM.integral_comp_comm
    ((T.isRdContinuous_cylinder hp).integrableOn_Ico hs ht)).symm

/-- `Re ξ_μ(p ⊖ q) = Re ξ_μ(p) - Re ξ_μ(q)`. -/
theorem cylRe_circleSub {p q : ℝ → ℂ} {τ : ℝ} (hp : 1 + T.μ τ • p τ ≠ 0)
    (hq : 1 + T.μ τ • q τ ≠ 0) : cylRe T (T.circleSub p q) τ = cylRe T p τ - cylRe T q τ := by
  simp only [cylRe, T.circleSub_apply p q hq]
  rw [Complex.real_smul] at hp hq
  by_cases h : T.μ τ = 0
  · simp [h]
  · rw [cylinder_of_ne_zero h, cylinder_of_ne_zero h, cylinder_of_ne_zero h,
      Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.log_re,
      Complex.log_re, Complex.log_re, Complex.real_smul,
      show 1 + (T.μ τ : ℂ) * ((p τ - q τ) / (1 + (T.μ τ : ℂ) * q τ)) =
        (1 + (T.μ τ : ℂ) * p τ) / (1 + (T.μ τ : ℂ) * q τ) by field_simp; ring,
      norm_div, Real.log_div (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr hq), sub_div]

/-- A `Δ`-integral lower bound: `∫_s^t g ≥ c (t - s)` if `g ≥ c` on `[s, t)`. -/
theorem le_deltaIntegral_of_le {g : ℝ → ℝ} (hg : T.IsRdContinuous g) {s t c : ℝ} (hs : s ∈ T)
    (ht : t ∈ T) (hst : s ≤ t) (h : ∀ τ ∈ T, s ≤ τ → τ < t → c ≤ g τ) :
    c * (t - s) ≤ T.deltaIntegral g s t := by
  have := T.deltaIntegral_mono (isRdContinuous_const T c) hg hs ht hst
    fun τ hτ ↦ h τ hτ.1 hτ.2.1 hτ.2.2
  rwa [T.deltaIntegral_const hs ht, smul_eq_mul, mul_comm] at this

/-- A `Δ`-integral upper bound: `∫_s^t g ≤ c (t - s)` if `g ≤ c` on `[s, t)`. -/
theorem deltaIntegral_le_of_le {g : ℝ → ℝ} (hg : T.IsRdContinuous g) {s t c : ℝ} (hs : s ∈ T)
    (ht : t ∈ T) (hst : s ≤ t) (h : ∀ τ ∈ T, s ≤ τ → τ < t → g τ ≤ c) :
    T.deltaIntegral g s t ≤ c * (t - s) := by
  have := T.deltaIntegral_mono hg (isRdContinuous_const T c) hs ht hst
    fun τ hτ ↦ h τ hτ.1 hτ.2.1 hτ.2.2
  rwa [T.deltaIntegral_const hs ht, smul_eq_mul, mul_comm] at this

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- **Examples 5.85 and 5.86** (condition (5.75) on any time scale). If for each pair `i ≠ j`
there is `m > 0` with either `Re[f_i - f_j] ≥ m` on `[t₀, ∞)` or `Re[f_i - f_j] ≤ -m` there,
where `f_k = ξ_μ(λ_k)`, then the dichotomy condition (5.61) holds. -/
theorem levinsonDichotomy_of_sep {lam : n → ℝ → ℂ} (hlam : ∀ k, T.IsRegressive (lam k))
    {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (h : ∀ i j, i ≠ j → ∃ m > 0,
      (∀ τ ∈ T, t₀ ≤ τ → m ≤ cylRe T (lam i) τ - cylRe T (lam j) τ) ∨
      (∀ τ ∈ T, t₀ ≤ τ → cylRe T (lam i) τ - cylRe T (lam j) τ ≤ -m)) :
    LevinsonDichotomy T lam t₀ := by
  refine ⟨1, 1, one_pos, fun i j hij ↦ ?_⟩
  obtain ⟨m, hm, hsep⟩ := h i j hij
  set p := T.circleSub (lam j) (lam i)
  have hp : T.IsRegressive p := (hlam j).circleSub (hlam i)
  have hpr := isRdContinuous_cylRe hp.rdContinuous
  -- `Re ξ_μ(p) = Re f_j - Re f_i` on `T`
  have hcyl : ∀ τ ∈ T, cylRe T p τ = -(cylRe T (lam i) τ - cylRe T (lam j) τ) := fun τ hτ ↦ by
    rw [cylRe_circleSub ((hlam j).one_add_mu_smul_ne_zero hτ)
      ((hlam i).one_add_mu_smul_ne_zero hτ)]
    ring
  have hw : ∀ t ∈ T, levW T lam t₀ i j t = T.deltaExp p t t₀ := fun t ht ↦
    sExp_eq_deltaExp hp ht₀ ht
  -- `‖w(s) / w(t)‖ = (exp ∫_s^t Re ξ_μ(p))⁻¹`
  have hratio : ∀ s ∈ T, ∀ t ∈ T, t₀ ≤ s → s ≤ t →
      ‖levW T lam t₀ i j s / levW T lam t₀ i j t‖ =
        (Real.exp (T.deltaIntegral (cylRe T p) s t))⁻¹ := by
    intro s hs t ht _ hst
    rw [hw s hs, hw t ht, ← T.deltaExp_mul_deltaExp hp.rdContinuous ht hs ht₀,
      div_mul_cancel_right₀ (T.deltaExp_ne_zero _ _ _), norm_inv, norm_deltaExp hp.rdContinuous hs
      ht hst]
  rcases hsep with hA | hB
  · left
    have hle : ∀ s ∈ T, ∀ t ∈ T, t₀ ≤ s → s ≤ t →
        T.deltaIntegral (cylRe T p) s t ≤ -m * (t - s) := fun s hs t ht hs₀ hst ↦
      deltaIntegral_le_of_le hpr hs ht hst fun τ hτ hsτ _ ↦ by
        rw [hcyl τ hτ]; linarith [hA τ hτ (hs₀.trans hsτ)]
    refine ⟨?_, fun s hs t ht hs₀ hst ↦ ?_⟩
    · have hbound : ∀ᶠ t in atTop ⊓ 𝓟 (T : Set ℝ),
          ‖levW T lam t₀ i j t‖ ≤ Real.exp (-m * (t - t₀)) := by
        filter_upwards [(eventually_ge_atTop t₀).filter_mono inf_le_left,
          eventually_principal.mpr (fun t (ht : t ∈ (T : Set ℝ)) ↦ ht) |>.filter_mono
            inf_le_right] with t ht₀t htT
        rw [hw t htT, norm_deltaExp hp.rdContinuous ht₀ htT ht₀t]
        exact Real.exp_le_exp.mpr (hle t₀ ht₀ t htT le_rfl ht₀t)
      have hlim : Tendsto (fun t ↦ Real.exp (-m * (t - t₀))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        exact (tendsto_atTop_add_const_right _ (-t₀) tendsto_id).const_mul_atTop_of_neg
          (neg_lt_zero.mpr hm)
      exact squeeze_zero_norm' hbound (hlim.mono_left inf_le_left)
    · rw [hratio s hs t ht hs₀ hst]
      have : Real.exp (T.deltaIntegral (cylRe T p) s t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [hle s hs t ht hs₀ hst, sub_nonneg.mpr hst]
      exact one_le_inv₀ (Real.exp_pos _) |>.mpr this
  · right
    intro s hs t ht hs₀ hst
    rw [hratio s hs t ht hs₀ hst]
    have hge : m * (t - s) ≤ T.deltaIntegral (cylRe T p) s t :=
      le_deltaIntegral_of_le hpr hs ht hst fun τ hτ hsτ _ ↦ by
        rw [hcyl τ hτ]; linarith [hB τ hτ (hs₀.trans hsτ)]
    have : 1 ≤ Real.exp (T.deltaIntegral (cylRe T p) s t) := by
      rw [Real.one_le_exp_iff]
      nlinarith [sub_nonneg.mpr hst]
    exact inv_le_one_of_one_le₀ this

omit [Fintype n] [DecidableEq n] in
/-- **Example 5.85** (`T = ℝ`). If for each `i ≠ j`, `Re[λ_i - λ_j] ≥ m` on `[t₀, ∞)` or
`Re[λ_i - λ_j] ≤ -m` there, then (5.61) holds. -/
theorem levinsonDichotomy_reals {lam : n → ℝ → ℂ} (hlam : ∀ k, reals.IsRegressive (lam k))
    {t₀ : ℝ}
    (h : ∀ i j, i ≠ j → ∃ m > 0,
      (∀ τ, t₀ ≤ τ → m ≤ (lam i τ - lam j τ).re) ∨ (∀ τ, t₀ ≤ τ → (lam i τ - lam j τ).re ≤ -m)) :
    LevinsonDichotomy reals lam t₀ := by
  refine levinsonDichotomy_of_sep hlam (mem_reals t₀) fun i j hij ↦ ?_
  obtain ⟨m, hm, hsep⟩ := h i j hij
  refine ⟨m, hm, ?_⟩
  simp only [cylRe, mu_reals, cylinder_zero, ← Complex.sub_re]
  rcases hsep with hA | hB
  exacts [Or.inl fun τ _ ↦ hA τ, Or.inr fun τ _ ↦ hB τ]

/-- On `ℤ`, `Re ξ_μ(p) = log |1 + p|`. -/
theorem cylRe_integers (p : ℝ → ℂ) (k : ℤ) :
    cylRe integers p k = Real.log ‖1 + p k‖ := by
  rw [cylRe, mu_integers, cylinder_of_ne_zero one_ne_zero, Complex.ofReal_one, one_mul, div_one,
    Complex.log_re]

omit [Fintype n] [DecidableEq n] in
/-- **Example 5.85** (`T = ℤ`, condition (5.75) with `f_k = log(1 + λ_k)`). If for each `i ≠ j`,
`log|1 + λ_i| - log|1 + λ_j| ≥ m` on `[t₀, ∞)` or `≤ -m` there, then (5.61) holds. -/
theorem levinsonDichotomy_integers {lam : n → ℝ → ℂ}
    (hlam : ∀ k, integers.IsRegressive (lam k)) {t₀ : ℤ}
    (h : ∀ i j, i ≠ j → ∃ m > 0,
      (∀ k : ℤ, t₀ ≤ k → m ≤ Real.log ‖1 + lam i k‖ - Real.log ‖1 + lam j k‖) ∨
      (∀ k : ℤ, t₀ ≤ k → Real.log ‖1 + lam i k‖ - Real.log ‖1 + lam j k‖ ≤ -m)) :
    LevinsonDichotomy integers lam t₀ := by
  refine levinsonDichotomy_of_sep hlam (intCast_mem_integers t₀) fun i j hij ↦ ?_
  obtain ⟨m, hm, hsep⟩ := h i j hij
  refine ⟨m, hm, ?_⟩
  rcases hsep with hA | hB
  · left
    rintro _ ⟨k, rfl⟩ hk
    rw [cylRe_integers, cylRe_integers]
    exact hA k (by exact_mod_cast hk)
  · right
    rintro _ ⟨k, rfl⟩ hk
    rw [cylRe_integers, cylRe_integers]
    exact hB k (by exact_mod_cast hk)

/-- One half of (5.77) ⇒ (5.61): if `|1 + λ_i(k)| → |a_i| > |a_j| ← |1 + λ_j(k)|` along `ℤ`, then
`log|1 + λ_i| - log|1 + λ_j|` is eventually bounded below by a positive constant. -/
theorem exists_sep_of_tendsto {u v : ℤ → ℂ} {a b : ℂ} (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) (hv0 : ∀ k, v k ≠ 0) (hab : ‖b‖ < ‖a‖) :
    ∃ m > 0, ∀ᶠ k in atTop, m ≤ Real.log ‖u k‖ - Real.log ‖v k‖ := by
  obtain ⟨r₂, hb2, h21⟩ := exists_between hab
  obtain ⟨r₁, h21', h1a⟩ := exists_between h21
  have hr₂ : 0 < r₂ := (norm_nonneg b).trans_lt hb2
  refine ⟨Real.log r₁ - Real.log r₂, sub_pos.mpr (Real.log_lt_log hr₂ h21'), ?_⟩
  filter_upwards [hu.norm.eventually (lt_mem_nhds h1a), hv.norm.eventually (gt_mem_nhds hb2)]
    with k hk1 hk2
  have h1 := Real.log_le_log (hr₂.trans h21') hk1.le
  have h2 := Real.log_le_log (norm_pos_iff.mpr (hv0 k)) hk2.le
  linarith

/-- **Example 5.85** (`T = ℤ`, condition (5.76)). If `1 + λ_k(t) → a_k` with `|a_i| ≠ |a_j|` for
`i ≠ j`, then (5.61) holds from some `t₁ ≥ t₀` on. -/
theorem exists_levinsonDichotomy_integers_of_tendsto {lam : n → ℝ → ℂ}
    (hlam : ∀ k, integers.IsRegressive (lam k)) {a : n → ℂ}
    (ha : ∀ k, Tendsto (fun m : ℤ ↦ 1 + lam k m) atTop (𝓝 (a k)))
    (hne : ∀ i j, i ≠ j → ‖a i‖ ≠ ‖a j‖) (t₀ : ℤ) :
    ∃ t₁ : ℤ, t₀ ≤ t₁ ∧ LevinsonDichotomy integers lam t₁ := by
  have hv0 : ∀ k (m : ℤ), 1 + lam k m ≠ 0 := fun k m ↦ by
    simpa [mu_integers] using (hlam k).one_add_mu_smul_ne_zero (intCast_mem_integers m)
  -- for each pair, a separation constant and a side, valid eventually
  have hpair : ∀ i j, i ≠ j → ∃ m > 0,
      (∀ᶠ k : ℤ in atTop, m ≤ Real.log ‖1 + lam i k‖ - Real.log ‖1 + lam j k‖) ∨
      (∀ᶠ k : ℤ in atTop, Real.log ‖1 + lam i k‖ - Real.log ‖1 + lam j k‖ ≤ -m) := by
    intro i j hij
    rcases lt_or_gt_of_ne (hne i j hij) with hlt | hgt
    · obtain ⟨m, hm, hev⟩ := exists_sep_of_tendsto (ha j) (ha i) (hv0 i) hlt
      exact ⟨m, hm, Or.inr (hev.mono fun k hk ↦ by linarith)⟩
    · obtain ⟨m, hm, hev⟩ := exists_sep_of_tendsto (ha i) (ha j) (hv0 j) hgt
      exact ⟨m, hm, Or.inl hev⟩
  choose! m hm hside using hpair
  -- a common threshold for all pairs
  have hall : ∀ᶠ k : ℤ in atTop, ∀ i j, i ≠ j →
      ((∀ᶠ k' : ℤ in atTop, m i j ≤ Real.log ‖1 + lam i k'‖ - Real.log ‖1 + lam j k'‖) ∧
        m i j ≤ Real.log ‖1 + lam i k‖ - Real.log ‖1 + lam j k‖) ∨
      (¬(∀ᶠ k' : ℤ in atTop, m i j ≤ Real.log ‖1 + lam i k'‖ - Real.log ‖1 + lam j k'‖) ∧
        Real.log ‖1 + lam i k‖ - Real.log ‖1 + lam j k‖ ≤ -m i j) := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ (h hij).elim
    by_cases hA : ∀ᶠ k' : ℤ in atTop, m i j ≤ Real.log ‖1 + lam i k'‖ - Real.log ‖1 + lam j k'‖
    · exact hA.mono fun k hk _ ↦ Or.inl ⟨hA, hk⟩
    · exact ((hside i j hij).resolve_left hA).mono fun k hk _ ↦ Or.inr ⟨hA, hk⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  refine ⟨max N t₀, le_max_right _ _, levinsonDichotomy_integers hlam fun i j hij ↦
    ⟨m i j, hm i j hij, ?_⟩⟩
  by_cases hA : ∀ᶠ k' : ℤ in atTop, m i j ≤ Real.log ‖1 + lam i k'‖ - Real.log ‖1 + lam j k'‖
  · exact Or.inl fun k hk ↦ by
      rcases hN k ((le_max_left _ _).trans hk) i j hij with h | h
      exacts [h.2, (h.1 hA).elim]
  · exact Or.inr fun k hk ↦ by
      rcases hN k ((le_max_left _ _).trans hk) i j hij with h | h
      exacts [(hA h.1).elim, h.2]

end TimeScale.Systems
