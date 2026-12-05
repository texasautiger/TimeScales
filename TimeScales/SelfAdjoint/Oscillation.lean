/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.Riccati

/-!
# Oscillation criteria (Bohner & Peterson, §4.2, second part)

Throughout, `T` is unbounded above (`sup T = ∞`).

## Main definitions

* `TimeScale.SelfAdjoint.IsGenZeroFrom T p x a t`: `t` is a generalized zero of `x` in `[a, ∞)`.
* `TimeScale.SelfAdjoint.IsOscillatory T p q a` (Definition 4.44, case `sup T = ∞`).

## Main statements

* `TimeScale.SelfAdjoint.wintner` (Theorem 4.45, Wintner's theorem).
* `TimeScale.SelfAdjoint.oscillatory_of_integral_ge` (Theorem 4.46),
  `TimeScale.SelfAdjoint.integral_lt_of_not_oscillatory`
  (Corollary 4.47), `TimeScale.SelfAdjoint.oscillatory_of_seq` (Corollary 4.50),
  `TimeScale.SelfAdjoint.oscillatory_of_seq_mu` (Theorem 4.51).
* `TimeScale.SelfAdjoint.exists_pos_solution_of_not_oscillatory`: a nonoscillatory equation has a
  solution
  that is positive on some `[t₀, ∞)`.

## Implementation notes

* Condition (4.23) is lost in the text extract. It is rebuilt from the proof of Theorem 4.46
  and from Corollaries 4.47 and 4.50 as
  `∫_{a₀}^{b₀} q(t) Δt ≥ p(a₀)/μ(a₀) + p(b₀)/μ(b₀)`.
* In Theorem 4.51 the limit (4.28), `lim_{k→∞} ∫_{t₁}^{t_k} q(t) Δt ≥ 1/μ(t₁)`, is stated as a
  lower bound for the lower limit (which allows the limit `+∞`). The book's proof of
  `z(t_k) → 0` treats only the case `z(t_k) ≥ 0`; the case `z(t_k) < 0` is also covered here.
* Definition 4.44 is stated for `sup T = ∞` only, which is the case used in the book.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

variable (T : TimeScale)

/-- `t` is a generalized zero of `x` in `[a, ∞)`. -/
def IsGenZeroFrom (p x : ℝ → ℝ) (a t : ℝ) : Prop :=
  t ∈ T ∧ a ≤ t ∧ (x t = 0 ∨ (a < t ∧ T.IsLeftScattered t ∧ p (T.ρ t) * x (T.ρ t) * x t < 0))

/-- **Definition 4.44** (`sup T = ∞`). (4.1) is *oscillatory* on `[a, ∞)` if every nontrivial
solution has infinitely many generalized zeros in `[a, ∞)`. -/
def IsOscillatory (p q : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, IsSolution T p q 0 x → (∃ t ∈ T, x t ≠ 0) → {t | IsGenZeroFrom T p x a t}.Infinite

variable {T}

/-- A function with `f^Δ ≤ 0` on `[a, b)` that is continuous at `b` satisfies `f(b) ≤ f(a)`. -/
theorem le_of_hasDeltaDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (hd : ∀ t ∈ T, a ≤ t → t < b → T.HasDeltaDerivAt f (f' t) t ∧ f' t ≤ 0)
    (hc : ContinuousWithinAt f (T : Set ℝ) b) : f b ≤ f a := by
  have key : ∀ ε > 0, ∀ t ∈ T, a ≤ t → t ≤ b → f t ≤ f a + ε * (t - a) := by
    intro ε hε
    refine T.induction_Icc ha (by simp) ?_ ?_ ?_
    · intro t ht hat htb _ hS
      have e := (hd t ht hat htb).1.apply_sigma ht
      rw [smul_eq_mul] at e
      have h1 : T.μ t * f' t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (T.mu_nonneg t) (hd t ht hat htb).2
      have h2 : ε * (t - a) ≤ ε * (T.σ t - a) :=
        mul_le_mul_of_nonneg_left (by linarith [T.le_sigma t]) hε.le
      rw [e]
      linarith
    · intro t ht hat htb hrd hS
      have hσ : T.σ t = t := hrd.2.1
      obtain ⟨hdt, hf'⟩ := hd t ht hat htb
      have hev := hdt ε hε
      rw [hσ, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      refine ⟨δ, hδ, fun s hs hts hsδ _ ↦ ?_⟩
      have h1 := hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith) hs
      rw [smul_eq_mul, Real.norm_eq_abs, abs_of_neg (by linarith : t - s < 0)] at h1
      have h2 := (abs_le.mp h1).1
      nlinarith
    · intro t ht hat htb hld hprev
      have hcont : ContinuousWithinAt f (T : Set ℝ) t := by
        rcases eq_or_lt_of_le htb with h | hlt
        · rw [h]
          exact hc
        · exact (hd t ht hat.le hlt).1.continuousWithinAt ht
      have : (𝓝[(T : Set ℝ) ∩ Iio t] t).NeBot :=
        (T.isLeftDense_iff_nhdsWithin_Iio_neBot ht).mp hld
      have h1 : Tendsto f (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 (f t)) :=
        hcont.tendsto.mono_left (nhdsWithin_mono t inter_subset_left)
      have h2 : Tendsto (fun s ↦ f a + ε * (s - a)) (𝓝[(T : Set ℝ) ∩ Iio t] t)
          (𝓝 (f a + ε * (t - a))) :=
        ((by fun_prop : Continuous (fun s : ℝ ↦ f a + ε * (s - a))).tendsto t).mono_left
          nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hat), self_mem_nhdsWithin] with s hs1 hs2
      exact hprev s hs2.1 (le_of_lt hs1) hs2.2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h := key (ε / (b - a + 1)) (div_pos hε (by linarith)) b hb hab le_rfl
  have h3 : ε / (b - a + 1) * (b - a) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- If (4.1) is not oscillatory on `[a, ∞)` and `p > 0`, it has a solution that is positive on
`[t₀, ∞)` for some `t₀ ≥ a`. -/
theorem exists_pos_solution_of_not_oscillatory {p q : ℝ → ℝ} (_hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hT : ∀ t, ∃ s ∈ T, t < s) {a : ℝ} (_ha : a ∈ T)
    (h : ¬IsOscillatory T p q a) :
    ∃ x t₀, IsSolution T p q 0 x ∧ t₀ ∈ T ∧ a ≤ t₀ ∧ ∀ t ∈ T, t₀ ≤ t → 0 < x t := by
  simp only [IsOscillatory, not_forall] at h
  obtain ⟨x, hx, -, hfin⟩ := h
  obtain ⟨B, hB⟩ := (Set.not_infinite.mp hfin).bddAbove
  obtain ⟨t₀, ht₀, hlt⟩ := hT (max a B)
  have hat₀ : a ≤ t₀ := (le_max_left a B).trans hlt.le
  have hnz : ∀ t ∈ T, t₀ ≤ t → ¬IsGenZeroFrom T p x a t := fun t _ h1 hz ↦ by
    have : t ≤ B := hB hz
    linarith [le_max_right a B]
  have hx0 : ∀ t ∈ T, t₀ ≤ t → x t ≠ 0 := fun t ht h1 h0 ↦
    hnz t ht h1 ⟨ht, hat₀.trans h1, Or.inl h0⟩
  have hcont := hx.1.continuousOn
  have key : ∀ t ∈ T, t₀ ≤ t → 0 < x t₀ * x t := by
    refine T.induction ht₀ (mul_self_pos.mpr (hx0 t₀ ht₀ le_rfl)) ?_ ?_ ?_
    · intro t ht h1 hrs hS
      have hσT := T.sigma_mem ht
      have h1' : t₀ ≤ T.σ t := h1.trans (T.le_sigma t)
      have hxσ := hx0 _ hσT h1'
      have hprod : 0 < p t * x t * x (T.σ t) := by
        by_contra hle
        rw [not_lt] at hle
        refine hnz _ hσT h1' ⟨hσT, hat₀.trans h1', Or.inr ⟨by linarith [hrs.2],
          T.isLeftScattered_sigma_of_isRightScattered hrs, ?_⟩⟩
        rw [T.rho_sigma_of_isRightScattered hrs]
        exact lt_of_le_of_ne hle
          (mul_ne_zero (mul_ne_zero (hp t ht).ne' (hx0 t ht h1)) hxσ)
      have hpt := hp t ht
      have hxx : 0 < x t * x (T.σ t) := by
        rw [mul_assoc] at hprod
        nlinarith
      have h3 := mul_pos hS hxx
      have h4 : 0 < x t * x t := mul_self_pos.mpr (hx0 t ht h1)
      have e : x t₀ * x t * (x t * x (T.σ t)) = x t₀ * x (T.σ t) * (x t * x t) := by ring
      rw [e] at h3
      nlinarith
    · intro t ht _ _ hS
      have hc : ContinuousWithinAt (fun s ↦ x t₀ * x s) (T : Set ℝ) t :=
        continuousWithinAt_const.mul (hcont t ht)
      have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, 0 < x t₀ * x s := hc.eventually (lt_mem_nhds hS)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      exact ⟨δ, hδ, fun s hs hts hsδ ↦
        hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith) hs⟩
    · intro t ht h1 hld hprev
      have := (T.isLeftDense_iff_nhdsWithin_Iio_neBot ht).mp hld
      have hlim : Tendsto (fun s ↦ x t₀ * x s) (𝓝[(T : Set ℝ) ∩ Iio t] t)
          (𝓝 (x t₀ * x t)) :=
        (continuousWithinAt_const.mul (hcont t ht)).tendsto.mono_left
          (nhdsWithin_mono t inter_subset_left)
      have hge : 0 ≤ x t₀ * x t := by
        refine ge_of_tendsto hlim ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h1), self_mem_nhdsWithin]
          with s hs1 hs2
        exact (hprev s hs2.1 (le_of_lt hs1) hs2.2).le
      exact lt_of_le_of_ne hge (mul_ne_zero (hx0 t₀ ht₀ le_rfl) (hx0 t ht h1.le)).symm
  refine ⟨fun s ↦ x t₀ * x s + 0 * x s, t₀, hx.linear_comb hx _ _, ht₀, hat₀,
    fun t ht h1 ↦ ?_⟩
  simpa using key t ht h1

/-- If `T` is unbounded above, `T^{κ²} = T`. -/
theorem mem_kappa2_of_unbounded (hT : ∀ t, ∃ s ∈ T, t < s) {t : ℝ} (ht : t ∈ T) :
    t ∈ kappa2 T := by
  obtain ⟨s, hs, hts⟩ := hT t
  obtain ⟨r, hr, hσr⟩ := hT (T.σ t)
  exact ⟨T.mem_kappa_of_lt ht hs hts, T.mem_kappa_of_lt (T.sigma_mem ht) hr hσr⟩

/-- (4.19) on `[t₀, ∞)` for a solution that is positive there. -/
theorem p_add_mu_mul_riccatiSubst_pos {p x : ℝ → ℝ} (hp : ∀ t ∈ T, 0 < p t)
    (hx : IsInD T p x) (hT : ∀ t, ∃ s ∈ T, t < s) {t₀ : ℝ}
    (hpos : ∀ t ∈ T, t₀ ≤ t → 0 < x t) {t : ℝ} (ht : t ∈ T) (h : t₀ ≤ t) :
    0 < p t + T.μ t * riccatiSubst T p x t := by
  rw [p_add_mu_mul_riccatiSubst ht (hx.1 t (mem_kappa2_of_unbounded hT ht).1) (hpos t ht h).ne']
  exact div_pos (mul_pos (hp t ht) (hpos _ (T.sigma_mem ht) (h.trans (T.le_sigma t))))
    (hpos t ht h)

/-- Integrated Riccati inequality: if `x > 0` solves (4.1) on `[t₀, ∞)` and `z = p x^Δ / x`,
then for `t₀ ≤ s < t`, `z(t) + ∫_s^t q Δτ ≤ p(s) z(s) / (p(s) + μ(s) z(s))`. -/
theorem riccati_integral_le {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hT : ∀ t, ∃ s ∈ T, t < s) (hx : IsSolution T p q 0 x) {t₀ : ℝ}
    (hpos : ∀ t ∈ T, t₀ ≤ t → 0 < x t) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) (hs₀ : t₀ ≤ s)
    (hst : s < t) :
    riccatiSubst T p x t + T.deltaIntegral q s t ≤
      p s * riccatiSubst T p x s / (p s + T.μ s * riccatiSubst T p x s) := by
  have hP := fun r hr h ↦ p_add_mu_mul_riccatiSubst_pos hp hx.1 hT hpos (t := r) hr h
  have hH : ∀ r ∈ T, t₀ ≤ r →
      T.HasDeltaDerivAt (fun r ↦ riccatiSubst T p x r + T.deltaIntegral q s r)
        (-(riccatiSubst T p x r ^ 2 / (p r + T.μ r * riccatiSubst T p x r))) r := by
    intro r hr h
    convert (hasDeltaDerivAt_riccatiSubst_of_isSolution hyp hx (mem_kappa2_of_unbounded hT hr)
      (hpos r hr h).ne' (hpos _ (T.sigma_mem hr) (h.trans (T.le_sigma r))).ne').add
      (T.hasDeltaDerivAt_deltaIntegral hyp.rdContinuous_q hs hr) using 1
    ring
  have hσs := T.sigma_mem hs
  have hmono := le_of_hasDeltaDerivAt_nonpos
    (f' := fun r ↦ -(riccatiSubst T p x r ^ 2 / (p r + T.μ r * riccatiSubst T p x r)))
    hσs ht (T.sigma_le_of_lt ht hst)
    (fun r hr h1 _ ↦ ⟨hH r hr (hs₀.trans ((T.le_sigma s).trans h1)),
      neg_nonpos.mpr (div_nonneg (sq_nonneg _)
        (hP r hr (hs₀.trans ((T.le_sigma s).trans h1))).le)⟩)
    ((hH t ht (by linarith)).continuousWithinAt ht)
  have e := (hH s hs hs₀).apply_sigma hs
  simp only [T.deltaIntegral_self, add_zero, smul_eq_mul] at e hmono
  rw [e] at hmono
  have hPs := (hP s hs hs₀).ne'
  refine hmono.trans (le_of_eq ?_)
  have hc := div_mul_cancel₀ (riccatiSubst T p x s ^ 2) hPs
  rw [eq_div_iff hPs]
  linear_combination (-T.μ s) * hc

/-- The key estimate of Theorem 4.46: if `x > 0` solves (4.1) on `[t₀, ∞)`, then
`∫_{a₀}^{b₀} q Δt < p(a₀)/μ(a₀) + p(b₀)/μ(b₀)` for right-scattered `t₀ ≤ a₀ < b₀`. -/
theorem integral_lt_of_pos_solution {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hT : ∀ t, ∃ s ∈ T, t < s) (hx : IsSolution T p q 0 x) {t₀ : ℝ}
    (hpos : ∀ t ∈ T, t₀ ≤ t → 0 < x t) {a₀ b₀ : ℝ} (ha₀ : a₀ ∈ T) (hb₀ : b₀ ∈ T)
    (h1 : t₀ ≤ a₀) (h2 : a₀ < b₀) (hμa : 0 < T.μ a₀) (hμb : 0 < T.μ b₀) :
    T.deltaIntegral q a₀ b₀ < p a₀ / T.μ a₀ + p b₀ / T.μ b₀ := by
  have hle := riccati_integral_le hyp hp hT hx hpos ha₀ hb₀ h1 h2
  have hPa := p_add_mu_mul_riccatiSubst_pos hp hx.1 hT hpos ha₀ h1
  have hPb := p_add_mu_mul_riccatiSubst_pos hp hx.1 hT hpos hb₀ (h1.trans h2.le)
  have hpa := hp a₀ ha₀
  have i1 : p a₀ * riccatiSubst T p x a₀ / (p a₀ + T.μ a₀ * riccatiSubst T p x a₀) <
      p a₀ / T.μ a₀ := by
    rw [div_lt_div_iff₀ hPa hμa]
    nlinarith [mul_pos hpa hpa]
  have i2 : 0 < (p b₀ + T.μ b₀ * riccatiSubst T p x b₀) / T.μ b₀ := div_pos hPb hμb
  have e : (p b₀ + T.μ b₀ * riccatiSubst T p x b₀) / T.μ b₀ =
      p b₀ / T.μ b₀ + riccatiSubst T p x b₀ := by
    field_simp
  linarith

/-- **Theorem 4.45** (Wintner's theorem). Let `sup T = ∞`, `a ∈ T`, `μ(t) ≥ K > 0` and
`0 < p(t) ≤ M` on `[a, ∞)`, and `∫_a^∞ q(t) Δt = ∞`. Then (4.1) is oscillatory on `[a, ∞)`. -/
theorem wintner {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hT : ∀ t, ∃ s ∈ T, t < s) {a : ℝ}
    (ha : a ∈ T) {K M : ℝ} (hK : 0 < K) (hμ : ∀ t ∈ T, a ≤ t → K ≤ T.μ t)
    (hp : ∀ t ∈ T, 0 < p t) (hpM : ∀ t ∈ T, a ≤ t → p t ≤ M)
    (hq : ∀ C : ℝ, ∃ t₁ ∈ T, ∀ t ∈ T, t₁ ≤ t → C ≤ T.deltaIntegral q a t) :
    IsOscillatory T p q a := by
  by_contra hosc
  obtain ⟨x, t₀, hx, ht₀, hat₀, hpos⟩ := exists_pos_solution_of_not_oscillatory hyp hp hT ha hosc
  obtain ⟨t₁, -, hC⟩ :=
    hq (riccatiSubst T p x t₀ + M / K + T.deltaIntegral q a t₀ + 1)
  obtain ⟨t, ht, hlt⟩ := hT (max t₀ t₁)
  have h1 : t₀ < t := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 := hC t ht ((le_max_right _ _).trans hlt.le)
  have hle := riccati_integral_le hyp hp hT hx hpos ht₀ ht le_rfl h1
  have hadd := T.deltaIntegral_add_adjacent hyp.rdContinuous_q ha ht₀ ht
  have hP₀ := p_add_mu_mul_riccatiSubst_pos hp hx.1 hT hpos ht₀ le_rfl
  have hPt := p_add_mu_mul_riccatiSubst_pos hp hx.1 hT hpos ht h1.le
  have hw : p t₀ * riccatiSubst T p x t₀ / (p t₀ + T.μ t₀ * riccatiSubst T p x t₀) ≤
      riccatiSubst T p x t₀ := by
    rw [div_le_iff₀ hP₀]
    nlinarith [mul_nonneg (T.mu_nonneg t₀) (sq_nonneg (riccatiSubst T p x t₀))]
  have hμt := hμ t ht (hat₀.trans h1.le)
  have hpt := hp t ht
  have hMt := hpM t ht (hat₀.trans h1.le)
  have hzt : -(M / K) < riccatiSubst T p x t := by
    rw [neg_lt, lt_div_iff₀ hK]
    rcases le_or_gt 0 (riccatiSubst T p x t) with hz | hz
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hμt) (neg_nonneg.2 hz.le)]
  linarith

/-- **Theorem 4.46.** Let `sup T = ∞`, `p > 0`, `a ∈ T`. Suppose that for each `t₀ ≥ a` there
are `a₀ ≥ t₀` and `b₀ > a₀` in `T`, both right-scattered, with (4.23)
`∫_{a₀}^{b₀} q(t) Δt ≥ p(a₀)/μ(a₀) + p(b₀)/μ(b₀)`. Then (4.1) is oscillatory on `[a, ∞)`. -/
theorem oscillatory_of_integral_ge {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hT : ∀ t, ∃ s ∈ T, t < s) (hp : ∀ t ∈ T, 0 < p t) {a : ℝ} (ha : a ∈ T)
    (h : ∀ t₀ ∈ T, a ≤ t₀ → ∃ a₀ ∈ T, ∃ b₀ ∈ T, t₀ ≤ a₀ ∧ a₀ < b₀ ∧ 0 < T.μ a₀ ∧ 0 < T.μ b₀ ∧
      p a₀ / T.μ a₀ + p b₀ / T.μ b₀ ≤ T.deltaIntegral q a₀ b₀) :
    IsOscillatory T p q a := by
  by_contra hosc
  obtain ⟨x, t₀, hx, ht₀, hat₀, hpos⟩ := exists_pos_solution_of_not_oscillatory hyp hp hT ha hosc
  obtain ⟨a₀, ha₀, b₀, hb₀, h1, h2, hμa, hμb, hint⟩ := h t₀ ht₀ hat₀
  exact absurd hint
    (not_le.mpr (integral_lt_of_pos_solution hyp hp hT hx hpos ha₀ hb₀ h1 h2 hμa hμb))

/-- **Corollary 4.47.** Let `a ∈ T`, `p > 0`, `sup T = ∞`. If (4.1) is nonoscillatory on
`[a, ∞)`, there is `t₀ ≥ a` such that `∫_{a₀}^{b₀} q(t) Δt < p(a₀)/μ(a₀) + p(b₀)/μ(b₀)` for all
right-scattered `t₀ ≤ a₀ < b₀`. -/
theorem integral_lt_of_not_oscillatory {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hT : ∀ t, ∃ s ∈ T, t < s) (hp : ∀ t ∈ T, 0 < p t) {a : ℝ} (ha : a ∈ T)
    (h : ¬IsOscillatory T p q a) :
    ∃ t₀ ∈ T, a ≤ t₀ ∧ ∀ a₀ ∈ T, ∀ b₀ ∈ T, t₀ ≤ a₀ → a₀ < b₀ → 0 < T.μ a₀ → 0 < T.μ b₀ →
      T.deltaIntegral q a₀ b₀ < p a₀ / T.μ a₀ + p b₀ / T.μ b₀ := by
  obtain ⟨x, t₀, hx, ht₀, hat₀, hpos⟩ := exists_pos_solution_of_not_oscillatory hyp hp hT ha h
  exact ⟨t₀, ht₀, hat₀, fun a₀ ha₀ b₀ hb₀ h1 h2 hμa hμb ↦
    integral_lt_of_pos_solution hyp hp hT hx hpos ha₀ hb₀ h1 h2 hμa hμb⟩

/-- **Corollary 4.50.** Let `p > 0` and let `(t_k)` be a strictly increasing sequence in `T` with
`t_k → ∞`, `μ(t_k) ≥ K > 0` and `0 < p(t_k) ≤ M`. If (4.27) `∫_{t₁}^{t_k} q(t) Δt → ∞`, then
(4.1) is oscillatory on `[t₁, ∞)`. -/
theorem oscillatory_of_seq {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hT : ∀ t, ∃ s ∈ T, t < s) (hp : ∀ t ∈ T, 0 < p t) {τ : ℕ → ℝ} (hτT : ∀ k, τ k ∈ T)
    (hτ : StrictMono τ) (hτ_top : Tendsto τ atTop atTop) {K M : ℝ} (hK : 0 < K)
    (hμ : ∀ k, K ≤ T.μ (τ k)) (hpM : ∀ k, p (τ k) ≤ M)
    (hq : Tendsto (fun k ↦ T.deltaIntegral q (τ 0) (τ k)) atTop atTop) :
    IsOscillatory T p q (τ 0) := by
  refine oscillatory_of_integral_ge hyp hT hp (hτT 0) fun t₀ _ _ ↦ ?_
  obtain ⟨k₀, hk₀⟩ := (hτ_top.eventually (eventually_ge_atTop t₀)).exists
  obtain ⟨k₁, hk₁, hk₀₁⟩ := ((hq.eventually (eventually_ge_atTop
    (T.deltaIntegral q (τ 0) (τ k₀) + 2 * (M / K)))).and (eventually_gt_atTop k₀)).exists
  have hadd := T.deltaIntegral_add_adjacent hyp.rdContinuous_q (hτT 0) (hτT k₀) (hτT k₁)
  have hb : ∀ k, p (τ k) / T.μ (τ k) ≤ M / K := fun k ↦ by
    have hμk := hμ k
    have hpk := hp _ (hτT k)
    rw [div_le_div_iff₀ (hK.trans_le hμk) hK]
    nlinarith [hpM k]
  refine ⟨τ k₀, hτT k₀, τ k₁, hτT k₁, hk₀, hτ hk₀₁, hK.trans_le (hμ k₀),
    hK.trans_le (hμ k₁), ?_⟩
  linarith [hb k₀, hb k₁]

/-- **Theorem 4.51.** Let `a ∈ T`, `sup T = ∞`. Suppose that for every `t₀ ≥ a` there is a
strictly increasing sequence `(t_k)` in `[t₀, ∞)` with `t_k → ∞`, `0 < K₁ ≤ μ(t_k) ≤ K₂`, and
(4.28) `lim_{k→∞} ∫_{t₁}^{t_k} q(t) Δt ≥ 1/μ(t₁)`. Then (4.26) `x^ΔΔ + q x^σ = 0` is
oscillatory on `[a, ∞)`. -/
theorem oscillatory_of_seq_mu {q : ℝ → ℝ} (hq : T.IsRdContinuous q) (hT : ∀ t, ∃ s ∈ T, t < s)
    {a : ℝ} (ha : a ∈ T)
    (h : ∀ t₀ ∈ T, a ≤ t₀ → ∃ (τ : ℕ → ℝ) (K₁ K₂ : ℝ), (∀ k, τ k ∈ T) ∧ t₀ ≤ τ 0 ∧
      StrictMono τ ∧ Tendsto τ atTop atTop ∧ 0 < K₁ ∧ (∀ k, K₁ ≤ T.μ (τ k) ∧ T.μ (τ k) ≤ K₂) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, 1 / T.μ (τ 0) - ε ≤ T.deltaIntegral q (τ 0) (τ k)) :
    IsOscillatory T 1 q a := by
  have hyp : SelfAdjointHyp T 1 q := ⟨isRdContinuous_const T 1, hq, fun _ _ ↦ one_ne_zero,
    by simpa using isRdContinuous_const T (1 : ℝ)⟩
  have hp : ∀ t ∈ T, 0 < (1 : ℝ → ℝ) t := fun _ _ ↦ one_pos
  by_contra hosc
  obtain ⟨x, t₀, hx, ht₀, hat₀, hpos⟩ := exists_pos_solution_of_not_oscillatory hyp hp hT ha hosc
  obtain ⟨τ, K₁, K₂, hτT, hτ0, hτ, -, hK₁, hμ, hlim⟩ := h t₀ ht₀ hat₀
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, z = fun k ↦ riccatiSubst T 1 x (τ k) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ, m = fun k ↦ T.μ (τ k) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun k ↦ z k ^ 2 / (1 + m k * z k) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℕ → ℝ, I = fun k ↦ T.deltaIntegral q (τ 0) (τ k) := ⟨_, rfl⟩
  have hτ₀ : ∀ k, t₀ ≤ τ k := fun k ↦ hτ0.trans (hτ.monotone (Nat.zero_le k))
  have hmpos : ∀ k, 0 < m k := fun k ↦ by rw [hm]; exact hK₁.trans_le (hμ k).1
  have hmK : ∀ k, K₁ ≤ m k := fun k ↦ by rw [hm]; exact (hμ k).1
  have hP : ∀ k, 0 < 1 + m k * z k := fun k ↦ by
    have := p_add_mu_mul_riccatiSubst_pos hp hx.1 hT hpos (hτT k) (hτ₀ k)
    rw [hm, hz]
    simpa using this
  have hFnn : ∀ k, 0 ≤ F k := fun k ↦ by rw [hF]; exact div_nonneg (sq_nonneg _) (hP k).le
  -- the integrated Riccati inequality between `τ j < τ k`
  have hstep : ∀ j k, j < k → z k + (I k - I j) ≤ z j - m j * F j := by
    intro j k hjk
    have h1 := riccati_integral_le hyp hp hT hx hpos (hτT j) (hτT k) (hτ₀ j) (hτ hjk)
    have hadd := T.deltaIntegral_add_adjacent hq (hτT 0) (hτT j) (hτT k)
    have hPj := hP j
    have e : z j - m j * F j = z j / (1 + m j * z j) := by
      have hc := div_mul_cancel₀ (z j ^ 2) hPj.ne'
      rw [hF, eq_div_iff hPj.ne']
      linear_combination (-m j) * hc
    rw [e, hI]
    rw [hz, hm] at hPj ⊢
    simp only [Pi.one_apply, one_mul] at h1 hPj ⊢
    linarith
  -- partial sums of `μ F` along the sequence
  have hsum : ∀ k, z k + I k + ∑ j ∈ Finset.range k, m j * F j ≤ z 0 := by
    intro k
    induction k with
    | zero => simp [hI]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep k (k + 1) (Nat.lt_succ_self k)]
  have hzlow : ∀ k, -(1 / K₁) < z k := fun k ↦ by
    have h1 := hP k
    have h2 := hmK k
    rw [neg_lt, lt_div_iff₀ hK₁]
    rcases le_or_gt 0 (z k) with h3 | h3
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 h3.le)]
  obtain ⟨N, hN⟩ := (eventually_atTop.mp (hlim 1 one_pos))
  have hIN : ∀ k, N ≤ k → 1 / m 0 - 1 ≤ I k := fun k hk ↦ by
    rw [hI, hm]
    exact hN k hk
  have hbound : ∀ n, ∑ j ∈ Finset.range n, m j * F j ≤ z 0 + 1 / K₁ - (1 / m 0 - 1) := by
    intro n
    have hn := hsum (max n N)
    have hle : ∑ j ∈ Finset.range n, m j * F j ≤ ∑ j ∈ Finset.range (max n N), m j * F j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left n N))
        (fun j _ _ ↦ mul_nonneg (hmpos j).le (hFnn j))
    linarith [hIN (max n N) (le_max_right n N), hzlow (max n N)]
  have hsummable : Summable fun j ↦ m j * F j :=
    summable_of_sum_range_le (fun j ↦ mul_nonneg (hmpos j).le (hFnn j)) hbound
  have hmF := hsummable.tendsto_atTop_zero
  -- `z(τ_k)` is eventually `> -ε`
  have hzε : ∀ ε > 0, ∀ᶠ k in atTop, -ε < z k := by
    intro ε hε
    filter_upwards [hmF.eventually (gt_mem_nhds (mul_pos hK₁ (mul_pos hε hε)))] with k hk
    rcases le_or_gt 0 (z k) with h0 | h0
    · linarith
    · have hFk : F k < ε * ε := by
        have : K₁ * F k ≤ m k * F k := mul_le_mul_of_nonneg_right (hmK k) (hFnn k)
        nlinarith
      have hz2 : z k ^ 2 ≤ F k := by
        rw [hF]
        simp only
        rw [le_div_iff₀ (hP k)]
        nlinarith [hmpos k, sq_nonneg (z k), mul_nonneg (hmpos k).le (sq_nonneg (z k))]
      nlinarith
  -- conclusion
  have hP0 := hP 0
  obtain ⟨w, hw⟩ : ∃ w, w = z 0 / (1 + m 0 * z 0) := ⟨_, rfl⟩
  have hgap : 0 < 1 / m 0 - w := by
    have e : 1 / m 0 - w = 1 / (m 0 * (1 + m 0 * z 0)) := by
      have := (hmpos 0).ne'
      have := hP0.ne'
      rw [hw]
      field_simp
      ring
    rw [e]
    exact one_div_pos.mpr (mul_pos (hmpos 0) hP0)
  have hk1 : ∀ k, 0 < k → z k + I k ≤ w := fun k hk ↦ by
    have h1 := hstep 0 k hk
    have hI0 : I 0 = 0 := by rw [hI]; exact T.deltaIntegral_self _ _
    have e : z 0 - m 0 * F 0 = w := by
      have hc := div_mul_cancel₀ (z 0 ^ 2) hP0.ne'
      rw [hw, hF, eq_div_iff hP0.ne']
      linear_combination (-m 0) * hc
    linarith
  obtain ⟨k, hk⟩ := ((hlim ((1 / m 0 - w) / 3) (by linarith)).and
    ((hzε ((1 / m 0 - w) / 3) (by linarith)).and (eventually_gt_atTop 0))).exists
  have h1 := hk1 k hk.2.2
  have h2 : 1 / m 0 - (1 / m 0 - w) / 3 ≤ I k := by
    have := hk.1
    rw [hm] at this ⊢
    rw [hI]
    exact this
  linarith [hk.2.1]

end TimeScale.SelfAdjoint
