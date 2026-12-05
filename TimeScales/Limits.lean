/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.DeltaIntegral

/-!
# The Intermediate Value Theorem and L'Hôpital's Rules on Time Scales

This file formalizes results from Section 1.7 of Bohner and Peterson,
*Dynamic Equations on Time Scales: An Introduction with Applications* (2001).
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

/-- The filter of points of `T` approaching a finite point from the left. -/
def leftLimitFilter (T : TimeScale) (t₀ : ℝ) : Filter ℝ :=
  𝓝[(T : Set ℝ) ∩ Iio t₀] t₀

/-- The filter of points of `T` tending to `+∞`. -/
def atTopFilter (T : TimeScale) : Filter ℝ :=
  atTop ⊓ 𝓟 (T : Set ℝ)

/-- A left-dense point determines a nontrivial left-limit filter. -/
theorem leftLimitFilter_neBot {T : TimeScale} {t₀ : ℝ} (hld : T.IsLeftDense t₀) :
    (T.leftLimitFilter t₀).NeBot :=
  (T.isLeftDense_iff_nhdsWithin_Iio_neBot hld.mem).mp hld

/-- Eventually, points in a finite left-limit filter lie in the time scale. -/
theorem eventually_mem_leftLimitFilter (T : TimeScale) (t₀ : ℝ) :
    ∀ᶠ t in T.leftLimitFilter t₀, t ∈ T := by
  change ∀ᶠ t in 𝓝[(T : Set ℝ) ∩ Iio t₀] t₀, t ∈ T
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ht.1

/-- A finite left-limit filter is cofinal with respect to its own points. -/
theorem leftLimitFilter_cofinal {T : TimeScale} {t₀ : ℝ} :
    ∀ᶠ s in T.leftLimitFilter t₀, ∀ᶠ t in T.leftLimitFilter t₀, s < t := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact nhdsWithin_le_nhds (Ioi_mem_nhds hs.2)

/-- If `T` is unbounded above, its `atTop` filter is nontrivial. -/
theorem atTopFilter_neBot {T : TimeScale} (hT : ¬BddAbove (T : Set ℝ)) :
    (T.atTopFilter).NeBot := by
  rw [atTopFilter, inf_principal_neBot_iff]
  intro U hU
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp hU
  obtain ⟨t, htT, hat⟩ := not_bddAbove_iff.mp hT a
  exact ⟨t, ha t hat.le, htT⟩

/-- The `atTop` filter on a time scale is supported on that time scale. -/
theorem eventually_mem_atTopFilter (T : TimeScale) :
    ∀ᶠ t in T.atTopFilter, t ∈ T :=
  mem_inf_of_right (mem_principal_self _)

/-- The `atTop` filter is cofinal with respect to its own points. -/
theorem atTopFilter_cofinal (T : TimeScale) :
    ∀ᶠ s in T.atTopFilter, ∀ᶠ t in T.atTopFilter, s < t :=
  Filter.Eventually.of_forall fun s ↦ (eventually_gt_atTop s).filter_mono inf_le_left

private theorem leftLimit_eventually_between_intervals {T : TimeScale} {t₀ : ℝ}
    {p : ℝ → Prop} (hp : ∀ᶠ t in T.leftLimitFilter t₀, p t) :
    ∀ᶠ s in T.leftLimitFilter t₀, ∀ᶠ t in T.leftLimitFilter t₀,
      s < t ∧ ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, p τ := by
  change ∀ᶠ t in 𝓝[(T : Set ℝ) ∩ Iio t₀] t₀, p t at hp
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hp
  obtain ⟨δ, hδ, hp⟩ := hp
  have hcutoff : ∀ᶠ s in T.leftLimitFilter t₀, t₀ - δ / 2 < s := by
    change ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Iio t₀] t₀, t₀ - δ / 2 < s
    exact nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
  have hbelow : ∀ᶠ t in T.leftLimitFilter t₀, t ∈ T ∧ t < t₀ := by
    change ∀ᶠ t in 𝓝[(T : Set ℝ) ∩ Iio t₀] t₀, t ∈ T ∧ t < t₀
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨ht.1, ht.2⟩
  filter_upwards [hcutoff, leftLimitFilter_cofinal (T := T) (t₀ := t₀)] with s hs hcofinal
  filter_upwards [hcofinal, hbelow] with t hst ht
  refine ⟨hst, ?_⟩
  intro τ hτ
  have hτt₀ : τ < t₀ := hτ.2.2.trans ht.2
  have hdist : dist τ t₀ < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτt₀.le)]
    linarith [hs, hτ.2.1]
  exact hp hdist ⟨hτ.1, hτt₀⟩

private theorem atTop_eventually_between_intervals {T : TimeScale}
    {p : ℝ → Prop} (hp : ∀ᶠ t in T.atTopFilter, p t) :
    ∀ᶠ s in T.atTopFilter, ∀ᶠ t in T.atTopFilter,
      s < t ∧ ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, p τ := by
  have hp' : ∀ᶠ t in atTop, t ∈ T → p t := by
    simpa [atTopFilter, eventually_inf_principal] using hp
  rw [eventually_atTop] at hp'
  obtain ⟨a, hp'⟩ := hp'
  have hcutoff : ∀ᶠ s in T.atTopFilter, a ≤ s :=
    (eventually_ge_atTop a).filter_mono inf_le_left
  filter_upwards [hcutoff, atTopFilter_cofinal T] with s hs hcofinal
  filter_upwards [hcofinal] with t hst
  refine ⟨hst, ?_⟩
  intro τ hτ
  exact hp' τ (hs.trans hτ.2.1) hτ.1

private theorem intermediateValue_of_endpoint_signs (T : TimeScale) {x : ℝ → ℝ}
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a < b)
    (hxa : x a < 0) (hxb : 0 < x b) (hxc : ContinuousOn x (T : Set ℝ)) :
    ∃ c ∈ T, a ≤ c ∧ c < b ∧ (x c = 0 ∨ x c * x (T.σ c) < 0) := by
  let A : Set ℝ := {t | t ∈ T ∧ a ≤ t ∧ t ≤ b ∧ x t < 0}
  have haA : a ∈ A := by simp [A, ha, hxa, hab.le]
  have hA : A.Nonempty := ⟨a, haA⟩
  have hAbdd : BddAbove A := by
    refine ⟨b, fun t ht ↦ ?_⟩
    change t ∈ T ∧ a ≤ t ∧ t ≤ b ∧ x t < 0 at ht
    exact ht.2.2.1
  let c := sSup A
  have hccl : c ∈ closure A := csSup_mem_closure hA hAbdd
  have hcT : c ∈ T := by
    have hsub : A ⊆ (T : Set ℝ) := by
      intro t ht
      change t ∈ T ∧ a ≤ t ∧ t ≤ b ∧ x t < 0 at ht
      exact ht.1
    exact closure_minimal hsub T.isClosed hccl
  have hac : a ≤ c := le_csSup hAbdd haA
  have hcb : c ≤ b := csSup_le hA (fun t ht ↦ by
    change t ∈ T ∧ a ≤ t ∧ t ≤ b ∧ x t < 0 at ht
    exact ht.2.2.1)
  have hnotb : c < b := by
    by_contra h
    have hcb' : c = b := le_antisymm hcb (le_of_not_gt h)
    have hpos : ∀ᶠ s in 𝓝[T] b, 0 < x s :=
      (hxc b hb).tendsto.eventually (Ioi_mem_nhds hxb)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos
    obtain ⟨δ, hδ, hpos⟩ := hpos
    have hnear : b - δ < sSup A := by
      change b - δ < c
      rw [hcb']
      linarith
    obtain ⟨s, hsA, hsc⟩ := exists_lt_of_lt_csSup hA hnear
    rcases hsA with ⟨hsT, has, hsb, hxs⟩
    have hdist : dist s b < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsb)]
      linarith
    exact not_lt_of_ge hxs.le (hpos hdist hsT)
  have hcx : x c ≤ 0 := by
    by_contra h
    have hpos : 0 < x c := lt_of_not_ge h
    have hev : ∀ᶠ s in 𝓝[T] c, 0 < x s :=
      (hxc c hcT).tendsto.eventually (Ioi_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hev⟩ := hev
    have hnear : c - δ < sSup A := by
      change sSup A - δ < sSup A
      linarith
    obtain ⟨s, hsA, hsc⟩ := exists_lt_of_lt_csSup hA hnear
    have hle : s ≤ c := le_csSup hAbdd hsA
    rcases hsA with ⟨hsT, has, hsb, hxs⟩
    have hdist : dist s c < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
    exact not_lt_of_ge hxs.le (hev hdist hsT)
  rcases eq_or_lt_of_le hcx with hzero | hneg
  · exact ⟨c, hcT, hac, hnotb, Or.inl hzero⟩
  · have hnotrd : ¬T.IsRightDense c := by
      intro hrd
      have hfilter : (𝓝[(T : Set ℝ) ∩ Ioi c] c).NeBot :=
        (T.isRightDense_iff_nhdsWithin_Ioi_neBot hcT).mp hrd
      have hnegEvent : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi c] c, x s < 0 :=
        ((hxc c hcT).tendsto.mono_left (nhdsWithin_mono c inter_subset_left)).eventually
          (Iio_mem_nhds hneg)
      have hT : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi c] c, s ∈ T ∧ c < s :=
        self_mem_nhdsWithin
      have hbelow : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi c] c, s < b :=
        nhdsWithin_le_nhds (Iio_mem_nhds hnotb)
      obtain ⟨s, ⟨⟨hsT, hcs⟩, ⟨hxs, hsb⟩⟩⟩ :=
        @Filter.Eventually.exists ℝ
          (fun s ↦ (s ∈ T ∧ c < s) ∧ (x s < 0 ∧ s < b))
          (𝓝[(T : Set ℝ) ∩ Ioi c] c) hfilter (hT.and (hnegEvent.and hbelow))
      have hsA : s ∈ A := ⟨hsT, hac.trans hcs.le, hsb.le, hxs⟩
      exact (not_lt_of_ge (le_csSup hAbdd hsA)) hcs
    have hrs : T.IsRightScattered c := by
      rcases T.isRightScattered_or_isRightDense_or_isGreatest hcT with hrs | hrd | hmax
      · exact hrs
      · exact (hnotrd hrd).elim
      · exact absurd (hmax.2 hb) (not_le_of_gt hnotb)
    have hσlt : c < T.σ c := hrs.lt_sigma
    have hσle : T.σ c ≤ b := T.sigma_le_of_lt hb hnotb
    have hσnonneg : 0 ≤ x (T.σ c) := by
      by_contra h
      have hxs : x (T.σ c) < 0 := lt_of_not_ge h
      have hσmem : T.σ c ∈ A := ⟨T.sigma_mem hcT, hac.trans (T.le_sigma c), hσle, hxs⟩
      have hle : T.σ c ≤ c := le_csSup hAbdd hσmem
      exact (not_lt_of_ge hle) hσlt
    by_cases hσb : T.σ c < b
    · by_cases hσzero : x (T.σ c) = 0
      · exact ⟨T.σ c, T.sigma_mem hcT, hac.trans (T.le_sigma c), hσb, Or.inl hσzero⟩
      · have hσpos : 0 < x (T.σ c) := lt_of_le_of_ne hσnonneg (Ne.symm hσzero)
        exact ⟨c, hcT, hac, hnotb, Or.inr (mul_neg_of_neg_of_pos hneg hσpos)⟩
    · have hσeq : T.σ c = b := le_antisymm hσle (le_of_not_gt hσb)
      exact ⟨c, hcT, hac, hnotb, Or.inr (by
        simpa [hσeq] using mul_neg_of_neg_of_pos hneg hxb)⟩

/-- **Intermediate Value Theorem on Time Scales** (Bohner & Peterson, Theorem 1.115).
If a continuous function changes sign between `a` and `b`, then it vanishes at a point of
`T` or changes sign across a forward jump. -/
theorem intermediateValue (T : TimeScale) {x : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn x (T : Set ℝ)) (ha : a ∈ T) (hb : b ∈ T)
    (hab : a < b) (hsign : x a * x b < 0) :
    ∃ c ∈ T, a ≤ c ∧ c < b ∧ (x c = 0 ∨ x c * x (T.σ c) < 0) := by
  by_cases hxa : x a < 0
  · exact intermediateValue_of_endpoint_signs T ha hb hab hxa
      (by nlinarith [hsign]) hcont
  · have hxa0 : 0 ≤ x a := le_of_not_gt hxa
    have hxa_ne : x a ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hsign
      exact (lt_irrefl 0) hsign
    have hxa' : 0 < x a := lt_of_le_of_ne hxa0 (Ne.symm hxa_ne)
    have hxb' : x b < 0 := by
      by_contra hn
      have hxb0 : 0 ≤ x b := le_of_not_gt hn
      have hprod : 0 ≤ x a * x b := mul_nonneg hxa0 hxb0
      linarith
    obtain ⟨c, hcT, hac, hcb, hresult⟩ :=
      intermediateValue_of_endpoint_signs T ha hb hab
        (by change -(x a) < 0; linarith)
        (by change 0 < -(x b); linarith) (hcont.neg)
    refine ⟨c, hcT, hac, hcb, ?_⟩
    rcases hresult with hz | hprod
    · change -(x c) = 0 at hz
      exact Or.inl (by linarith)
    · right
      change (-(x c)) * (-(x (T.σ c))) < 0 at hprod
      nlinarith [hprod]

section LHopitalZeroZero

variable {T : TimeScale} {l : Filter ℝ} [NeBot l]
variable {f g f' g' : ℝ → ℝ}

/-- **L'Hôpital's Rule, zero-over-zero form** (Bohner & Peterson, Theorem 1.119):
if the derivative quotient is eventually between `α` and `β` on every integration interval
near an endpoint, then so is the function quotient. -/
theorem lhopital_zero_zero_sandwich {α β : ℝ}
    (hf'rd : T.IsRdContinuous f') (hg'rd : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hf0 : Tendsto f l (𝓝 0)) (hg0 : Tendsto g l (𝓝 0))
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hstart : ∀ᶠ s in l, 0 < g s)
    (hg'neg : ∀ t ∈ T.kappa, g' t < 0)
    (hbound : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t,
        α ≤ f' τ / g' τ ∧ f' τ / g' τ ≤ β) :
    ∀ᶠ s in l, α ≤ f s / g s ∧ f s / g s ≤ β := by
  filter_upwards [hsupport, hstart, hbound] with s hsT hgs htail
  have hlow : ∀ᶠ t in l, f t - f s ≤ α * (g t - g s) := by
    filter_upwards [hsupport, htail] with t htT htail
    rcases htail with ⟨hst, hratio⟩
    have hle : ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, f' τ ≤ α * g' τ := by
      intro τ hτ
      have hτκ : τ ∈ T.kappa := T.mem_kappa_of_lt hτ.1 htT hτ.2.2
      have hratio := hratio τ hτ
      have hgn := hg'neg τ hτκ
      have hmul := mul_le_mul_of_nonpos_right hratio.1 (le_of_lt hgn)
      have hcancel : (f' τ / g' τ) * g' τ = f' τ :=
        div_mul_cancel₀ _ (ne_of_lt hgn)
      calc
        f' τ = (f' τ / g' τ) * g' τ := hcancel.symm
        _ ≤ α * g' τ := hmul
    have hmono := T.deltaIntegral_mono hf'rd (IsRdContinuous.const_mul α hg'rd)
      hsT htT hst.le hle
    have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hf'rd hdf hsT htT
    have hgtc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hg'rd hdg hsT htT
    calc
      f t - f s = T.deltaIntegral f' s t := hftc.symm
      _ ≤ T.deltaIntegral (fun τ ↦ α * g' τ) s t := hmono
      _ = α * T.deltaIntegral g' s t := T.deltaIntegral_const_mul α g' s t
      _ = α * (g t - g s) := by rw [hgtc]
  have hup : ∀ᶠ t in l, β * (g t - g s) ≤ f t - f s := by
    filter_upwards [hsupport, htail] with t htT htail
    rcases htail with ⟨hst, hratio⟩
    have hle : ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, β * g' τ ≤ f' τ := by
      intro τ hτ
      have hτκ : τ ∈ T.kappa := T.mem_kappa_of_lt hτ.1 htT hτ.2.2
      have hratio := hratio τ hτ
      have hgn := hg'neg τ hτκ
      have hmul := mul_le_mul_of_nonpos_right hratio.2 (le_of_lt hgn)
      have hcancel : (f' τ / g' τ) * g' τ = f' τ :=
        div_mul_cancel₀ _ (ne_of_lt hgn)
      calc
        β * g' τ ≤ (f' τ / g' τ) * g' τ := hmul
        _ = f' τ := hcancel
    have hmono := T.deltaIntegral_mono (IsRdContinuous.const_mul β hg'rd) hf'rd
      hsT htT hst.le hle
    have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hf'rd hdf hsT htT
    have hgtc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hg'rd hdg hsT htT
    calc
      β * (g t - g s) = T.deltaIntegral (fun τ ↦ β * g' τ) s t := by
        rw [T.deltaIntegral_const_mul β g' s t, hgtc]
      _ ≤ T.deltaIntegral f' s t := hmono
      _ = f t - f s := hftc
  have hlimf : Tendsto (fun t ↦ f t - f s) l (𝓝 (0 - f s)) :=
    hf0.sub tendsto_const_nhds
  have hlimα : Tendsto (fun t ↦ α * (g t - g s)) l (𝓝 (α * (0 - g s))) :=
    tendsto_const_nhds.mul (hg0.sub tendsto_const_nhds)
  have hlimβ : Tendsto (fun t ↦ β * (g t - g s)) l (𝓝 (β * (0 - g s))) :=
    tendsto_const_nhds.mul (hg0.sub tendsto_const_nhds)
  have hlowlim := le_of_tendsto_of_tendsto hlimf hlimα hlow
  have huplim := le_of_tendsto_of_tendsto hlimβ hlimf hup
  have hlowval : α * g s ≤ f s := by linarith
  have hupval : f s ≤ β * g s := by linarith
  exact ⟨(le_div_iff₀ hgs).2 hlowval, (div_le_iff₀ hgs).2 hupval⟩

/-- Direct zero-over-zero L'Hôpital rule from interval-local bounds on `f' / g'`. -/
theorem lhopital_zero_zero {r : ℝ}
    (hf'rd : T.IsRdContinuous f') (hg'rd : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hf0 : Tendsto f l (𝓝 0)) (hg0 : Tendsto g l (𝓝 0))
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hstart : ∀ᶠ s in l, 0 < g s)
    (hg'neg : ∀ t ∈ T.kappa, g' t < 0)
    (hbound : ∀ ε > 0, ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t,
        r - ε ≤ f' τ / g' τ ∧ f' τ / g' τ ≤ r + ε) :
    Tendsto (fun t ↦ f t / g t) l (𝓝 r) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 2 := by linarith
  have hsand := lhopital_zero_zero_sandwich (α := r - ε / 2) (β := r + ε / 2)
    hf'rd hg'rd hdf hdg hf0 hg0 hsupport hstart hg'neg (hbound (ε / 2) hε')
  filter_upwards [hsand] with t ht
  rw [Real.dist_eq]
  rw [abs_lt]
  constructor <;> linarith

/-- Zero-over-zero L'Hôpital rule at a finite left-dense point from convergence of the
derivative quotient on the left-limit filter. -/
theorem lhopital_zero_zero_leftLimit {T : TimeScale} {t₀ r : ℝ}
    (hld : T.IsLeftDense t₀)
    {f g f' g' : ℝ → ℝ}
    (hf'rd : T.IsRdContinuous f') (hg'rd : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hf0 : Tendsto f (T.leftLimitFilter t₀) (𝓝 0))
    (hg0 : Tendsto g (T.leftLimitFilter t₀) (𝓝 0))
    (hstart : ∀ᶠ s in T.leftLimitFilter t₀, 0 < g s)
    (hg'neg : ∀ t ∈ T.kappa, g' t < 0)
    (hlim : Tendsto (fun t ↦ f' t / g' t) (T.leftLimitFilter t₀) (𝓝 r)) :
    Tendsto (fun t ↦ f t / g t) (T.leftLimitFilter t₀) (𝓝 r) := by
  apply @lhopital_zero_zero T (T.leftLimitFilter t₀)
    (T.leftLimitFilter_neBot hld) f g f' g' r hf'rd hg'rd hdf hdg hf0 hg0
    (eventually_mem_leftLimitFilter T t₀) hstart hg'neg
  intro ε hε
  have hratio : ∀ᶠ t in T.leftLimitFilter t₀,
      r - ε ≤ f' t / g' t ∧ f' t / g' t ≤ r + ε := by
    filter_upwards [
      hlim.eventually (Ioo_mem_nhds (a := r - ε) (b := r + ε) (x := r)
        (by linarith) (by linarith))] with t ht
    exact ⟨ht.1.le, ht.2.le⟩
  exact leftLimit_eventually_between_intervals hratio

/-- Zero-over-zero L'Hôpital rule at `+∞` from convergence of the derivative quotient on
the time-scale `atTop` filter. -/
theorem lhopital_zero_zero_atTop {T : TimeScale} {r : ℝ}
    (hT : ¬BddAbove (T : Set ℝ))
    {f g f' g' : ℝ → ℝ}
    (hf'rd : T.IsRdContinuous f') (hg'rd : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hf0 : Tendsto f T.atTopFilter (𝓝 0))
    (hg0 : Tendsto g T.atTopFilter (𝓝 0))
    (hstart : ∀ᶠ s in T.atTopFilter, 0 < g s)
    (hg'neg : ∀ t ∈ T.kappa, g' t < 0)
    (hlim : Tendsto (fun t ↦ f' t / g' t) T.atTopFilter (𝓝 r)) :
    Tendsto (fun t ↦ f t / g t) T.atTopFilter (𝓝 r) := by
  apply @lhopital_zero_zero T T.atTopFilter (T.atTopFilter_neBot hT) f g f' g' r
    hf'rd hg'rd hdf hdg hf0 hg0 (eventually_mem_atTopFilter T) hstart hg'neg
  intro ε hε
  have hratio : ∀ᶠ t in T.atTopFilter,
      r - ε ≤ f' t / g' t ∧ f' t / g' t ≤ r + ε := by
    filter_upwards [
      hlim.eventually (Ioo_mem_nhds (a := r - ε) (b := r + ε) (x := r)
        (by linarith) (by linarith))] with t ht
    exact ⟨ht.1.le, ht.2.le⟩
  exact atTop_eventually_between_intervals hratio

end LHopitalZeroZero

section LHopitalInfinity

variable {T : TimeScale} {l : Filter ℝ} [NeBot l]
variable {f g f' g' : ℝ → ℝ}

/-- **L'Hôpital's Rule, infinity form** (Bohner & Peterson, Theorem 1.120), in a
two-sided estimate form. If `g` tends to `+∞`, `g'` is positive, and `f' / g'` is eventually
between `α` and `β` on final segments, then `f / g` is eventually between any slightly
wider bounds. -/
theorem lhopital_infty_sandwich {α β : ℝ}
    (hf'rd : T.IsRdContinuous f') (hg'rd : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g l atTop)
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hstart : ∀ᶠ s in l, 0 < g s)
    (hg'pos : ∀ t ∈ T.kappa, 0 < g' t)
    (hbound : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t,
        α ≤ f' τ / g' τ ∧ f' τ / g' τ ≤ β)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, α - ε ≤ f t / g t ∧ f t / g t ≤ β + ε := by
  have hgood : ∀ᶠ s in l, s ∈ T ∧ 0 < g s ∧
      ∀ᶠ t in l, s < t ∧ ∀ τ ∈ (T : Set ℝ) ∩ Ico s t,
        α ≤ f' τ / g' τ ∧ f' τ / g' τ ≤ β :=
    hsupport.and (hstart.and hbound)
  obtain ⟨s, hsT, hgs, htail⟩ := hgood.exists
  have hlowInt : ∀ᶠ t in l, α * (g t - g s) ≤ f t - f s := by
    filter_upwards [hsupport, htail] with t htT htail
    rcases htail with ⟨hst, hratio⟩
    have hle : ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, α * g' τ ≤ f' τ := by
      intro τ hτ
      have hτκ : τ ∈ T.kappa := T.mem_kappa_of_lt hτ.1 htT hτ.2.2
      have hratio := hratio τ hτ
      have hgn := hg'pos τ hτκ
      have hmul := mul_le_mul_of_nonneg_right hratio.1 (le_of_lt hgn)
      have hcancel : (f' τ / g' τ) * g' τ = f' τ :=
        div_mul_cancel₀ _ (ne_of_gt hgn)
      calc
        α * g' τ ≤ (f' τ / g' τ) * g' τ := hmul
        _ = f' τ := hcancel
    have hmono := T.deltaIntegral_mono (IsRdContinuous.const_mul α hg'rd) hf'rd
      hsT htT hst.le hle
    have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hf'rd hdf hsT htT
    have hgtc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hg'rd hdg hsT htT
    calc
      α * (g t - g s) = T.deltaIntegral (fun τ ↦ α * g' τ) s t := by
        rw [T.deltaIntegral_const_mul α g' s t, hgtc]
      _ ≤ T.deltaIntegral f' s t := hmono
      _ = f t - f s := hftc
  have hupInt : ∀ᶠ t in l, f t - f s ≤ β * (g t - g s) := by
    filter_upwards [hsupport, htail] with t htT htail
    rcases htail with ⟨hst, hratio⟩
    have hle : ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, f' τ ≤ β * g' τ := by
      intro τ hτ
      have hτκ : τ ∈ T.kappa := T.mem_kappa_of_lt hτ.1 htT hτ.2.2
      have hratio := hratio τ hτ
      have hgn := hg'pos τ hτκ
      have hmul := mul_le_mul_of_nonneg_right hratio.2 (le_of_lt hgn)
      have hcancel : (f' τ / g' τ) * g' τ = f' τ :=
        div_mul_cancel₀ _ (ne_of_gt hgn)
      calc
        f' τ = (f' τ / g' τ) * g' τ := hcancel.symm
        _ ≤ β * g' τ := hmul
    have hmono := T.deltaIntegral_mono hf'rd (IsRdContinuous.const_mul β hg'rd)
      hsT htT hst.le hle
    have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hf'rd hdf hsT htT
    have hgtc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hg'rd hdg hsT htT
    calc
      f t - f s = T.deltaIntegral f' s t := hftc.symm
      _ ≤ T.deltaIntegral (fun τ ↦ β * g' τ) s t := hmono
      _ = β * T.deltaIntegral g' s t := T.deltaIntegral_const_mul β g' s t
      _ = β * (g t - g s) := by rw [hgtc]
  have hgtoppos : ∀ᶠ t in l, 0 < g t :=
    hgTop.eventually (eventually_gt_atTop 0)
  have hinv : Tendsto (fun t ↦ (g t)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hgTop
  have hlowLimit : Tendsto (fun t ↦ α + (f s - α * g s) / g t) l (𝓝 α) := by
    have hmul := (tendsto_const_nhds (x := f s - α * g s)).mul hinv
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.add hmul)
  have hupLimit : Tendsto (fun t ↦ β + (f s - β * g s) / g t) l (𝓝 β) := by
    have hmul := (tendsto_const_nhds (x := f s - β * g s)).mul hinv
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.add hmul)
  have hlowClose : ∀ᶠ t in l, α - ε < α + (f s - α * g s) / g t :=
    hlowLimit.eventually (Ioi_mem_nhds (sub_lt_self α hε))
  have hupClose : ∀ᶠ t in l, β + (f s - β * g s) / g t < β + ε :=
    hupLimit.eventually (Iio_mem_nhds (lt_add_of_pos_right β hε))
  have hlow : ∀ᶠ t in l, α + (f s - α * g s) / g t ≤ f t / g t := by
    filter_upwards [hgtoppos, hlowInt] with t hgt hineq
    have hcalc : α * g t + (f s - α * g s) ≤ f t := by nlinarith
    field_simp [ne_of_gt hgt]
    nlinarith
  have hup : ∀ᶠ t in l, f t / g t ≤ β + (f s - β * g s) / g t := by
    filter_upwards [hgtoppos, hupInt] with t hgt hineq
    have hcalc : f t ≤ β * g t + (f s - β * g s) := by nlinarith
    field_simp [ne_of_gt hgt]
    nlinarith
  filter_upwards [hlowClose, hupClose, hlow, hup] with t hlowε hupε hlow hupper
  exact ⟨le_of_lt (lt_of_lt_of_le hlowε hlow),
    le_of_lt (lt_of_le_of_lt hupper hupε)⟩

/-- Finite-r L'Hôpital rule in the infinity form. -/
theorem lhopital_infty {r : ℝ}
    (hf'rd : T.IsRdContinuous f') (hg'rd : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g l atTop)
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hstart : ∀ᶠ s in l, 0 < g s)
    (hg'pos : ∀ t ∈ T.kappa, 0 < g' t)
    (hbound : ∀ ε > 0, ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t,
        r - ε ≤ f' τ / g' τ ∧ f' τ / g' τ ≤ r + ε) :
    Tendsto (fun t ↦ f t / g t) l (𝓝 r) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 4 := by linarith
  have hsand := lhopital_infty_sandwich (α := r - ε / 4) (β := r + ε / 4)
    hf'rd hg'rd hdf hdg hgTop hsupport hstart hg'pos
    (hbound (ε / 4) hε') hε'
  filter_upwards [hsand] with t ht
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Finite-ratio L'Hôpital rule at a finite left-dense point. -/
theorem lhopital_infty_leftLimit {T : TimeScale} {t₀ r : ℝ}
    (hld : T.IsLeftDense t₀)
    {f g f' g' : ℝ → ℝ}
    (hf'rd : T.IsRdContinuous f') (hg'rd : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g (T.leftLimitFilter t₀) atTop)
    (hstart : ∀ᶠ s in T.leftLimitFilter t₀, 0 < g s)
    (hg'pos : ∀ t ∈ T.kappa, 0 < g' t)
    (hlim : Tendsto (fun t ↦ f' t / g' t) (T.leftLimitFilter t₀) (𝓝 r)) :
    Tendsto (fun t ↦ f t / g t) (T.leftLimitFilter t₀) (𝓝 r) := by
  apply @lhopital_infty T (T.leftLimitFilter t₀)
    (T.leftLimitFilter_neBot hld) f g f' g' r hf'rd hg'rd hdf hdg hgTop
    (eventually_mem_leftLimitFilter T t₀) hstart hg'pos
  intro ε hε
  have hratio : ∀ᶠ t in T.leftLimitFilter t₀,
      r - ε ≤ f' t / g' t ∧ f' t / g' t ≤ r + ε := by
    filter_upwards [
      hlim.eventually (Ioo_mem_nhds (a := r - ε) (b := r + ε) (x := r)
        (by linarith) (by linarith))] with t ht
    exact ⟨ht.1.le, ht.2.le⟩
  exact leftLimit_eventually_between_intervals hratio

/-- Finite-ratio L'Hôpital rule at `+∞` from convergence on the time-scale `atTop` filter. -/
theorem lhopital_infty_atTopFilter {T : TimeScale} {r : ℝ}
    (hT : ¬BddAbove (T : Set ℝ))
    {f g f' g' : ℝ → ℝ}
    (hf'rd : T.IsRdContinuous f') (hg'rd : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g T.atTopFilter atTop)
    (hstart : ∀ᶠ s in T.atTopFilter, 0 < g s)
    (hg'pos : ∀ t ∈ T.kappa, 0 < g' t)
    (hlim : Tendsto (fun t ↦ f' t / g' t) T.atTopFilter (𝓝 r)) :
    Tendsto (fun t ↦ f t / g t) T.atTopFilter (𝓝 r) := by
  apply @lhopital_infty T T.atTopFilter (T.atTopFilter_neBot hT) f g f' g' r
    hf'rd hg'rd hdf hdg hgTop (eventually_mem_atTopFilter T) hstart hg'pos
  intro ε hε
  have hratio : ∀ᶠ t in T.atTopFilter,
      r - ε ≤ f' t / g' t ∧ f' t / g' t ≤ r + ε := by
    filter_upwards [
      hlim.eventually (Ioo_mem_nhds (a := r - ε) (b := r + ε) (x := r)
        (by linarith) (by linarith))] with t ht
    exact ⟨ht.1.le, ht.2.le⟩
  exact atTop_eventually_between_intervals hratio

/-- One-sided estimate for the `+∞` denominator form of L'Hôpital's rule. -/
theorem lhopital_infty_lower {α ε : ℝ} (hε : 0 < ε)
    (hf'rd : T.IsRdContinuous f') (hg'rd : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g l atTop)
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hstart : ∀ᶠ s in l, 0 < g s)
    (hg'pos : ∀ t ∈ T.kappa, 0 < g' t)
    (hbound : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, α ≤ f' τ / g' τ) :
    ∀ᶠ t in l, α - ε ≤ f t / g t := by
  have hgood : ∀ᶠ s in l, s ∈ T ∧ 0 < g s ∧
      ∀ᶠ t in l, s < t ∧ ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, α ≤ f' τ / g' τ :=
    hsupport.and (hstart.and hbound)
  obtain ⟨s, hsT, hgs, htail⟩ := hgood.exists
  have hlowInt : ∀ᶠ t in l, α * (g t - g s) ≤ f t - f s := by
    filter_upwards [hsupport, htail] with t htT htail
    rcases htail with ⟨hst, hratio⟩
    have hle : ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, α * g' τ ≤ f' τ := by
      intro τ hτ
      have hτκ : τ ∈ T.kappa := T.mem_kappa_of_lt hτ.1 htT hτ.2.2
      have hratio := hratio τ hτ
      have hgn := hg'pos τ hτκ
      have hmul := mul_le_mul_of_nonneg_right hratio (le_of_lt hgn)
      have hcancel : (f' τ / g' τ) * g' τ = f' τ :=
        div_mul_cancel₀ _ (ne_of_gt hgn)
      calc
        α * g' τ ≤ (f' τ / g' τ) * g' τ := hmul
        _ = f' τ := hcancel
    have hmono := T.deltaIntegral_mono (IsRdContinuous.const_mul α hg'rd) hf'rd
      hsT htT hst.le hle
    have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hf'rd hdf hsT htT
    have hgtc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hg'rd hdg hsT htT
    calc
      α * (g t - g s) = T.deltaIntegral (fun τ ↦ α * g' τ) s t := by
        rw [T.deltaIntegral_const_mul α g' s t, hgtc]
      _ ≤ T.deltaIntegral f' s t := hmono
      _ = f t - f s := hftc
  have hgtoppos : ∀ᶠ t in l, 0 < g t :=
    hgTop.eventually (eventually_gt_atTop 0)
  have hinv : Tendsto (fun t ↦ (g t)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hgTop
  have hcorrection : Tendsto (fun t ↦ α + (f s - α * g s) / g t) l (𝓝 α) := by
    have hmul := (tendsto_const_nhds (x := f s - α * g s)).mul hinv
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.add hmul)
  have hclose : ∀ᶠ t in l, α - ε < α + (f s - α * g s) / g t :=
    hcorrection.eventually (Ioi_mem_nhds (sub_lt_self α hε))
  have hquot : ∀ᶠ t in l, α + (f s - α * g s) / g t ≤ f t / g t := by
    filter_upwards [hgtoppos, hlowInt] with t hgt hineq
    have hcalc : α * g t + (f s - α * g s) ≤ f t := by nlinarith
    field_simp [ne_of_gt hgt]
    nlinarith
  filter_upwards [hclose, hquot] with t hclose hquot
  exact le_of_lt (lt_of_lt_of_le hclose hquot)

/-- **L'Hôpital's Rule, infinity form, derivative quotient tending to `+∞`**
(Bohner & Peterson, Theorem 1.120). -/
theorem lhopital_infty_atTop
    (hf'rd : T.IsRdContinuous f') (hg'rd : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g l atTop)
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hstart : ∀ᶠ s in l, 0 < g s)
    (hg'pos : ∀ t ∈ T.kappa, 0 < g' t)
    (hbound : ∀ M : ℝ, ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, M ≤ f' τ / g' τ) :
    Tendsto (fun t ↦ f t / g t) l atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  have he := lhopital_infty_lower (α := M + 1) (ε := 1 / 2) (by norm_num)
    hf'rd hg'rd hdf hdg hgTop hsupport hstart hg'pos (hbound (M + 1))
  filter_upwards [he] with t ht
  linarith

/-- **L'Hôpital's Rule, infinity form, derivative quotient tending to `-∞`**
(Bohner & Peterson, Theorem 1.120). -/
theorem lhopital_infty_atBot
    (hf'rd : T.IsRdContinuous f') (hg'rd : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g l atTop)
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hstart : ∀ᶠ s in l, 0 < g s)
    (hg'pos : ∀ t ∈ T.kappa, 0 < g' t)
    (hbound : ∀ M : ℝ, ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, f' τ / g' τ ≤ M) :
    Tendsto (fun t ↦ f t / g t) l atBot := by
  refine tendsto_atBot.2 fun M ↦ ?_
  have he := lhopital_infty_lower (f := fun t ↦ -f t) (f' := fun t ↦ -f' t)
    (α := 1 - M) (ε := 1 / 2) (by norm_num)
    hf'rd.neg hg'rd
    (fun t ht ↦ (hdf t ht).neg) hdg hgTop hsupport hstart hg'pos ?_
  · filter_upwards [he, hgTop.eventually (eventually_gt_atTop 0)] with t ht hgt
    rw [neg_div] at ht
    linarith
  · filter_upwards [hbound (M - 1)] with s htail
    filter_upwards [htail] with t htail
    rcases htail with ⟨hst, htail⟩
    refine ⟨hst, ?_⟩
    intro τ hτ
    have h := htail τ hτ
    have hneg : 1 - M ≤ -(f' τ / g' τ) := by linarith
    simpa [neg_div] using hneg

/-- L'Hôpital rule with an infinite derivative quotient at a finite left-dense point. -/
theorem lhopital_infty_leftLimit_atTop {T : TimeScale} {t₀ : ℝ}
    (hld : T.IsLeftDense t₀)
    {f g f' g' : ℝ → ℝ}
    (hf'rd : T.IsRdContinuous f') (hg'rd : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g (T.leftLimitFilter t₀) atTop)
    (hstart : ∀ᶠ s in T.leftLimitFilter t₀, 0 < g s)
    (hg'pos : ∀ t ∈ T.kappa, 0 < g' t)
    (hlim : Tendsto (fun t ↦ f' t / g' t) (T.leftLimitFilter t₀) atTop) :
    Tendsto (fun t ↦ f t / g t) (T.leftLimitFilter t₀) atTop := by
  apply @lhopital_infty_atTop T (T.leftLimitFilter t₀)
    (T.leftLimitFilter_neBot hld) f g f' g' hf'rd hg'rd hdf hdg hgTop
    (eventually_mem_leftLimitFilter T t₀) hstart hg'pos
  intro M
  have hratio : ∀ᶠ t in T.leftLimitFilter t₀, M ≤ f' t / g' t := by
    filter_upwards [hlim.eventually (eventually_gt_atTop M)] with t ht
    linarith
  exact leftLimit_eventually_between_intervals hratio

/-- L'Hôpital rule with an infinite derivative quotient at `+∞`. -/
theorem lhopital_infty_atTopFilter_atTop {T : TimeScale}
    (hT : ¬BddAbove (T : Set ℝ))
    {f g f' g' : ℝ → ℝ}
    (hf'rd : T.IsRdContinuous f') (hg'rd : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g T.atTopFilter atTop)
    (hstart : ∀ᶠ s in T.atTopFilter, 0 < g s)
    (hg'pos : ∀ t ∈ T.kappa, 0 < g' t)
    (hlim : Tendsto (fun t ↦ f' t / g' t) T.atTopFilter atTop) :
    Tendsto (fun t ↦ f t / g t) T.atTopFilter atTop := by
  apply @lhopital_infty_atTop T T.atTopFilter (T.atTopFilter_neBot hT) f g f' g'
    hf'rd hg'rd hdf hdg hgTop (eventually_mem_atTopFilter T) hstart hg'pos
  intro M
  have hratio : ∀ᶠ t in T.atTopFilter, M ≤ f' t / g' t := by
    filter_upwards [hlim.eventually (eventually_gt_atTop M)] with t ht
    linarith
  exact atTop_eventually_between_intervals hratio

/-- L'Hôpital rule with a derivative quotient tending to `-∞` at a finite left-dense point. -/
theorem lhopital_infty_leftLimit_atBot {T : TimeScale} {t₀ : ℝ}
    (hld : T.IsLeftDense t₀)
    {f g f' g' : ℝ → ℝ}
    (hf'rd : T.IsRdContinuous f') (hg'rd : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g (T.leftLimitFilter t₀) atTop)
    (hstart : ∀ᶠ s in T.leftLimitFilter t₀, 0 < g s)
    (hg'pos : ∀ t ∈ T.kappa, 0 < g' t)
    (hlim : Tendsto (fun t ↦ f' t / g' t) (T.leftLimitFilter t₀) atBot) :
    Tendsto (fun t ↦ f t / g t) (T.leftLimitFilter t₀) atBot := by
  apply @lhopital_infty_atBot T (T.leftLimitFilter t₀)
    (T.leftLimitFilter_neBot hld) f g f' g' hf'rd hg'rd hdf hdg hgTop
    (eventually_mem_leftLimitFilter T t₀) hstart hg'pos
  intro M
  have hratio : ∀ᶠ t in T.leftLimitFilter t₀, f' t / g' t ≤ M := by
    filter_upwards [hlim.eventually (eventually_lt_atBot M)] with t ht
    linarith
  exact leftLimit_eventually_between_intervals hratio

/-- L'Hôpital rule with a derivative quotient tending to `-∞` at `+∞`. -/
theorem lhopital_infty_atTopFilter_atBot {T : TimeScale}
    (hT : ¬BddAbove (T : Set ℝ))
    {f g f' g' : ℝ → ℝ}
    (hf'rd : T.IsRdContinuous f') (hg'rd : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g T.atTopFilter atTop)
    (hstart : ∀ᶠ s in T.atTopFilter, 0 < g s)
    (hg'pos : ∀ t ∈ T.kappa, 0 < g' t)
    (hlim : Tendsto (fun t ↦ f' t / g' t) T.atTopFilter atBot) :
    Tendsto (fun t ↦ f t / g t) T.atTopFilter atBot := by
  apply @lhopital_infty_atBot T T.atTopFilter (T.atTopFilter_neBot hT) f g f' g'
    hf'rd hg'rd hdf hdg hgTop (eventually_mem_atTopFilter T) hstart hg'pos
  intro M
  have hratio : ∀ᶠ t in T.atTopFilter, f' t / g' t ≤ M := by
    filter_upwards [hlim.eventually (eventually_lt_atBot M)] with t ht
    linarith
  exact atTop_eventually_between_intervals hratio

end LHopitalInfinity

end TimeScale

end
