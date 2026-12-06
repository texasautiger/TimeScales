/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import Mathlib.Data.EReal.Basic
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

private theorem leftLimit_eventually_Icc {T : TimeScale} {t₀ : ℝ}
    {p : ℝ → Prop} (hp : ∀ᶠ t in T.leftLimitFilter t₀, p t) :
    ∀ᶠ s in T.leftLimitFilter t₀, ∀ᶠ t in T.leftLimitFilter t₀,
      s < t ∧ ∀ τ ∈ (T : Set ℝ) ∩ Icc s t, p τ := by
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
  have hτt₀ : τ < t₀ := lt_of_le_of_lt hτ.2.2 ht.2
  have hdist : dist τ t₀ < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτt₀.le)]
    linarith [hs, hτ.2.1]
  exact hp hdist ⟨hτ.1, hτt₀⟩

private theorem atTop_eventually_Icc {T : TimeScale}
    {p : ℝ → Prop} (hp : ∀ᶠ t in T.atTopFilter, p t) :
    ∀ᶠ s in T.atTopFilter, ∀ᶠ t in T.atTopFilter,
      s < t ∧ ∀ τ ∈ (T : Set ℝ) ∩ Icc s t, p τ := by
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

private theorem leftLimit_eventually_between_intervals {T : TimeScale} {t₀ : ℝ}
    {p : ℝ → Prop} (hp : ∀ᶠ t in T.leftLimitFilter t₀, p t) :
    ∀ᶠ s in T.leftLimitFilter t₀, ∀ᶠ t in T.leftLimitFilter t₀,
      s < t ∧ ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, p τ := by
  filter_upwards [leftLimit_eventually_Icc hp] with s hs
  filter_upwards [hs] with t ⟨hst, hIcc⟩
  exact ⟨hst, fun τ hτ ↦ hIcc τ ⟨hτ.1, Ico_subset_Icc_self hτ.2⟩⟩

private theorem atTop_eventually_between_intervals {T : TimeScale}
    {p : ℝ → Prop} (hp : ∀ᶠ t in T.atTopFilter, p t) :
    ∀ᶠ s in T.atTopFilter, ∀ᶠ t in T.atTopFilter,
      s < t ∧ ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, p τ := by
  filter_upwards [atTop_eventually_Icc hp] with s hs
  filter_upwards [hs] with t ⟨hst, hIcc⟩
  exact ⟨hst, fun τ hτ ↦ hIcc τ ⟨hτ.1, Ico_subset_Icc_self hτ.2⟩⟩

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

section LHopitalHelpers

private theorem antitoneOn_Icc_of_deriv_neg {T : TimeScale} {g g' : ℝ → ℝ} {a b : ℝ}
    (hb : b ∈ T) (hab : a ≤ b)
    (hIcc : ∀ τ ∈ (T : Set ℝ) ∩ Icc a b,
      T.IsRdContinuousAt g' τ ∧ T.HasDeltaDerivAt g (g' τ) τ ∧ g' τ < 0) :
    AntitoneOn g ((T : Set ℝ) ∩ Icc a b) := by
  have hmono : MonotoneOn (fun u ↦ -g u) ((T : Set ℝ) ∩ Icc a b) :=
    T.monotoneOn_Icc_of_deltaDeriv_nonneg (f := fun u ↦ -g u) (f' := fun u ↦ -g' u)
      (fun τ hτ ↦ (hIcc τ hτ).1.neg)
      (fun τ hτ ↦ (hIcc τ ⟨hτ.1, Ico_subset_Icc_self hτ.2⟩).2.1.neg)
      (fun _ ↦ ((hIcc b ⟨hb, hab, le_rfl⟩).2.1.continuousWithinAt hb).neg)
      (fun τ hτ ↦ by linarith [(hIcc τ ⟨hτ.1, Ico_subset_Icc_self hτ.2⟩).2.2])
  intro x hx y hy hxy
  have := hmono hx hy hxy
  linarith

/-- If `g → 0` along a nontrivial filter `l` supported on `T` and `g^Δ = g' < 0` with `g'`
rd-continuous on all intervals `[s, t]` near the limit, then `g > 0` eventually along `l`. -/
private theorem eventually_pos_of_tendsto_zero_of_deriv_neg {T : TimeScale} {l : Filter ℝ}
    [NeBot l] {g g' : ℝ → ℝ}
    (hg0 : Tendsto g l (𝓝 0))
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hloc : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Icc s t,
        T.IsRdContinuousAt g' τ ∧ T.HasDeltaDerivAt g (g' τ) τ ∧ g' τ < 0) :
    ∀ᶠ s in l, 0 < g s := by
  filter_upwards [hsupport, hloc] with s hsT htail_s
  obtain ⟨t₁, ht₁T, ⟨hst₁, hIcc₁⟩, htail_t₁⟩ := (hsupport.and (htail_s.and hloc)).exists
  have hanti₁ := antitoneOn_Icc_of_deriv_neg ht₁T hst₁.le hIcc₁
  have hlt : g t₁ < g s := by
    rcases T.isRightScattered_or_isRightDense_or_isGreatest hsT with hrs | hrd | hmax
    · set u := T.σ s
      have huT : u ∈ T := T.sigma_mem hsT
      have hsu : s < u := hrs.lt_sigma
      have hut₁ : u ≤ t₁ := T.sigma_le_of_lt ht₁T hst₁
      have hσ := (hIcc₁ s ⟨hsT, le_rfl, hst₁.le⟩).2.1.apply_sigma hsT
      have hgn : g' s < 0 := (hIcc₁ s ⟨hsT, le_rfl, hst₁.le⟩).2.2
      have hgu : g u < g s := by
        rw [smul_eq_mul] at hσ
        nlinarith [hrs.mu_pos, hgn, hσ]
      have ht₁u : g t₁ ≤ g u :=
        hanti₁ ⟨huT, hsu.le, hut₁⟩ ⟨ht₁T, hst₁.le, le_rfl⟩ hut₁
      linarith
    · have hcont := (hIcc₁ s ⟨hsT, le_rfl, hst₁.le⟩).1.continuousWithinAt_of_sigma_eq hrd.sigma_eq
      have hgn : g' s < 0 := (hIcc₁ s ⟨hsT, le_rfl, hst₁.le⟩).2.2
      have hhalf : 0 < -(g' s / 2) := by linarith
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont (-(g' s / 2)) hhalf
      obtain ⟨u, huT, hsu, huδ⟩ := (T.isRightDense_iff hsT).mp hrd
        (min δ (t₁ - s)) (lt_min hδ (sub_pos.mpr hst₁))
      have hut₁ : u < t₁ := by linarith [min_le_right δ (t₁ - s)]
      have huδ' : u < s + δ := by linarith [min_le_left δ (t₁ - s)]
      have hsub : (T : Set ℝ) ∩ Icc s u ⊆ (T : Set ℝ) ∩ Icc s t₁ :=
        fun τ hτ ↦ ⟨hτ.1, hτ.2.1, hτ.2.2.trans hut₁.le⟩
      have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt_on hsT huT hsu.le
        (fun τ hτ ↦ (hIcc₁ τ (hsub hτ)).1)
        (fun τ hτ ↦ (hIcc₁ τ (hsub ⟨hτ.1, Ico_subset_Icc_self hτ.2⟩)).2.1)
        (fun _ ↦ (hIcc₁ u ⟨huT, hsu.le, hut₁.le⟩).2.1.continuousWithinAt huT)
      have hmono := T.deltaIntegral_mono_on hsT huT hsu.le
        (fun τ hτ ↦ (hIcc₁ τ (hsub hτ)).1)
        (fun τ _ ↦ T.isRdContinuousAt_const (g' s / 2) τ)
        (fun τ hτ ↦ by
          have hdist : dist τ s < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.2.1)]
            linarith [hτ.2.2, huδ']
          have hbd := hball hτ.1 hdist
          rw [Real.dist_eq, abs_lt] at hbd
          linarith)
      rw [T.deltaIntegral_const hsT huT (g' s / 2), smul_eq_mul, hftc] at hmono
      have hgu : g u < g s := by nlinarith [sub_pos.mpr hsu]
      have ht₁u : g t₁ ≤ g u :=
        hanti₁ ⟨huT, hsu.le, hut₁.le⟩ ⟨ht₁T, hst₁.le, le_rfl⟩ hut₁.le
      linarith
    · exact absurd hst₁ (not_lt.mpr (hmax.2 ht₁T))
  have hle : ∀ᶠ t in l, g t ≤ g t₁ := by
    filter_upwards [hsupport, htail_t₁] with t htT ⟨ht₁t, hIcc₂⟩
    exact antitoneOn_Icc_of_deriv_neg htT ht₁t.le hIcc₂
      ⟨ht₁T, le_rfl, ht₁t.le⟩ ⟨htT, ht₁t.le, le_rfl⟩ ht₁t.le
  have hnonneg : 0 ≤ g t₁ := le_of_tendsto hg0 hle
  linarith

/-- Pure `EReal` transfer for `liminf`: if every eventual real lower bound of `a` is an eventual
lower bound of `b`, then `liminf a ≤ liminf b` in `EReal`. -/
private theorem ereal_liminf_le_of_eventually_le {l : Filter ℝ} {a b : ℝ → ℝ}
    (h : ∀ α : ℝ, (∀ᶠ t in l, α ≤ a t) → ∀ᶠ t in l, α ≤ b t) :
    Filter.liminf (fun t ↦ (a t : EReal)) l ≤ Filter.liminf (fun t ↦ (b t : EReal)) l := by
  by_contra hlt
  have hlt' : Filter.liminf (fun t ↦ (b t : EReal)) l <
      Filter.liminf (fun t ↦ (a t : EReal)) l := lt_of_not_ge hlt
  obtain ⟨α, hbα, hαa⟩ := EReal.exists_between_coe_real hlt'
  have ha : ∀ᶠ t in l, α ≤ a t :=
    (Filter.eventually_lt_of_lt_liminf hαa).mono fun t ht ↦ (EReal.coe_lt_coe_iff.mp ht).le
  have hb : ∀ᶠ t in l, (α : EReal) ≤ (b t : EReal) :=
    (h α ha).mono fun t ht ↦ EReal.coe_le_coe_iff.mpr ht
  exact not_le.mpr hbα (Filter.le_liminf_of_le (by isBoundedDefault) hb)

/-- Pure `EReal` transfer for `limsup`: if every eventual real upper bound of `a` is an eventual
upper bound of `b`, then `limsup b ≤ limsup a` in `EReal`. -/
private theorem ereal_limsup_le_of_eventually_le {l : Filter ℝ} {a b : ℝ → ℝ}
    (h : ∀ β : ℝ, (∀ᶠ t in l, a t ≤ β) → ∀ᶠ t in l, b t ≤ β) :
    Filter.limsup (fun t ↦ (b t : EReal)) l ≤ Filter.limsup (fun t ↦ (a t : EReal)) l := by
  by_contra hlt
  have hlt' : Filter.limsup (fun t ↦ (a t : EReal)) l <
      Filter.limsup (fun t ↦ (b t : EReal)) l := lt_of_not_ge hlt
  obtain ⟨β, haβ, hβb⟩ := EReal.exists_between_coe_real hlt'
  have ha : ∀ᶠ t in l, a t ≤ β :=
    (Filter.eventually_lt_of_limsup_lt haβ).mono fun t ht ↦ (EReal.coe_lt_coe_iff.mp ht).le
  have hb : ∀ᶠ t in l, (b t : EReal) ≤ (β : EReal) :=
    (h β ha).mono fun t ht ↦ EReal.coe_le_coe_iff.mpr ht
  exact not_le.mpr hβb (Filter.limsup_le_of_le (by isBoundedDefault) hb)

end LHopitalHelpers

section LHopitalZeroZero

variable {T : TimeScale} {l : Filter ℝ} [NeBot l]
variable {f g f' g' : ℝ → ℝ}

/-- One-sided lower estimate for zero-over-zero L'Hôpital's rule using interval-local hypotheses. -/
theorem lhopital_zero_zero_lower {α : ℝ}
    (hf0 : Tendsto f l (𝓝 0)) (hg0 : Tendsto g l (𝓝 0))
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hloc : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Icc s t,
        T.IsRdContinuousAt f' τ ∧ T.IsRdContinuousAt g' τ ∧
        T.HasDeltaDerivAt f (f' τ) τ ∧ T.HasDeltaDerivAt g (g' τ) τ ∧ g' τ < 0)
    (hbound : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, α ≤ f' τ / g' τ) :
    ∀ᶠ s in l, α ≤ f s / g s := by
  have hstart : ∀ᶠ s in l, 0 < g s :=
    eventually_pos_of_tendsto_zero_of_deriv_neg hg0 hsupport <|
      hloc.mono fun s hs ↦ hs.mono fun t ⟨hst, hIcc⟩ ↦
        ⟨hst, fun τ hτ ↦ ⟨(hIcc τ hτ).2.1, (hIcc τ hτ).2.2.2.1, (hIcc τ hτ).2.2.2.2⟩⟩
  filter_upwards [hsupport, hstart, hloc, hbound] with s hsT hgs hloc_s hbound_s
  have hlow : ∀ᶠ t in l, f t - f s ≤ α * (g t - g s) := by
    filter_upwards [hsupport, hloc_s, hbound_s] with t htT ⟨hst, hIcc⟩ ⟨_, hratio⟩
    have hle : ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, f' τ ≤ α * g' τ := by
      intro τ hτ
      have hgn : g' τ < 0 := (hIcc τ ⟨hτ.1, Ico_subset_Icc_self hτ.2⟩).2.2.2.2
      have hmul := mul_le_mul_of_nonpos_right (hratio τ hτ) hgn.le
      have hcancel : (f' τ / g' τ) * g' τ = f' τ := div_mul_cancel₀ _ (ne_of_lt hgn)
      linarith
    have hmono := T.deltaIntegral_mono_on hsT htT hst.le
      (fun τ hτ ↦ (hIcc τ hτ).1)
      (fun τ hτ ↦ (hIcc τ hτ).2.1.const_mul α)
      hle
    have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt_on hsT htT hst.le
      (fun τ hτ ↦ (hIcc τ hτ).1)
      (fun τ hτ ↦ (hIcc τ ⟨hτ.1, Ico_subset_Icc_self hτ.2⟩).2.2.1)
      (fun _ ↦ (hIcc t ⟨htT, hst.le, le_rfl⟩).2.2.1.continuousWithinAt htT)
    have hgtc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt_on hsT htT hst.le
      (fun τ hτ ↦ (hIcc τ hτ).2.1)
      (fun τ hτ ↦ (hIcc τ ⟨hτ.1, Ico_subset_Icc_self hτ.2⟩).2.2.2.1)
      (fun _ ↦ (hIcc t ⟨htT, hst.le, le_rfl⟩).2.2.2.1.continuousWithinAt htT)
    calc f t - f s = T.deltaIntegral f' s t := hftc.symm
      _ ≤ T.deltaIntegral (fun τ ↦ α * g' τ) s t := hmono
      _ = α * T.deltaIntegral g' s t := T.deltaIntegral_const_mul α g' s t
      _ = α * (g t - g s) := by rw [hgtc]
  have hlimf : Tendsto (fun t ↦ f t - f s) l (𝓝 (0 - f s)) := hf0.sub tendsto_const_nhds
  have hlimα : Tendsto (fun t ↦ α * (g t - g s)) l (𝓝 (α * (0 - g s))) :=
    tendsto_const_nhds.mul (hg0.sub tendsto_const_nhds)
  have hlowlim := le_of_tendsto_of_tendsto hlimf hlimα hlow
  exact (le_div_iff₀ hgs).2 (by linarith)

/-- One-sided upper estimate for zero-over-zero L'Hôpital's rule using interval-local hypotheses. -/
theorem lhopital_zero_zero_upper {β : ℝ}
    (hf0 : Tendsto f l (𝓝 0)) (hg0 : Tendsto g l (𝓝 0))
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hloc : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Icc s t,
        T.IsRdContinuousAt f' τ ∧ T.IsRdContinuousAt g' τ ∧
        T.HasDeltaDerivAt f (f' τ) τ ∧ T.HasDeltaDerivAt g (g' τ) τ ∧ g' τ < 0)
    (hbound : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, f' τ / g' τ ≤ β) :
    ∀ᶠ s in l, f s / g s ≤ β := by
  have hneg := lhopital_zero_zero_lower (T := T) (l := l) (f := fun t ↦ -f t)
    (f' := fun t ↦ -f' t) (g := g) (g' := g') (α := -β)
    (by simpa using hf0.neg) hg0 hsupport
    (hloc.mono fun s hs ↦ hs.mono fun t ⟨hst, hIcc⟩ ↦
      ⟨hst, fun τ hτ ↦
        ⟨(hIcc τ hτ).1.neg, (hIcc τ hτ).2.1, (hIcc τ hτ).2.2.1.neg, (hIcc τ hτ).2.2.2⟩⟩)
    (hbound.mono fun s hs ↦ hs.mono fun t ⟨hst, hratio⟩ ↦
      ⟨hst, fun τ hτ ↦ by rw [neg_div]; linarith [hratio τ hτ]⟩)
  filter_upwards [hneg] with s hs
  rw [neg_div] at hs
  linarith

/-- **L'Hôpital's Rule, zero-over-zero form** (Bohner & Peterson, Theorem 1.119):
if the derivative quotient is eventually between `α` and `β` on every integration interval
near an endpoint, under interval-local regularity and `g' < 0`, then so is the function
quotient. -/
theorem lhopital_zero_zero_sandwich {α β : ℝ}
    (hf0 : Tendsto f l (𝓝 0)) (hg0 : Tendsto g l (𝓝 0))
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hloc : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Icc s t,
        T.IsRdContinuousAt f' τ ∧ T.IsRdContinuousAt g' τ ∧
        T.HasDeltaDerivAt f (f' τ) τ ∧ T.HasDeltaDerivAt g (g' τ) τ ∧ g' τ < 0)
    (hbound : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t,
        α ≤ f' τ / g' τ ∧ f' τ / g' τ ≤ β) :
    ∀ᶠ s in l, α ≤ f s / g s ∧ f s / g s ≤ β :=
  (lhopital_zero_zero_lower hf0 hg0 hsupport hloc
    (hbound.mono fun _ hs ↦ hs.mono fun _ ⟨hst, h⟩ ↦ ⟨hst, fun τ hτ ↦ (h τ hτ).1⟩)).and
  (lhopital_zero_zero_upper hf0 hg0 hsupport hloc
    (hbound.mono fun _ hs ↦ hs.mono fun _ ⟨hst, h⟩ ↦ ⟨hst, fun τ hτ ↦ (h τ hτ).2⟩))

/-- Direct zero-over-zero L'Hôpital rule from interval-local bounds on `f' / g'`. -/
theorem lhopital_zero_zero {r : ℝ}
    (hf0 : Tendsto f l (𝓝 0)) (hg0 : Tendsto g l (𝓝 0))
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hloc : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Icc s t,
        T.IsRdContinuousAt f' τ ∧ T.IsRdContinuousAt g' τ ∧
        T.HasDeltaDerivAt f (f' τ) τ ∧ T.HasDeltaDerivAt g (g' τ) τ ∧ g' τ < 0)
    (hbound : ∀ ε > 0, ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t,
        r - ε ≤ f' τ / g' τ ∧ f' τ / g' τ ≤ r + ε) :
    Tendsto (fun t ↦ f t / g t) l (𝓝 r) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 2 := by linarith
  have hsand := lhopital_zero_zero_sandwich (α := r - ε / 2) (β := r + ε / 2)
    hf0 hg0 hsupport hloc (hbound (ε / 2) hε')
  filter_upwards [hsand] with t ht
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **L'Hôpital's Rule, zero-over-zero `liminf`/`limsup` sandwich** (Bohner & Peterson,
Theorem 1.119) at a finite left-dense point `t₀`, with neighborhood-local hypotheses on
`T.leftLimitFilter t₀` and allowing either `g' < 0` or `0 < g'` eventually. -/
theorem lhopital_zero_zero_liminf_limsup_leftLimit {T : TimeScale} {t₀ : ℝ}
    (hld : T.IsLeftDense t₀)
    {f g f' g' : ℝ → ℝ}
    (hf'rd : ∀ᶠ t in T.leftLimitFilter t₀, T.IsRdContinuousAt f' t)
    (hg'rd : ∀ᶠ t in T.leftLimitFilter t₀, T.IsRdContinuousAt g' t)
    (hdf : ∀ᶠ t in T.leftLimitFilter t₀, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ᶠ t in T.leftLimitFilter t₀, T.HasDeltaDerivAt g (g' t) t)
    (hf0 : Tendsto f (T.leftLimitFilter t₀) (𝓝 0))
    (hg0 : Tendsto g (T.leftLimitFilter t₀) (𝓝 0))
    (hg'sign : (∀ᶠ t in T.leftLimitFilter t₀, g' t < 0) ∨
      (∀ᶠ t in T.leftLimitFilter t₀, 0 < g' t)) :
    Filter.liminf (fun t ↦ (f' t / g' t : EReal)) (T.leftLimitFilter t₀) ≤
      Filter.liminf (fun t ↦ (f t / g t : EReal)) (T.leftLimitFilter t₀) ∧
    Filter.liminf (fun t ↦ (f t / g t : EReal)) (T.leftLimitFilter t₀) ≤
      Filter.limsup (fun t ↦ (f t / g t : EReal)) (T.leftLimitFilter t₀) ∧
    Filter.limsup (fun t ↦ (f t / g t : EReal)) (T.leftLimitFilter t₀) ≤
      Filter.limsup (fun t ↦ (f' t / g' t : EReal)) (T.leftLimitFilter t₀) := by
  have : (T.leftLimitFilter t₀).NeBot := T.leftLimitFilter_neBot hld
  have hcase : ∀ {F G F' G' : ℝ → ℝ},
      (∀ᶠ t in T.leftLimitFilter t₀, T.IsRdContinuousAt F' t) →
      (∀ᶠ t in T.leftLimitFilter t₀, T.IsRdContinuousAt G' t) →
      (∀ᶠ t in T.leftLimitFilter t₀, T.HasDeltaDerivAt F (F' t) t) →
      (∀ᶠ t in T.leftLimitFilter t₀, T.HasDeltaDerivAt G (G' t) t) →
      Tendsto F (T.leftLimitFilter t₀) (𝓝 0) →
      Tendsto G (T.leftLimitFilter t₀) (𝓝 0) →
      (∀ᶠ t in T.leftLimitFilter t₀, G' t < 0) →
      Filter.liminf (fun t ↦ (F' t / G' t : EReal)) (T.leftLimitFilter t₀) ≤
        Filter.liminf (fun t ↦ (F t / G t : EReal)) (T.leftLimitFilter t₀) ∧
      Filter.liminf (fun t ↦ (F t / G t : EReal)) (T.leftLimitFilter t₀) ≤
        Filter.limsup (fun t ↦ (F t / G t : EReal)) (T.leftLimitFilter t₀) ∧
      Filter.limsup (fun t ↦ (F t / G t : EReal)) (T.leftLimitFilter t₀) ≤
        Filter.limsup (fun t ↦ (F' t / G' t : EReal)) (T.leftLimitFilter t₀) := by
    intro F G F' G' hF'rd hG'rd hDF hDG hF0 hG0 hG'neg
    have hloc := leftLimit_eventually_Icc
      (hF'rd.and (hG'rd.and (hDF.and (hDG.and hG'neg))))
    refine ⟨?_, Filter.liminf_le_limsup, ?_⟩
    · refine ereal_liminf_le_of_eventually_le fun α hα ↦
        lhopital_zero_zero_lower hF0 hG0 (eventually_mem_leftLimitFilter T t₀) hloc
          (leftLimit_eventually_between_intervals hα)
    · refine ereal_limsup_le_of_eventually_le fun β hβ ↦
        lhopital_zero_zero_upper hF0 hG0 (eventually_mem_leftLimitFilter T t₀) hloc
          (leftLimit_eventually_between_intervals hβ)
  rcases hg'sign with hneg | hpos
  · exact hcase hf'rd hg'rd hdf hdg hf0 hg0 hneg
  · have h := hcase (F := fun t ↦ -f t) (G := fun t ↦ -g t)
      (F' := fun t ↦ -f' t) (G' := fun t ↦ -g' t)
      (hf'rd.mono fun _ h ↦ h.neg) (hg'rd.mono fun _ h ↦ h.neg)
      (hdf.mono fun _ h ↦ h.neg) (hdg.mono fun _ h ↦ h.neg)
      (by simpa using hf0.neg) (by simpa using hg0.neg)
      (hpos.mono fun _ h ↦ by linarith)
    simp only [← EReal.coe_div, neg_div_neg_eq] at h
    exact h

/-- **L'Hôpital's Rule, zero-over-zero `liminf`/`limsup` sandwich** (Bohner & Peterson,
Theorem 1.119) at `+∞`, with neighborhood-local hypotheses on `T.atTopFilter` and allowing
either `g' < 0` or `0 < g'` eventually. -/
theorem lhopital_zero_zero_liminf_limsup_atTop {T : TimeScale}
    (hT : ¬BddAbove (T : Set ℝ))
    {f g f' g' : ℝ → ℝ}
    (hf'rd : ∀ᶠ t in T.atTopFilter, T.IsRdContinuousAt f' t)
    (hg'rd : ∀ᶠ t in T.atTopFilter, T.IsRdContinuousAt g' t)
    (hdf : ∀ᶠ t in T.atTopFilter, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ᶠ t in T.atTopFilter, T.HasDeltaDerivAt g (g' t) t)
    (hf0 : Tendsto f T.atTopFilter (𝓝 0))
    (hg0 : Tendsto g T.atTopFilter (𝓝 0))
    (hg'sign : (∀ᶠ t in T.atTopFilter, g' t < 0) ∨
      (∀ᶠ t in T.atTopFilter, 0 < g' t)) :
    Filter.liminf (fun t ↦ (f' t / g' t : EReal)) T.atTopFilter ≤
      Filter.liminf (fun t ↦ (f t / g t : EReal)) T.atTopFilter ∧
    Filter.liminf (fun t ↦ (f t / g t : EReal)) T.atTopFilter ≤
      Filter.limsup (fun t ↦ (f t / g t : EReal)) T.atTopFilter ∧
    Filter.limsup (fun t ↦ (f t / g t : EReal)) T.atTopFilter ≤
      Filter.limsup (fun t ↦ (f' t / g' t : EReal)) T.atTopFilter := by
  have : (T.atTopFilter).NeBot := T.atTopFilter_neBot hT
  have hcase : ∀ {F G F' G' : ℝ → ℝ},
      (∀ᶠ t in T.atTopFilter, T.IsRdContinuousAt F' t) →
      (∀ᶠ t in T.atTopFilter, T.IsRdContinuousAt G' t) →
      (∀ᶠ t in T.atTopFilter, T.HasDeltaDerivAt F (F' t) t) →
      (∀ᶠ t in T.atTopFilter, T.HasDeltaDerivAt G (G' t) t) →
      Tendsto F T.atTopFilter (𝓝 0) →
      Tendsto G T.atTopFilter (𝓝 0) →
      (∀ᶠ t in T.atTopFilter, G' t < 0) →
      Filter.liminf (fun t ↦ (F' t / G' t : EReal)) T.atTopFilter ≤
        Filter.liminf (fun t ↦ (F t / G t : EReal)) T.atTopFilter ∧
      Filter.liminf (fun t ↦ (F t / G t : EReal)) T.atTopFilter ≤
        Filter.limsup (fun t ↦ (F t / G t : EReal)) T.atTopFilter ∧
      Filter.limsup (fun t ↦ (F t / G t : EReal)) T.atTopFilter ≤
        Filter.limsup (fun t ↦ (F' t / G' t : EReal)) T.atTopFilter := by
    intro F G F' G' hF'rd hG'rd hDF hDG hF0 hG0 hG'neg
    have hloc := atTop_eventually_Icc
      (hF'rd.and (hG'rd.and (hDF.and (hDG.and hG'neg))))
    refine ⟨?_, Filter.liminf_le_limsup, ?_⟩
    · refine ereal_liminf_le_of_eventually_le fun α hα ↦
        lhopital_zero_zero_lower hF0 hG0 (eventually_mem_atTopFilter T) hloc
          (atTop_eventually_between_intervals hα)
    · refine ereal_limsup_le_of_eventually_le fun β hβ ↦
        lhopital_zero_zero_upper hF0 hG0 (eventually_mem_atTopFilter T) hloc
          (atTop_eventually_between_intervals hβ)
  rcases hg'sign with hneg | hpos
  · exact hcase hf'rd hg'rd hdf hdg hf0 hg0 hneg
  · have h := hcase (F := fun t ↦ -f t) (G := fun t ↦ -g t)
      (F' := fun t ↦ -f' t) (G' := fun t ↦ -g' t)
      (hf'rd.mono fun _ h ↦ h.neg) (hg'rd.mono fun _ h ↦ h.neg)
      (hdf.mono fun _ h ↦ h.neg) (hdg.mono fun _ h ↦ h.neg)
      (by simpa using hf0.neg) (by simpa using hg0.neg)
      (hpos.mono fun _ h ↦ by linarith)
    simp only [← EReal.coe_div, neg_div_neg_eq] at h
    exact h

/-- Zero-over-zero L'Hôpital rule at a finite left-dense point from convergence of the
derivative quotient on the left-limit filter, with neighborhood-local hypotheses. -/
theorem lhopital_zero_zero_leftLimit {T : TimeScale} {t₀ r : ℝ}
    (hld : T.IsLeftDense t₀)
    {f g f' g' : ℝ → ℝ}
    (hf'rd : ∀ᶠ t in T.leftLimitFilter t₀, T.IsRdContinuousAt f' t)
    (hg'rd : ∀ᶠ t in T.leftLimitFilter t₀, T.IsRdContinuousAt g' t)
    (hdf : ∀ᶠ t in T.leftLimitFilter t₀, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ᶠ t in T.leftLimitFilter t₀, T.HasDeltaDerivAt g (g' t) t)
    (hf0 : Tendsto f (T.leftLimitFilter t₀) (𝓝 0))
    (hg0 : Tendsto g (T.leftLimitFilter t₀) (𝓝 0))
    (hg'neg : ∀ᶠ t in T.leftLimitFilter t₀, g' t < 0)
    (hlim : Tendsto (fun t ↦ f' t / g' t) (T.leftLimitFilter t₀) (𝓝 r)) :
    Tendsto (fun t ↦ f t / g t) (T.leftLimitFilter t₀) (𝓝 r) := by
  have hloc := leftLimit_eventually_Icc (hf'rd.and (hg'rd.and (hdf.and (hdg.and hg'neg))))
  apply @lhopital_zero_zero T (T.leftLimitFilter t₀)
    (T.leftLimitFilter_neBot hld) f g f' g' r hf0 hg0
    (eventually_mem_leftLimitFilter T t₀) hloc
  intro ε hε
  have hratio : ∀ᶠ t in T.leftLimitFilter t₀,
      r - ε ≤ f' t / g' t ∧ f' t / g' t ≤ r + ε := by
    filter_upwards [
      hlim.eventually (Ioo_mem_nhds (a := r - ε) (b := r + ε) (x := r)
        (by linarith) (by linarith))] with t ht
    exact ⟨ht.1.le, ht.2.le⟩
  exact leftLimit_eventually_between_intervals hratio

/-- Zero-over-zero L'Hôpital rule at `+∞` from convergence of the derivative quotient on
the time-scale `atTop` filter, with neighborhood-local hypotheses. -/
theorem lhopital_zero_zero_atTop {T : TimeScale} {r : ℝ}
    (hT : ¬BddAbove (T : Set ℝ))
    {f g f' g' : ℝ → ℝ}
    (hf'rd : ∀ᶠ t in T.atTopFilter, T.IsRdContinuousAt f' t)
    (hg'rd : ∀ᶠ t in T.atTopFilter, T.IsRdContinuousAt g' t)
    (hdf : ∀ᶠ t in T.atTopFilter, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ᶠ t in T.atTopFilter, T.HasDeltaDerivAt g (g' t) t)
    (hf0 : Tendsto f T.atTopFilter (𝓝 0))
    (hg0 : Tendsto g T.atTopFilter (𝓝 0))
    (hg'neg : ∀ᶠ t in T.atTopFilter, g' t < 0)
    (hlim : Tendsto (fun t ↦ f' t / g' t) T.atTopFilter (𝓝 r)) :
    Tendsto (fun t ↦ f t / g t) T.atTopFilter (𝓝 r) := by
  have hloc := atTop_eventually_Icc (hf'rd.and (hg'rd.and (hdf.and (hdg.and hg'neg))))
  apply @lhopital_zero_zero T T.atTopFilter (T.atTopFilter_neBot hT) f g f' g' r
    hf0 hg0 (eventually_mem_atTopFilter T) hloc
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

/-- One-sided lower estimate for the `+∞` denominator form of L'Hôpital's rule
(Bohner & Peterson, Theorem 1.120), using interval-local regularity and `0 < g'`. -/
theorem lhopital_infty_lower {α ε : ℝ} (hε : 0 < ε)
    (hgTop : Tendsto g l atTop)
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hloc : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Icc s t,
        T.IsRdContinuousAt f' τ ∧ T.IsRdContinuousAt g' τ ∧
        T.HasDeltaDerivAt f (f' τ) τ ∧ T.HasDeltaDerivAt g (g' τ) τ ∧ 0 < g' τ)
    (hbound : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, α ≤ f' τ / g' τ) :
    ∀ᶠ t in l, α - ε ≤ f t / g t := by
  have hstart : ∀ᶠ s in l, 0 < g s := hgTop.eventually (eventually_gt_atTop 0)
  obtain ⟨s, hsT, hgs, hloc_s, hbound_s⟩ :=
    (hsupport.and (hstart.and (hloc.and hbound))).exists
  have hlowInt : ∀ᶠ t in l, α * (g t - g s) ≤ f t - f s := by
    filter_upwards [hsupport, hloc_s, hbound_s] with t htT ⟨hst, hIcc⟩ ⟨_, hratio⟩
    have hle : ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, α * g' τ ≤ f' τ := by
      intro τ hτ
      have hgn : 0 < g' τ := (hIcc τ ⟨hτ.1, Ico_subset_Icc_self hτ.2⟩).2.2.2.2
      have hmul := mul_le_mul_of_nonneg_right (hratio τ hτ) hgn.le
      have hcancel : (f' τ / g' τ) * g' τ = f' τ := div_mul_cancel₀ _ (ne_of_gt hgn)
      linarith
    have hmono := T.deltaIntegral_mono_on hsT htT hst.le
      (fun τ hτ ↦ (hIcc τ hτ).2.1.const_mul α)
      (fun τ hτ ↦ (hIcc τ hτ).1)
      hle
    have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt_on hsT htT hst.le
      (fun τ hτ ↦ (hIcc τ hτ).1)
      (fun τ hτ ↦ (hIcc τ ⟨hτ.1, Ico_subset_Icc_self hτ.2⟩).2.2.1)
      (fun _ ↦ (hIcc t ⟨htT, hst.le, le_rfl⟩).2.2.1.continuousWithinAt htT)
    have hgtc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt_on hsT htT hst.le
      (fun τ hτ ↦ (hIcc τ hτ).2.1)
      (fun τ hτ ↦ (hIcc τ ⟨hτ.1, Ico_subset_Icc_self hτ.2⟩).2.2.2.1)
      (fun _ ↦ (hIcc t ⟨htT, hst.le, le_rfl⟩).2.2.2.1.continuousWithinAt htT)
    calc α * (g t - g s) = T.deltaIntegral (fun τ ↦ α * g' τ) s t := by
          rw [T.deltaIntegral_const_mul α g' s t, hgtc]
      _ ≤ T.deltaIntegral f' s t := hmono
      _ = f t - f s := hftc
  have hgtoppos : ∀ᶠ t in l, 0 < g t := hgTop.eventually (eventually_gt_atTop 0)
  have hinv : Tendsto (fun t ↦ (g t)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hgTop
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

/-- One-sided upper estimate for the `+∞` denominator form of L'Hôpital's rule. -/
theorem lhopital_infty_upper {β ε : ℝ} (hε : 0 < ε)
    (hgTop : Tendsto g l atTop)
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hloc : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Icc s t,
        T.IsRdContinuousAt f' τ ∧ T.IsRdContinuousAt g' τ ∧
        T.HasDeltaDerivAt f (f' τ) τ ∧ T.HasDeltaDerivAt g (g' τ) τ ∧ 0 < g' τ)
    (hbound : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, f' τ / g' τ ≤ β) :
    ∀ᶠ t in l, f t / g t ≤ β + ε := by
  have hneg := lhopital_infty_lower (T := T) (l := l) (f := fun t ↦ -f t)
    (f' := fun t ↦ -f' t) (g := g) (g' := g') (α := -β) (ε := ε) hε
    hgTop hsupport
    (hloc.mono fun s hs ↦ hs.mono fun t ⟨hst, hIcc⟩ ↦
      ⟨hst, fun τ hτ ↦
        ⟨(hIcc τ hτ).1.neg, (hIcc τ hτ).2.1, (hIcc τ hτ).2.2.1.neg, (hIcc τ hτ).2.2.2⟩⟩)
    (hbound.mono fun s hs ↦ hs.mono fun t ⟨hst, hratio⟩ ↦
      ⟨hst, fun τ hτ ↦ by rw [neg_div]; linarith [hratio τ hτ]⟩)
  filter_upwards [hneg] with t ht
  rw [neg_div] at ht
  linarith

/-- **L'Hôpital's Rule, infinity form** (Bohner & Peterson, Theorem 1.120), in a
two-sided estimate form with interval-local regularity hypotheses. -/
theorem lhopital_infty_sandwich {α β : ℝ}
    (hgTop : Tendsto g l atTop)
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hloc : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Icc s t,
        T.IsRdContinuousAt f' τ ∧ T.IsRdContinuousAt g' τ ∧
        T.HasDeltaDerivAt f (f' τ) τ ∧ T.HasDeltaDerivAt g (g' τ) τ ∧ 0 < g' τ)
    (hbound : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t,
        α ≤ f' τ / g' τ ∧ f' τ / g' τ ≤ β)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, α - ε ≤ f t / g t ∧ f t / g t ≤ β + ε :=
  (lhopital_infty_lower hε hgTop hsupport hloc
    (hbound.mono fun _ hs ↦ hs.mono fun _ ⟨hst, h⟩ ↦ ⟨hst, fun τ hτ ↦ (h τ hτ).1⟩)).and
  (lhopital_infty_upper hε hgTop hsupport hloc
    (hbound.mono fun _ hs ↦ hs.mono fun _ ⟨hst, h⟩ ↦ ⟨hst, fun τ hτ ↦ (h τ hτ).2⟩))

/-- Finite-`r` L'Hôpital rule in the infinity form. -/
theorem lhopital_infty {r : ℝ}
    (hgTop : Tendsto g l atTop)
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hloc : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Icc s t,
        T.IsRdContinuousAt f' τ ∧ T.IsRdContinuousAt g' τ ∧
        T.HasDeltaDerivAt f (f' τ) τ ∧ T.HasDeltaDerivAt g (g' τ) τ ∧ 0 < g' τ)
    (hbound : ∀ ε > 0, ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t,
        r - ε ≤ f' τ / g' τ ∧ f' τ / g' τ ≤ r + ε) :
    Tendsto (fun t ↦ f t / g t) l (𝓝 r) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 4 := by linarith
  have hsand := lhopital_infty_sandwich (α := r - ε / 4) (β := r + ε / 4)
    hgTop hsupport hloc (hbound (ε / 4) hε') hε'
  filter_upwards [hsand] with t ht
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Finite-ratio L'Hôpital rule at a finite left-dense point, with neighborhood-local hypotheses. -/
theorem lhopital_infty_leftLimit {T : TimeScale} {t₀ r : ℝ}
    (hld : T.IsLeftDense t₀)
    {f g f' g' : ℝ → ℝ}
    (hf'rd : ∀ᶠ t in T.leftLimitFilter t₀, T.IsRdContinuousAt f' t)
    (hg'rd : ∀ᶠ t in T.leftLimitFilter t₀, T.IsRdContinuousAt g' t)
    (hdf : ∀ᶠ t in T.leftLimitFilter t₀, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ᶠ t in T.leftLimitFilter t₀, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g (T.leftLimitFilter t₀) atTop)
    (hg'pos : ∀ᶠ t in T.leftLimitFilter t₀, 0 < g' t)
    (hlim : Tendsto (fun t ↦ f' t / g' t) (T.leftLimitFilter t₀) (𝓝 r)) :
    Tendsto (fun t ↦ f t / g t) (T.leftLimitFilter t₀) (𝓝 r) := by
  have hloc := leftLimit_eventually_Icc (hf'rd.and (hg'rd.and (hdf.and (hdg.and hg'pos))))
  apply @lhopital_infty T (T.leftLimitFilter t₀)
    (T.leftLimitFilter_neBot hld) f g f' g' r hgTop
    (eventually_mem_leftLimitFilter T t₀) hloc
  intro ε hε
  have hratio : ∀ᶠ t in T.leftLimitFilter t₀,
      r - ε ≤ f' t / g' t ∧ f' t / g' t ≤ r + ε := by
    filter_upwards [
      hlim.eventually (Ioo_mem_nhds (a := r - ε) (b := r + ε) (x := r)
        (by linarith) (by linarith))] with t ht
    exact ⟨ht.1.le, ht.2.le⟩
  exact leftLimit_eventually_between_intervals hratio

/-- Finite-ratio L'Hôpital rule at `+∞` from convergence on the time-scale `atTop` filter,
with neighborhood-local hypotheses. -/
theorem lhopital_infty_atTopFilter {T : TimeScale} {r : ℝ}
    (hT : ¬BddAbove (T : Set ℝ))
    {f g f' g' : ℝ → ℝ}
    (hf'rd : ∀ᶠ t in T.atTopFilter, T.IsRdContinuousAt f' t)
    (hg'rd : ∀ᶠ t in T.atTopFilter, T.IsRdContinuousAt g' t)
    (hdf : ∀ᶠ t in T.atTopFilter, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ᶠ t in T.atTopFilter, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g T.atTopFilter atTop)
    (hg'pos : ∀ᶠ t in T.atTopFilter, 0 < g' t)
    (hlim : Tendsto (fun t ↦ f' t / g' t) T.atTopFilter (𝓝 r)) :
    Tendsto (fun t ↦ f t / g t) T.atTopFilter (𝓝 r) := by
  have hloc := atTop_eventually_Icc (hf'rd.and (hg'rd.and (hdf.and (hdg.and hg'pos))))
  apply @lhopital_infty T T.atTopFilter (T.atTopFilter_neBot hT) f g f' g' r
    hgTop (eventually_mem_atTopFilter T) hloc
  intro ε hε
  have hratio : ∀ᶠ t in T.atTopFilter,
      r - ε ≤ f' t / g' t ∧ f' t / g' t ≤ r + ε := by
    filter_upwards [
      hlim.eventually (Ioo_mem_nhds (a := r - ε) (b := r + ε) (x := r)
        (by linarith) (by linarith))] with t ht
    exact ⟨ht.1.le, ht.2.le⟩
  exact atTop_eventually_between_intervals hratio

/-- **L'Hôpital's Rule, infinity form, derivative quotient tending to `+∞`**
(Bohner & Peterson, Theorem 1.120). -/
theorem lhopital_infty_atTop
    (hgTop : Tendsto g l atTop)
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hloc : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Icc s t,
        T.IsRdContinuousAt f' τ ∧ T.IsRdContinuousAt g' τ ∧
        T.HasDeltaDerivAt f (f' τ) τ ∧ T.HasDeltaDerivAt g (g' τ) τ ∧ 0 < g' τ)
    (hbound : ∀ M : ℝ, ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, M ≤ f' τ / g' τ) :
    Tendsto (fun t ↦ f t / g t) l atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  have he := lhopital_infty_lower (α := M + 1) (ε := 1 / 2) (by norm_num)
    hgTop hsupport hloc (hbound (M + 1))
  filter_upwards [he] with t ht
  linarith

/-- **L'Hôpital's Rule, infinity form, derivative quotient tending to `-∞`**
(Bohner & Peterson, Theorem 1.120). -/
theorem lhopital_infty_atBot
    (hgTop : Tendsto g l atTop)
    (hsupport : ∀ᶠ t in l, t ∈ T)
    (hloc : ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Icc s t,
        T.IsRdContinuousAt f' τ ∧ T.IsRdContinuousAt g' τ ∧
        T.HasDeltaDerivAt f (f' τ) τ ∧ T.HasDeltaDerivAt g (g' τ) τ ∧ 0 < g' τ)
    (hbound : ∀ M : ℝ, ∀ᶠ s in l, ∀ᶠ t in l, s < t ∧
      ∀ τ ∈ (T : Set ℝ) ∩ Ico s t, f' τ / g' τ ≤ M) :
    Tendsto (fun t ↦ f t / g t) l atBot := by
  refine tendsto_atBot.2 fun M ↦ ?_
  have he := lhopital_infty_upper (β := M - 1) (ε := 1 / 2) (by norm_num)
    hgTop hsupport hloc (hbound (M - 1))
  filter_upwards [he] with t ht
  linarith

/-- L'Hôpital rule with an infinite derivative quotient at a finite left-dense point,
with neighborhood-local hypotheses. -/
theorem lhopital_infty_leftLimit_atTop {T : TimeScale} {t₀ : ℝ}
    (hld : T.IsLeftDense t₀)
    {f g f' g' : ℝ → ℝ}
    (hf'rd : ∀ᶠ t in T.leftLimitFilter t₀, T.IsRdContinuousAt f' t)
    (hg'rd : ∀ᶠ t in T.leftLimitFilter t₀, T.IsRdContinuousAt g' t)
    (hdf : ∀ᶠ t in T.leftLimitFilter t₀, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ᶠ t in T.leftLimitFilter t₀, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g (T.leftLimitFilter t₀) atTop)
    (hg'pos : ∀ᶠ t in T.leftLimitFilter t₀, 0 < g' t)
    (hlim : Tendsto (fun t ↦ f' t / g' t) (T.leftLimitFilter t₀) atTop) :
    Tendsto (fun t ↦ f t / g t) (T.leftLimitFilter t₀) atTop := by
  have hloc := leftLimit_eventually_Icc (hf'rd.and (hg'rd.and (hdf.and (hdg.and hg'pos))))
  apply @lhopital_infty_atTop T (T.leftLimitFilter t₀)
    (T.leftLimitFilter_neBot hld) f g f' g' hgTop
    (eventually_mem_leftLimitFilter T t₀) hloc
  intro M
  have hratio : ∀ᶠ t in T.leftLimitFilter t₀, M ≤ f' t / g' t := by
    filter_upwards [hlim.eventually (eventually_gt_atTop M)] with t ht
    linarith
  exact leftLimit_eventually_between_intervals hratio

/-- L'Hôpital rule with an infinite derivative quotient at `+∞`, with neighborhood-local
hypotheses. -/
theorem lhopital_infty_atTopFilter_atTop {T : TimeScale}
    (hT : ¬BddAbove (T : Set ℝ))
    {f g f' g' : ℝ → ℝ}
    (hf'rd : ∀ᶠ t in T.atTopFilter, T.IsRdContinuousAt f' t)
    (hg'rd : ∀ᶠ t in T.atTopFilter, T.IsRdContinuousAt g' t)
    (hdf : ∀ᶠ t in T.atTopFilter, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ᶠ t in T.atTopFilter, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g T.atTopFilter atTop)
    (hg'pos : ∀ᶠ t in T.atTopFilter, 0 < g' t)
    (hlim : Tendsto (fun t ↦ f' t / g' t) T.atTopFilter atTop) :
    Tendsto (fun t ↦ f t / g t) T.atTopFilter atTop := by
  have hloc := atTop_eventually_Icc (hf'rd.and (hg'rd.and (hdf.and (hdg.and hg'pos))))
  apply @lhopital_infty_atTop T T.atTopFilter (T.atTopFilter_neBot hT) f g f' g'
    hgTop (eventually_mem_atTopFilter T) hloc
  intro M
  have hratio : ∀ᶠ t in T.atTopFilter, M ≤ f' t / g' t := by
    filter_upwards [hlim.eventually (eventually_gt_atTop M)] with t ht
    linarith
  exact atTop_eventually_between_intervals hratio

/-- L'Hôpital rule with a derivative quotient tending to `-∞` at a finite left-dense point,
with neighborhood-local hypotheses. -/
theorem lhopital_infty_leftLimit_atBot {T : TimeScale} {t₀ : ℝ}
    (hld : T.IsLeftDense t₀)
    {f g f' g' : ℝ → ℝ}
    (hf'rd : ∀ᶠ t in T.leftLimitFilter t₀, T.IsRdContinuousAt f' t)
    (hg'rd : ∀ᶠ t in T.leftLimitFilter t₀, T.IsRdContinuousAt g' t)
    (hdf : ∀ᶠ t in T.leftLimitFilter t₀, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ᶠ t in T.leftLimitFilter t₀, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g (T.leftLimitFilter t₀) atTop)
    (hg'pos : ∀ᶠ t in T.leftLimitFilter t₀, 0 < g' t)
    (hlim : Tendsto (fun t ↦ f' t / g' t) (T.leftLimitFilter t₀) atBot) :
    Tendsto (fun t ↦ f t / g t) (T.leftLimitFilter t₀) atBot := by
  have hloc := leftLimit_eventually_Icc (hf'rd.and (hg'rd.and (hdf.and (hdg.and hg'pos))))
  apply @lhopital_infty_atBot T (T.leftLimitFilter t₀)
    (T.leftLimitFilter_neBot hld) f g f' g' hgTop
    (eventually_mem_leftLimitFilter T t₀) hloc
  intro M
  have hratio : ∀ᶠ t in T.leftLimitFilter t₀, f' t / g' t ≤ M := by
    filter_upwards [hlim.eventually (eventually_lt_atBot M)] with t ht
    linarith
  exact leftLimit_eventually_between_intervals hratio

/-- L'Hôpital rule with a derivative quotient tending to `-∞` at `+∞`, with neighborhood-local
hypotheses. -/
theorem lhopital_infty_atTopFilter_atBot {T : TimeScale}
    (hT : ¬BddAbove (T : Set ℝ))
    {f g f' g' : ℝ → ℝ}
    (hf'rd : ∀ᶠ t in T.atTopFilter, T.IsRdContinuousAt f' t)
    (hg'rd : ∀ᶠ t in T.atTopFilter, T.IsRdContinuousAt g' t)
    (hdf : ∀ᶠ t in T.atTopFilter, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ᶠ t in T.atTopFilter, T.HasDeltaDerivAt g (g' t) t)
    (hgTop : Tendsto g T.atTopFilter atTop)
    (hg'pos : ∀ᶠ t in T.atTopFilter, 0 < g' t)
    (hlim : Tendsto (fun t ↦ f' t / g' t) T.atTopFilter atBot) :
    Tendsto (fun t ↦ f t / g t) T.atTopFilter atBot := by
  have hloc := atTop_eventually_Icc (hf'rd.and (hg'rd.and (hdf.and (hdg.and hg'pos))))
  apply @lhopital_infty_atBot T T.atTopFilter (T.atTopFilter_neBot hT) f g f' g'
    hgTop (eventually_mem_atTopFilter T) hloc
  intro M
  have hratio : ∀ᶠ t in T.atTopFilter, f' t / g' t ≤ M := by
    filter_upwards [hlim.eventually (eventually_lt_atBot M)] with t ht
    linarith
  exact atTop_eventually_between_intervals hratio

end LHopitalInfinity

end TimeScale

end
