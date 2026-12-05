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
      letI := hfilter
      have hnegEvent : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi c] c, x s < 0 :=
        ((hxc c hcT).tendsto.mono_left (nhdsWithin_mono c inter_subset_left)).eventually
          (Iio_mem_nhds hneg)
      have hT : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi c] c, s ∈ T ∧ c < s :=
        self_mem_nhdsWithin
      have hbelow : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi c] c, s < b :=
        nhdsWithin_le_nhds (Iio_mem_nhds hnotb)
      obtain ⟨s, ⟨hsT, hcs⟩, hxs, hsb⟩ := (hT.and (hnegEvent.and hbelow)).exists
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

end TimeScale

end
