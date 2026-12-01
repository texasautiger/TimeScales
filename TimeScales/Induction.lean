/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Basic

/-!
# Induction Principle on Time Scales

This file formalizes the Time Scale Induction Principle (Theorem 1.7 of Bohner and Peterson,
*Dynamic Equations on Time Scales*, 2001), along with filter-based, interval, and backward
variants.

## Main results

* `TimeScale.induction_filter`: The Induction Principle (Theorem 1.7) in filter form.
* `TimeScale.induction`: The Induction Principle (Theorem 1.7) in `ε`-`δ` form.
* `TimeScale.induction_left`: Symmetric backward Induction Principle on `(-∞, t₀] ∩ T`.
* `TimeScale.induction_Icc`: Interval induction on `[a, b] ∩ T`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

/-- **Induction Principle on Time Scales** (Bohner & Peterson, Theorem 1.7), filter form.
Let `t₀ ∈ T` and let `S : ℝ → Prop` satisfy:
1. `S t₀` holds;
2. If `t ∈ T` with `t₀ ≤ t` is right-scattered and `S t` holds, then `S (σ t)` holds;
3. If `t ∈ T` with `t₀ ≤ t` is right-dense and `S t` holds, then `S s` holds eventually
   for `s ∈ T ∩ (t, ∞)` near `t`;
4. If `t ∈ T` with `t₀ < t` is left-dense and `S s` holds for all `s ∈ T ∩ [t₀, t)`,
   then `S t` holds.

Then `S t` holds for all `t ∈ T` with `t₀ ≤ t`. -/
theorem induction_filter (T : TimeScale) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {S : ℝ → Prop}
    (h0 : S t₀)
    (hrs : ∀ t ∈ T, t₀ ≤ t → T.IsRightScattered t → S t → S (T.σ t))
    (hrd : ∀ t ∈ T, t₀ ≤ t → T.IsRightDense t → S t →
      ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi t] t, S s)
    (hld : ∀ t ∈ T, t₀ < t → T.IsLeftDense t →
      (∀ s ∈ T, t₀ ≤ s → s < t → S s) → S t) :
    ∀ t ∈ T, t₀ ≤ t → S t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁T, ht₀t₁, hnt₁⟩ := hnot
  let A : Set ℝ := {t : ℝ | t ∈ T ∧ t₀ ≤ t ∧ ¬S t}
  have hAne : A.Nonempty := ⟨t₁, ht₁T, ht₀t₁, hnt₁⟩
  have hAbdd : BddBelow A := ⟨t₀, fun _ ha ↦ ha.2.1⟩
  set tStar : ℝ := sInf A
  have htStarT : tStar ∈ T := by
    have hmem : tStar ∈ closure A := csInf_mem_closure hAne hAbdd
    have hsub : A ⊆ (T : Set ℝ) := fun _ ha ↦ ha.1
    exact closure_minimal hsub T.isClosed hmem
  have ht₀le : t₀ ≤ tStar := le_csInf hAne (fun _ ha ↦ ha.2.1)
  have hlt_S : ∀ s ∈ T, t₀ ≤ s → s < tStar → S s := by
    intro s hsT ht₀s hslt
    by_contra hns
    exact not_le.mpr hslt (csInf_le hAbdd ⟨hsT, ht₀s, hns⟩)
  -- First show `S tStar` holds.
  have hStStar : S tStar := by
    rcases eq_or_lt_of_le ht₀le with heq | hlt
    · exact heq ▸ h0
    · rcases T.isLeftScattered_or_isLeftDense_or_isLeast htStarT with hls | hld' | hmin
      · have hrT : T.ρ tStar ∈ T := T.rho_mem htStarT
        have ht₀r : t₀ ≤ T.ρ tStar := T.le_rho_of_lt ht₀ hlt
        have hSr : S (T.ρ tStar) := hlt_S (T.ρ tStar) hrT ht₀r hls.rho_lt
        have hrrs : T.IsRightScattered (T.ρ tStar) :=
          T.isRightScattered_rho_of_isLeftScattered hls
        have hSσ : S (T.σ (T.ρ tStar)) := hrs (T.ρ tStar) hrT ht₀r hrrs hSr
        rwa [T.sigma_rho_of_isLeftScattered hls] at hSσ
      · exact hld tStar htStarT hlt hld' hlt_S
      · exact absurd (hmin.2 ht₀) (not_le.mpr hlt)
  -- Hence `tStar ∉ A`, so every element of `A` is strictly greater than `tStar`.
  have hgt_of_mem : ∀ a ∈ A, tStar < a := by
    intro a ha
    have hle : tStar ≤ a := csInf_le hAbdd ha
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact absurd hStStar ha.2.2
    · exact hlt
  -- Obtain a contradiction by inspecting whether `tStar` is right-scattered or right-dense.
  have hex_gt : ∃ s ∈ T, tStar < s := ⟨t₁, ht₁T, hgt_of_mem t₁ ⟨ht₁T, ht₀t₁, hnt₁⟩⟩
  rcases T.isRightScattered_or_isRightDense_or_isGreatest htStarT with hrs' | hrd' | hmax
  · have hlb : ∀ a ∈ A, T.σ tStar ≤ a := fun a ha ↦
      T.sigma_le_of_lt ha.1 (hgt_of_mem a ha)
    exact not_le.mpr hrs'.lt_sigma (le_csInf hAne hlb)
  · have hev := hrd tStar htStarT ht₀le hrd' hStStar
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    have hlb : ∀ a ∈ A, tStar + δ ≤ a := by
      intro a ha
      by_contra hlt
      have hlt' : a < tStar + δ := not_le.mp hlt
      have hgt : tStar < a := hgt_of_mem a ha
      have hdist : dist a tStar < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        linarith
      exact ha.2.2 (hball hdist ⟨ha.1, hgt⟩)
    have hle : tStar + δ ≤ tStar := le_csInf hAne hlb
    linarith
  · obtain ⟨s, hsT, hts⟩ := hex_gt
    exact not_le.mpr hts (hmax.2 hsT)

/-- **Induction Principle on Time Scales** (Bohner & Peterson, Theorem 1.7), `ε`-`δ` form. -/
theorem induction (T : TimeScale) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {S : ℝ → Prop}
    (h0 : S t₀)
    (hrs : ∀ t ∈ T, t₀ ≤ t → T.IsRightScattered t → S t → S (T.σ t))
    (hrd : ∀ t ∈ T, t₀ ≤ t → T.IsRightDense t → S t →
      ∃ δ > 0, ∀ s ∈ T, t < s → s < t + δ → S s)
    (hld : ∀ t ∈ T, t₀ < t → T.IsLeftDense t →
      (∀ s ∈ T, t₀ ≤ s → s < t → S s) → S t) :
    ∀ t ∈ T, t₀ ≤ t → S t := by
  refine T.induction_filter ht₀ h0 hrs (fun t ht ht₀t hrd' hSt ↦ ?_) hld
  obtain ⟨δ, hδ, hS⟩ := hrd t ht ht₀t hrd' hSt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun s hsdist ⟨hsT, hts⟩ ↦ ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)] at hsdist
  exact hS s hsT hts (by linarith)

/-- Interval form of the Induction Principle on `[a, b] ∩ T`. -/
theorem induction_Icc (T : TimeScale) {a b : ℝ} (ha : a ∈ T) {S : ℝ → Prop}
    (h0 : S a)
    (hrs : ∀ t ∈ T, a ≤ t → t < b → T.IsRightScattered t → S t → S (T.σ t))
    (hrd : ∀ t ∈ T, a ≤ t → t < b → T.IsRightDense t → S t →
      ∃ δ > 0, ∀ s ∈ T, t < s → s < t + δ → s ≤ b → S s)
    (hld : ∀ t ∈ T, a < t → t ≤ b → T.IsLeftDense t →
      (∀ s ∈ T, a ≤ s → s < t → S s) → S t) :
    ∀ t ∈ T, a ≤ t → t ≤ b → S t := by
  have hmain : ∀ t ∈ T, a ≤ t → (t ≤ b → S t) := by
    refine T.induction ha (fun _ ↦ h0) ?_ ?_ ?_
    · intro t ht hat hrs' hSt hσb
      have htb : t < b := lt_of_lt_of_le hrs'.lt_sigma hσb
      exact hrs t ht hat htb hrs' (hSt htb.le)
    · intro t ht hat hrd' hSt
      by_cases htb : t < b
      · obtain ⟨δ, hδ, hS⟩ := hrd t ht hat htb hrd' (hSt htb.le)
        exact ⟨δ, hδ, fun s hsT hts hsδ hsb ↦ hS s hsT hts hsδ hsb⟩
      · refine ⟨1, one_pos, fun s _ hts _ hsb ↦ ?_⟩
        linarith
    · intro t ht hat hld' hprev htb
      exact hld t ht hat htb hld' (fun s hsT has hst ↦ hprev s hsT has hst (hst.le.trans htb))
  intro t ht hat htb
  exact hmain t ht hat htb

/-- Symmetric backward Induction Principle on time scales for `t ≤ t₀`. -/
theorem induction_left (T : TimeScale) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {S : ℝ → Prop}
    (h0 : S t₀)
    (hls : ∀ t ∈ T, t ≤ t₀ → T.IsLeftScattered t → S t → S (T.ρ t))
    (hld : ∀ t ∈ T, t ≤ t₀ → T.IsLeftDense t → S t →
      ∃ δ > 0, ∀ s ∈ T, t - δ < s → s < t → S s)
    (hrd : ∀ t ∈ T, t < t₀ → T.IsRightDense t →
      (∀ s ∈ T, t < s → s ≤ t₀ → S s) → S t) :
    ∀ t ∈ T, t ≤ t₀ → S t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁T, ht₁t₀, hnt₁⟩ := hnot
  let A : Set ℝ := {t : ℝ | t ∈ T ∧ t ≤ t₀ ∧ ¬S t}
  have hAne : A.Nonempty := ⟨t₁, ht₁T, ht₁t₀, hnt₁⟩
  have hAbdd : BddAbove A := ⟨t₀, fun _ ha ↦ ha.2.1⟩
  set tStar : ℝ := sSup A
  have htStarT : tStar ∈ T := by
    have hmem : tStar ∈ closure A := csSup_mem_closure hAne hAbdd
    have hsub : A ⊆ (T : Set ℝ) := fun _ ha ↦ ha.1
    exact closure_minimal hsub T.isClosed hmem
  have htStar_le : tStar ≤ t₀ := csSup_le hAne (fun _ ha ↦ ha.2.1)
  have hgt_S : ∀ s ∈ T, tStar < s → s ≤ t₀ → S s := by
    intro s hsT hsgt hst₀
    by_contra hns
    exact not_le.mpr hsgt (le_csSup hAbdd ⟨hsT, hst₀, hns⟩)
  have hStStar : S tStar := by
    rcases eq_or_lt_of_le htStar_le with heq | hlt
    · exact heq.symm ▸ h0
    · rcases T.isRightScattered_or_isRightDense_or_isGreatest htStarT with hrs | hrd' | hmax
      · have hσT : T.σ tStar ∈ T := T.sigma_mem htStarT
        have hσt₀ : T.σ tStar ≤ t₀ := T.sigma_le_of_lt ht₀ hlt
        have hSσ : S (T.σ tStar) := hgt_S (T.σ tStar) hσT hrs.lt_sigma hσt₀
        have hσls : T.IsLeftScattered (T.σ tStar) :=
          T.isLeftScattered_sigma_of_isRightScattered hrs
        have hSρ : S (T.ρ (T.σ tStar)) := hls (T.σ tStar) hσT hσt₀ hσls hSσ
        rwa [T.rho_sigma_of_isRightScattered hrs] at hSρ
      · exact hrd tStar htStarT hlt hrd' hgt_S
      · exact absurd (hmax.2 ht₀) (not_le.mpr hlt)
  have hlt_of_mem : ∀ a ∈ A, a < tStar := by
    intro a ha
    have hle : a ≤ tStar := le_csSup hAbdd ha
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact absurd hStStar ha.2.2
    · exact hlt
  have hex_lt : ∃ s ∈ T, s < tStar := ⟨t₁, ht₁T, hlt_of_mem t₁ ⟨ht₁T, ht₁t₀, hnt₁⟩⟩
  rcases T.isLeftScattered_or_isLeftDense_or_isLeast htStarT with hls' | hld' | hmin
  · have hub : ∀ a ∈ A, a ≤ T.ρ tStar := fun a ha ↦
      T.le_rho_of_lt ha.1 (hlt_of_mem a ha)
    exact not_le.mpr hls'.rho_lt (csSup_le hAne hub)
  · obtain ⟨δ, hδ, hS⟩ := hld tStar htStarT htStar_le hld' hStStar
    have hub : ∀ a ∈ A, a ≤ tStar - δ := by
      intro a ha
      by_contra hgt
      have hgt' : tStar - δ < a := not_le.mp hgt
      exact ha.2.2 (hS a ha.1 hgt' (hlt_of_mem a ha))
    have hle : tStar ≤ tStar - δ := csSup_le hAne hub
    linarith
  · obtain ⟨s, hsT, hst⟩ := hex_lt
    exact not_le.mpr hst (hmin.2 hsT)

end TimeScale
