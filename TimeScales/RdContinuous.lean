/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TimeScales.Basic

/-!
# Regulated and rd-Continuous Functions on Time Scales

This file formalizes regulated functions and rd-continuous functions (`C_rd`) from
Section 1.4 of Martin Bohner and Allan Peterson, *Dynamic Equations on Time Scales:
An Introduction with Applications* (Birkhäuser, 2001).

## Main definitions

* `TimeScale.IsRegulated T f`: `f` has finite right-sided limits at all right-dense points
  and finite left-sided limits at all left-dense points (Definition 1.57).
* `TimeScale.IsRdContinuous T f`: `f` is continuous within `T` at every point `t ∈ T` with
  `σ(t) = t` (i.e. all right-dense points, and left-continuous at a left-dense maximum; isolated
  maxima are automatically continuous) and has finite left-sided limits at all left-dense points
  (Definition 1.58). Note that requiring continuity at a left-dense maximum ensures
  `C_rd([a, b]) = C([a, b])` and guarantees that the Fundamental Theorem of Calculus
  (Theorem 1.74) and IVP existence (Theorem 2.33) hold at every point of `T^κ` without
  endpoint exceptions.

## Main results

* `TimeScale.isRdContinuous_mu`: The graininess `μ` is always rd-continuous, and tends to `0`
  from the left at every left-dense point.
* `TimeScale.IsRdContinuous.sigmaComp`: If `f` is rd-continuous, then `f ∘ σ` is rd-continuous
  (Theorem 1.60).
* `TimeScale.IsRdContinuous.exists_norm_le_on_Icc`: Every rd-continuous function into a normed
  space is bounded on `(T : Set ℝ) ∩ [a, b]` (Theorem 1.65).
* `TimeScale.IsRdContinuous.continuousOn_diff_rightScattered`: Every rd-continuous function is
  continuous on `T \ T.rightScatteredSet`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

section Defs

variable {α : Type*} [TopologicalSpace α]

/-- A function `f : ℝ → α` is *regulated* on `T` if its right-sided limits exist at all
right-dense points and its left-sided limits exist at all left-dense points
(Bohner & Peterson, Definition 1.57). -/
structure IsRegulated (T : TimeScale) (f : ℝ → α) : Prop where
  /-- Existence of right-sided limits at right-dense points. -/
  exists_right_limit : ∀ t, T.IsRightDense t →
    ∃ l, Tendsto f (𝓝[(T : Set ℝ) ∩ Ioi t] t) (𝓝 l)
  /-- Existence of left-sided limits at left-dense points. -/
  exists_left_limit : ∀ t, T.IsLeftDense t →
    ∃ l, Tendsto f (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 l)

/-- A function `f : ℝ → α` is *rd-continuous* (`f ∈ C_rd`) on `T` if it is continuous within `T`
at every point `t ∈ T` with `σ(t) = t` and its left-sided limits exist at all left-dense points
(Bohner & Peterson, Definition 1.58). -/
structure IsRdContinuous (T : TimeScale) (f : ℝ → α) : Prop where
  /-- Continuity within `T` at every point with `σ(t) = t`. -/
  continuousWithinAt_of_sigma_eq : ∀ t ∈ T, T.σ t = t → ContinuousWithinAt f (T : Set ℝ) t
  /-- Existence of finite left-sided limits at all left-dense points. -/
  exists_left_limit : ∀ t, T.IsLeftDense t →
    ∃ l, Tendsto f (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 l)

/-- A function `f : ℝ → α` is *rd-continuous at `t`* on `T` if it is continuous within `T` at `t`
whenever `σ(t) = t` and has a finite left-sided limit at `t` whenever `t` is left-dense. -/
structure IsRdContinuousAt (T : TimeScale) (f : ℝ → α) (t : ℝ) : Prop where
  /-- Continuity within `T` at `t` when `σ(t) = t`. -/
  continuousWithinAt_of_sigma_eq : T.σ t = t → ContinuousWithinAt f (T : Set ℝ) t
  /-- Existence of a finite left-sided limit at `t` when `t` is left-dense. -/
  exists_left_limit : T.IsLeftDense t →
    ∃ l, Tendsto f (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 l)

end Defs

section BasicProperties

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
variable {T : TimeScale} {f g : ℝ → α}

theorem IsRdContinuous.isRdContinuousAt (hf : T.IsRdContinuous f) {t : ℝ} (ht : t ∈ T) :
    T.IsRdContinuousAt f t where
  continuousWithinAt_of_sigma_eq hσ := hf.continuousWithinAt_of_sigma_eq t ht hσ
  exists_left_limit hld := hf.exists_left_limit t hld

theorem isRdContinuous_iff_forall_isRdContinuousAt :
    T.IsRdContinuous f ↔ ∀ t ∈ T, T.IsRdContinuousAt f t where
  mp hf _ ht := hf.isRdContinuousAt ht
  mpr h :=
    { continuousWithinAt_of_sigma_eq := fun t ht hσ ↦ (h t ht).continuousWithinAt_of_sigma_eq hσ
      exists_left_limit := fun t hld ↦ (h t hld.mem).exists_left_limit hld }

theorem isRdContinuousAt_const (T : TimeScale) (c : α) (t : ℝ) :
    T.IsRdContinuousAt (fun _ ↦ c) t where
  continuousWithinAt_of_sigma_eq _ := continuousWithinAt_const
  exists_left_limit _ := ⟨c, tendsto_const_nhds⟩

theorem IsRdContinuousAt.of_continuousWithinAt {t : ℝ}
    (hf : ContinuousWithinAt f (T : Set ℝ) t) : T.IsRdContinuousAt f t where
  continuousWithinAt_of_sigma_eq _ := hf
  exists_left_limit _ := ⟨f t, hf.tendsto.mono_left (nhdsWithin_mono t inter_subset_left)⟩

theorem IsRdContinuousAt.congr_of_eventuallyEq {t : ℝ} (hf : T.IsRdContinuousAt f t)
    (heq : f =ᶠ[𝓝[(T : Set ℝ)] t] g) (heqt : f t = g t) :
    T.IsRdContinuousAt g t where
  continuousWithinAt_of_sigma_eq hσ :=
    (hf.continuousWithinAt_of_sigma_eq hσ).congr_of_eventuallyEq heq.symm heqt.symm
  exists_left_limit hld := by
    obtain ⟨l, hl⟩ := hf.exists_left_limit hld
    exact ⟨l, hl.congr' (heq.filter_mono (nhdsWithin_mono t inter_subset_left))⟩

theorem IsRdContinuousAt.congr {t : ℝ} (hf : T.IsRdContinuousAt f t) (ht : t ∈ T)
    (heq : ∀ s ∈ T, f s = g s) : T.IsRdContinuousAt g t :=
  hf.congr_of_eventuallyEq (mem_of_superset self_mem_nhdsWithin heq) (heq t ht)

theorem IsRdContinuousAt.add {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {f g : ℝ → E} {t : ℝ}
    (hf : T.IsRdContinuousAt f t) (hg : T.IsRdContinuousAt g t) :
    T.IsRdContinuousAt (fun s ↦ f s + g s) t where
  continuousWithinAt_of_sigma_eq hσ :=
    (hf.continuousWithinAt_of_sigma_eq hσ).add (hg.continuousWithinAt_of_sigma_eq hσ)
  exists_left_limit hld := by
    obtain ⟨lf, hlf⟩ := hf.exists_left_limit hld
    obtain ⟨lg, hlg⟩ := hg.exists_left_limit hld
    exact ⟨lf + lg, hlf.add hlg⟩

theorem IsRdContinuousAt.neg {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousNeg E]
    {f : ℝ → E} {t : ℝ} (hf : T.IsRdContinuousAt f t) :
    T.IsRdContinuousAt (fun s ↦ -f s) t where
  continuousWithinAt_of_sigma_eq hσ := (hf.continuousWithinAt_of_sigma_eq hσ).neg
  exists_left_limit hld := by
    obtain ⟨l, hl⟩ := hf.exists_left_limit hld
    exact ⟨-l, hl.neg⟩

theorem IsRdContinuousAt.sub {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousSub E]
    {f g : ℝ → E} {t : ℝ} (hf : T.IsRdContinuousAt f t) (hg : T.IsRdContinuousAt g t) :
    T.IsRdContinuousAt (fun s ↦ f s - g s) t where
  continuousWithinAt_of_sigma_eq hσ :=
    (hf.continuousWithinAt_of_sigma_eq hσ).sub (hg.continuousWithinAt_of_sigma_eq hσ)
  exists_left_limit hld := by
    obtain ⟨lf, hlf⟩ := hf.exists_left_limit hld
    obtain ⟨lg, hlg⟩ := hg.exists_left_limit hld
    exact ⟨lf - lg, hlf.sub hlg⟩

theorem IsRdContinuousAt.mul {R : Type*} [Mul R] [TopologicalSpace R] [ContinuousMul R]
    {f g : ℝ → R} {t : ℝ} (hf : T.IsRdContinuousAt f t) (hg : T.IsRdContinuousAt g t) :
    T.IsRdContinuousAt (fun s ↦ f s * g s) t where
  continuousWithinAt_of_sigma_eq hσ :=
    (hf.continuousWithinAt_of_sigma_eq hσ).mul (hg.continuousWithinAt_of_sigma_eq hσ)
  exists_left_limit hld := by
    obtain ⟨lf, hlf⟩ := hf.exists_left_limit hld
    obtain ⟨lg, hlg⟩ := hg.exists_left_limit hld
    exact ⟨lf * lg, hlf.mul hlg⟩

theorem IsRdContinuousAt.smul {R E : Type*} [SMul R E] [TopologicalSpace R]
    [TopologicalSpace E] [ContinuousSMul R E] {c : ℝ → R} {f : ℝ → E} {t : ℝ}
    (hc : T.IsRdContinuousAt c t) (hf : T.IsRdContinuousAt f t) :
    T.IsRdContinuousAt (fun s ↦ c s • f s) t where
  continuousWithinAt_of_sigma_eq hσ :=
    (hc.continuousWithinAt_of_sigma_eq hσ).smul (hf.continuousWithinAt_of_sigma_eq hσ)
  exists_left_limit hld := by
    obtain ⟨lc, hlc⟩ := hc.exists_left_limit hld
    obtain ⟨lf, hlf⟩ := hf.exists_left_limit hld
    exact ⟨lc • lf, hlc.smul hlf⟩

theorem IsRdContinuousAt.const_smul {R E : Type*} [SMul R E] [TopologicalSpace R]
    [TopologicalSpace E] [ContinuousSMul R E] (c : R) {f : ℝ → E} {t : ℝ}
    (hf : T.IsRdContinuousAt f t) : T.IsRdContinuousAt (fun s ↦ c • f s) t :=
  (T.isRdContinuousAt_const c t).smul hf

theorem IsRdContinuousAt.const_mul {R : Type*} [Mul R] [TopologicalSpace R] [ContinuousMul R]
    (c : R) {f : ℝ → R} {t : ℝ} (hf : T.IsRdContinuousAt f t) :
    T.IsRdContinuousAt (fun s ↦ c * f s) t where
  continuousWithinAt_of_sigma_eq hσ :=
    continuousWithinAt_const.mul (hf.continuousWithinAt_of_sigma_eq hσ)
  exists_left_limit hld := by
    obtain ⟨l, hl⟩ := hf.exists_left_limit hld
    exact ⟨c * l, tendsto_const_nhds.mul hl⟩

theorem IsRdContinuous.continuousWithinAt_of_isRightDense (hf : T.IsRdContinuous f)
    {t : ℝ} (hrd : T.IsRightDense t) : ContinuousWithinAt f (T : Set ℝ) t :=
  hf.continuousWithinAt_of_sigma_eq t hrd.mem hrd.sigma_eq

theorem IsRdContinuous.isRegulated (hf : T.IsRdContinuous f) : T.IsRegulated f where
  exists_right_limit t hrd :=
    ⟨f t, (hf.continuousWithinAt_of_isRightDense hrd).tendsto.mono_left
      (nhdsWithin_mono t inter_subset_left)⟩
  exists_left_limit := hf.exists_left_limit

/-- Every continuous function on `T` is rd-continuous (Theorem 1.60(i)). -/
theorem IsRdContinuous.of_continuousOn (h : ContinuousOn f (T : Set ℝ)) :
    T.IsRdContinuous f where
  continuousWithinAt_of_sigma_eq t ht _ := h t ht
  exists_left_limit t hld :=
    ⟨f t, (h t hld.mem).tendsto.mono_left (nhdsWithin_mono t inter_subset_left)⟩

theorem IsRdContinuous.of_continuous (h : Continuous f) : T.IsRdContinuous f :=
  .of_continuousOn h.continuousOn

theorem isRdContinuous_const (T : TimeScale) (c : α) : T.IsRdContinuous (fun _ ↦ c) :=
  .of_continuous continuous_const

theorem isRdContinuous_id (T : TimeScale) : T.IsRdContinuous (fun t : ℝ ↦ t) :=
  .of_continuous continuous_id

theorem IsRdContinuous.congr (hf : T.IsRdContinuous f) (heq : ∀ t ∈ T, f t = g t) :
    T.IsRdContinuous g where
  continuousWithinAt_of_sigma_eq t ht hσ :=
    (hf.continuousWithinAt_of_sigma_eq t ht hσ).congr (fun s hs ↦ (heq s hs).symm) (heq t ht).symm
  exists_left_limit t hld := by
    obtain ⟨l, hl⟩ := hf.exists_left_limit t hld
    refine ⟨l, hl.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact heq s hs.1

theorem IsRdContinuous.comp_continuous (hf : T.IsRdContinuous f) {h : α → β}
    (hh : Continuous h) : T.IsRdContinuous (fun t ↦ h (f t)) where
  continuousWithinAt_of_sigma_eq t ht hσ :=
    hh.continuousAt.comp_continuousWithinAt (hf.continuousWithinAt_of_sigma_eq t ht hσ)
  exists_left_limit t hld := by
    obtain ⟨l, hl⟩ := hf.exists_left_limit t hld
    exact ⟨h l, (hh.tendsto l).comp hl⟩

/-- Every rd-continuous function is continuous on `T \ T.rightScatteredSet`. -/
theorem IsRdContinuous.continuousOn_diff_rightScattered (hf : T.IsRdContinuous f) :
    ContinuousOn f ((T : Set ℝ) \ T.rightScatteredSet) := by
  intro t ⟨htT, hnrs⟩
  have hσ : T.σ t = t := by
    rcases T.sigma_eq_self_or_isRightScattered htT with h | hrs
    · exact h
    · exact absurd hrs hnrs
  exact (hf.continuousWithinAt_of_sigma_eq t htT hσ).mono sdiff_subset

end BasicProperties

section GraininessAndSigma

variable (T : TimeScale)

/-- At any left-dense point `t`, the graininess `μ(s)` tends to `0` as `s → t⁻` within `T`. -/
theorem tendsto_mu_left_zero {t : ℝ} (hld : T.IsLeftDense t) :
    Tendsto T.μ (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨ε, hε, fun s hsdist ⟨_, hslt⟩ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (T.mu_nonneg s)]
  have hle : T.μ s ≤ t - s := sub_le_sub_right (T.sigma_le_of_lt hld.mem hslt) s
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hslt)] at hsdist
  linarith

/-- At any point `t ∈ T` with `σ(t) = t`, the graininess `μ` is continuous within `T` at `t`. -/
theorem continuousWithinAt_mu_of_sigma_eq {t : ℝ} (ht : t ∈ T) (hσ : T.σ t = t) :
    ContinuousWithinAt T.μ (T : Set ℝ) t := by
  have hμt : T.μ t = 0 := (T.mu_eq_zero_iff t).mpr hσ
  rw [ContinuousWithinAt, hμt, Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  by_cases hrd : T.IsRightDense t
  · obtain ⟨u, huT, htu, huε⟩ := (T.isRightDense_iff ht).mp hrd ε hε
    refine ⟨min ε (u - t), lt_min hε (sub_pos.mpr htu), fun s hsdist hsT ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (T.mu_nonneg s)]
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · have h1 : T.μ s ≤ t - s := sub_le_sub_right (T.sigma_le_of_lt ht hlt) s
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hsdist
      have h2 : t - s < ε := lt_of_lt_of_le hsdist (min_le_left _ _)
      linarith
    · simpa [hμt] using hε
    · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at hsdist
      have hsu : s < u := by
        have := lt_of_lt_of_le hsdist (min_le_right _ _)
        linarith
      have h1 : T.μ s ≤ u - s := sub_le_sub_right (T.sigma_le_of_lt huT hsu) s
      linarith
  · -- Not right-dense and `σ(t) = t`, so `t` is the greatest element of `T`.
    refine ⟨ε, hε, fun s hsdist hsT ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (T.mu_nonneg s)]
    have hle_t : s ≤ t := by
      rcases T.isRightScattered_or_isRightDense_or_isGreatest ht with hrs | hrd' | hmax
      · exact absurd hσ (ne_of_gt hrs.lt_sigma)
      · exact absurd hrd' hrd
      · exact hmax.2 hsT
    rcases eq_or_lt_of_le hle_t with rfl | hlt
    · simpa [hμt] using hε
    · have h1 : T.μ s ≤ t - s := sub_le_sub_right (T.sigma_le_of_lt ht hlt) s
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hsdist
      linarith

/-- The graininess function `μ` is always rd-continuous on `T` (Bohner & Peterson, Section 1.4). -/
theorem isRdContinuous_mu : T.IsRdContinuous T.μ where
  continuousWithinAt_of_sigma_eq _ ht hσ := T.continuousWithinAt_mu_of_sigma_eq ht hσ
  exists_left_limit _ hld := ⟨0, T.tendsto_mu_left_zero hld⟩

/-- If `t ∈ T` satisfies `σ(t) = t`, then `σ` maps `𝓝[T] t` into `𝓝[T] t`. -/
theorem tendsto_sigma_nhdsWithin_of_sigma_eq {t : ℝ} (ht : t ∈ T) (hσ : T.σ t = t) :
    Tendsto T.σ (𝓝[(T : Set ℝ)] t) (𝓝[(T : Set ℝ)] t) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hμ : Tendsto T.μ (𝓝[(T : Set ℝ)] t) (𝓝 0) := by
      have h := T.continuousWithinAt_mu_of_sigma_eq ht hσ
      rwa [ContinuousWithinAt, (T.mu_eq_zero_iff t).mpr hσ] at h
    have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[(T : Set ℝ)] t) (𝓝 t) :=
      continuousWithinAt_id
    have hadd := hid.add hμ
    rw [add_zero] at hadd
    exact hadd.congr fun s ↦ by unfold TimeScale.μ; ring
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact T.sigma_mem hs

/-- If `t` is left-dense, then `σ` maps `𝓝[T ∩ Iio t] t` into `𝓝[T ∩ Iio t] t`. -/
theorem tendsto_sigma_nhdsWithin_Iio {t : ℝ} (hld : T.IsLeftDense t) :
    Tendsto T.σ (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝[(T : Set ℝ) ∩ Iio t] t) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hμ := T.tendsto_mu_left_zero hld
    have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 t) :=
      continuousWithinAt_id
    have hadd := hid.add hμ
    rw [add_zero] at hadd
    exact hadd.congr fun s ↦ by unfold TimeScale.μ; ring
  · filter_upwards [self_mem_nhdsWithin] with s ⟨hsT, hslt⟩
    refine ⟨T.sigma_mem hsT, ?_⟩
    -- Since `t` is left-dense, there is `u ∈ T` with `s < u < t`, so `σ(s) ≤ u < t`.
    obtain ⟨u, huT, hsu, hut⟩ := (T.isLeftDense_iff hld.mem).mp hld (t - s) (sub_pos.mpr hslt)
    exact (T.sigma_le_of_lt huT (by linarith)).trans_lt hut

/-- **Theorem 1.60(ii)**: If `f` is rd-continuous on `T`, then `f^σ = f ∘ σ` is rd-continuous. -/
theorem IsRdContinuous.sigmaComp {α : Type*} [TopologicalSpace α] {T : TimeScale} {f : ℝ → α}
    (hf : T.IsRdContinuous f) : T.IsRdContinuous (T.sigmaComp f) where
  continuousWithinAt_of_sigma_eq t ht hσ := by
    change Tendsto (fun s ↦ f (T.σ s)) (𝓝[(T : Set ℝ)] t) (𝓝 (f (T.σ t)))
    rw [hσ]
    exact (hf.continuousWithinAt_of_sigma_eq t ht hσ).tendsto.comp
      (T.tendsto_sigma_nhdsWithin_of_sigma_eq ht hσ)
  exists_left_limit t hld := by
    obtain ⟨l, hl⟩ := hf.exists_left_limit t hld
    exact ⟨l, hl.comp (T.tendsto_sigma_nhdsWithin_Iio hld)⟩

/-- **Theorem 1.60(ii)**: The forward jump operator `σ` is rd-continuous on `T`. -/
theorem isRdContinuous_sigma (T : TimeScale) : T.IsRdContinuous T.σ :=
  (isRdContinuous_id T).sigmaComp

end GraininessAndSigma

section AlgebraicClosure

variable {T : TimeScale}

theorem IsRdContinuous.add {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {f g : ℝ → E} (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g) :
    T.IsRdContinuous (fun t ↦ f t + g t) where
  continuousWithinAt_of_sigma_eq t ht hσ :=
    (hf.continuousWithinAt_of_sigma_eq t ht hσ).add (hg.continuousWithinAt_of_sigma_eq t ht hσ)
  exists_left_limit t hld := by
    obtain ⟨lf, hlf⟩ := hf.exists_left_limit t hld
    obtain ⟨lg, hlg⟩ := hg.exists_left_limit t hld
    exact ⟨lf + lg, hlf.add hlg⟩

theorem IsRdContinuous.neg {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousNeg E]
    {f : ℝ → E} (hf : T.IsRdContinuous f) : T.IsRdContinuous (fun t ↦ -f t) where
  continuousWithinAt_of_sigma_eq t ht hσ :=
    (hf.continuousWithinAt_of_sigma_eq t ht hσ).neg
  exists_left_limit t hld := by
    obtain ⟨l, hl⟩ := hf.exists_left_limit t hld
    exact ⟨-l, hl.neg⟩

theorem IsRdContinuous.sub {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousSub E]
    {f g : ℝ → E} (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g) :
    T.IsRdContinuous (fun t ↦ f t - g t) where
  continuousWithinAt_of_sigma_eq t ht hσ :=
    (hf.continuousWithinAt_of_sigma_eq t ht hσ).sub (hg.continuousWithinAt_of_sigma_eq t ht hσ)
  exists_left_limit t hld := by
    obtain ⟨lf, hlf⟩ := hf.exists_left_limit t hld
    obtain ⟨lg, hlg⟩ := hg.exists_left_limit t hld
    exact ⟨lf - lg, hlf.sub hlg⟩

theorem IsRdContinuous.mul {R : Type*} [Mul R] [TopologicalSpace R] [ContinuousMul R]
    {f g : ℝ → R} (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g) :
    T.IsRdContinuous (fun t ↦ f t * g t) where
  continuousWithinAt_of_sigma_eq t ht hσ :=
    (hf.continuousWithinAt_of_sigma_eq t ht hσ).mul (hg.continuousWithinAt_of_sigma_eq t ht hσ)
  exists_left_limit t hld := by
    obtain ⟨lf, hlf⟩ := hf.exists_left_limit t hld
    obtain ⟨lg, hlg⟩ := hg.exists_left_limit t hld
    exact ⟨lf * lg, hlf.mul hlg⟩

theorem IsRdContinuous.smul {R E : Type*} [SMul R E] [TopologicalSpace R] [TopologicalSpace E]
    [ContinuousSMul R E] {c : ℝ → R} {f : ℝ → E}
    (hc : T.IsRdContinuous c) (hf : T.IsRdContinuous f) :
    T.IsRdContinuous (fun t ↦ c t • f t) where
  continuousWithinAt_of_sigma_eq t ht hσ :=
    (hc.continuousWithinAt_of_sigma_eq t ht hσ).smul (hf.continuousWithinAt_of_sigma_eq t ht hσ)
  exists_left_limit t hld := by
    obtain ⟨lc, hlc⟩ := hc.exists_left_limit t hld
    obtain ⟨lf, hlf⟩ := hf.exists_left_limit t hld
    exact ⟨lc • lf, hlc.smul hlf⟩

theorem IsRdContinuous.const_mul {R : Type*} [Mul R] [TopologicalSpace R] [ContinuousMul R]
    (c : R) {f : ℝ → R} (hf : T.IsRdContinuous f) :
    T.IsRdContinuous (fun t ↦ c * f t) :=
  (T.isRdContinuous_const c).mul hf

theorem IsRdContinuous.norm {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} (hf : T.IsRdContinuous f) :
    T.IsRdContinuous (fun t ↦ ‖f t‖) :=
  hf.comp_continuous continuous_norm

/-- Reciprocal of a nonvanishing rd-continuous function whose left limits are nonzero. -/
theorem IsRdContinuous.inv {𝕂 : Type*} [NormedDivisionRing 𝕂] {f : ℝ → 𝕂}
    (hf : T.IsRdContinuous f)
    (h0 : ∀ t ∈ T, T.σ t = t → f t ≠ 0)
    (hl0 : ∀ t, T.IsLeftDense t → ∀ l, Tendsto f (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 l) → l ≠ 0) :
    T.IsRdContinuous (fun t ↦ (f t)⁻¹) where
  continuousWithinAt_of_sigma_eq t ht hσ :=
    (hf.continuousWithinAt_of_sigma_eq t ht hσ).inv₀ (h0 t ht hσ)
  exists_left_limit t hld := by
    obtain ⟨l, hl⟩ := hf.exists_left_limit t hld
    exact ⟨l⁻¹, hl.inv₀ (hl0 t hld l hl)⟩

theorem IsRdContinuous.div {𝕂 : Type*} [NormedField 𝕂] {f g : ℝ → 𝕂}
    (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g)
    (h0 : ∀ t ∈ T, T.σ t = t → g t ≠ 0)
    (hl0 : ∀ t, T.IsLeftDense t → ∀ l, Tendsto g (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 l) → l ≠ 0) :
    T.IsRdContinuous (fun t ↦ f t / g t) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h0 hl0)

end AlgebraicClosure

section Boundedness

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Theorem 1.65 (Boundedness on compact intervals)**: Every regulated (in particular
rd-continuous) function `f : ℝ → E` is bounded on `(T : Set ℝ) ∩ [a, b]`. -/
theorem IsRegulated.exists_norm_le_on_Icc {T : TimeScale} {f : ℝ → E}
    (hf : T.IsRegulated f) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ (T : Set ℝ) ∩ Icc a b, ‖f t‖ ≤ M := by
  -- Every point `x ∈ T` admits an open ball `Metric.ball x δ` on which `‖f‖` is bounded on `T`.
  have hloc : ∀ x ∈ T, ∃ δ > 0, ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ T, dist y x < δ → ‖f y‖ ≤ M := by
    intro x hx
    -- Left bound: `∃ δ₁ > 0, ∃ M₁ ≥ 0, ∀ y ∈ T, x - δ₁ < y → y < x → ‖f y‖ ≤ M₁`.
    have hleft : ∃ δ₁ > 0, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
        ∀ y ∈ T, x - δ₁ < y → y < x → ‖f y‖ ≤ M₁ := by
      by_cases hld : T.IsLeftDense x
      · obtain ⟨l, hl⟩ := hf.exists_left_limit x hld
        have hev := (Metric.tendsto_nhds.mp hl) 1 one_pos
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ₁, hδ₁, hball⟩ := hev
        refine ⟨δ₁, hδ₁, ‖l‖ + 1, by positivity, fun y hyT hy1 hy2 ↦ ?_⟩
        have hdist : dist y x < δ₁ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hy2)]
          linarith
        have hfy := hball hdist ⟨hyT, hy2⟩
        rw [dist_eq_norm] at hfy
        calc ‖f y‖ = ‖(f y - l) + l‖ := by abel_nf
          _ ≤ ‖f y - l‖ + ‖l‖ := norm_add_le _ _
          _ ≤ ‖l‖ + 1 := by linarith
      · have hev := T.eventually_ge_of_not_isLeftDense hx hld
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ₁, hδ₁, hball⟩ := hev
        refine ⟨δ₁, hδ₁, 0, le_rfl, fun y hyT hy1 hy2 ↦ ?_⟩
        have hdist : dist y x < δ₁ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hy2)]
          linarith
        exact absurd hy2 (not_lt.mpr (hball hdist hyT))
    -- Right bound: `∃ δ₂ > 0, ∃ M₂ ≥ 0, ∀ y ∈ T, x < y → y < x + δ₂ → ‖f y‖ ≤ M₂`.
    have hright : ∃ δ₂ > 0, ∃ M₂ : ℝ, 0 ≤ M₂ ∧
        ∀ y ∈ T, x < y → y < x + δ₂ → ‖f y‖ ≤ M₂ := by
      by_cases hrd : T.IsRightDense x
      · obtain ⟨l, hl⟩ := hf.exists_right_limit x hrd
        have hev := (Metric.tendsto_nhds.mp hl) 1 one_pos
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ₂, hδ₂, hball⟩ := hev
        refine ⟨δ₂, hδ₂, ‖l‖ + 1, by positivity, fun y hyT hy1 hy2 ↦ ?_⟩
        have hdist : dist y x < δ₂ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy1)]
          linarith
        have hfy := hball hdist ⟨hyT, hy1⟩
        rw [dist_eq_norm] at hfy
        calc ‖f y‖ = ‖(f y - l) + l‖ := by abel_nf
          _ ≤ ‖f y - l‖ + ‖l‖ := norm_add_le _ _
          _ ≤ ‖l‖ + 1 := by linarith
      · have hev := T.eventually_le_of_not_isRightDense hx hrd
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ₂, hδ₂, hball⟩ := hev
        refine ⟨δ₂, hδ₂, 0, le_rfl, fun y hyT hy1 hy2 ↦ ?_⟩
        have hdist : dist y x < δ₂ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy1)]
          linarith
        exact absurd hy1 (not_lt.mpr (hball hdist hyT))
    obtain ⟨δ₁, hδ₁, M₁, hM₁, hL⟩ := hleft
    obtain ⟨δ₂, hδ₂, M₂, hM₂, hR⟩ := hright
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max (max M₁ M₂) ‖f x‖,
      le_max_of_le_left (le_max_of_le_left hM₁), fun y hyT hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · have h1 : x - δ₁ < y := by
        have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).1
        linarith
      exact (hL y hyT h1 hlt).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact le_max_right _ _
    · have h2 : y < x + δ₂ := by
        have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))).2
        linarith
      exact (hR y hyT hgt h2).trans ((le_max_right _ _).trans (le_max_left _ _))
  -- Cover the compact set `K = T ∩ [a, b]` by finitely many such balls.
  let K : Set ℝ := (T : Set ℝ) ∩ Icc a b
  have hK : IsCompact K := isCompact_Icc.inter_left T.isClosed
  choose δ hδ M hM hbound using fun x : K ↦ hloc x.1 x.2.1
  have hcover : K ⊆ ⋃ x : K, Metric.ball x.1 (δ x) := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (δ x))
    (fun _ ↦ Metric.isOpen_ball) hcover
  by_cases hsne : s.Nonempty
  · refine ⟨s.sup' hsne (fun x ↦ M x), ?_, fun y hy ↦ ?_⟩
    · obtain ⟨x₀, hx₀⟩ := hsne
      exact (hM x₀).trans (Finset.le_sup' (fun x ↦ M x) hx₀)
    · have hycov := hs hy
      rw [mem_iUnion₂] at hycov
      obtain ⟨x, hx, hyball⟩ := hycov
      exact (hbound x y hy.1 (Metric.mem_ball.mp hyball)).trans (Finset.le_sup' (fun x ↦ M x) hx)
  · refine ⟨0, le_rfl, fun y hy ↦ ?_⟩
    have hycov := hs hy
    rw [Finset.not_nonempty_iff_eq_empty.mp hsne] at hycov
    simp at hycov

/-- Every rd-continuous function `f : ℝ → E` is bounded on `(T : Set ℝ) ∩ [a, b]`. -/
theorem IsRdContinuous.exists_norm_le_on_Icc {T : TimeScale} {f : ℝ → E}
    (hf : T.IsRdContinuous f) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ (T : Set ℝ) ∩ Icc a b, ‖f t‖ ≤ M :=
  hf.isRegulated.exists_norm_le_on_Icc a b

end Boundedness

section Measurability

/-- The indicator `(T : Set ℝ).indicator f` of any rd-continuous function `f : ℝ → E` into a
Borel measurable space `E` is Borel measurable. -/
theorem IsRdContinuous.measurable_indicator {E : Type*} [Zero E] [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] {T : TimeScale} {f : ℝ → E}
    (hf : T.IsRdContinuous f) :
    Measurable ((T : Set ℝ).indicator f) := by
  let S : Set ℝ := (T : Set ℝ) \ T.rightScatteredSet
  have hSmeas : MeasurableSet S :=
    T.isClosed.measurableSet.diff T.countable_rightScatteredSet.measurableSet
  have hcontS : ContinuousOn f S := by
    intro t ⟨htT, htnrs⟩
    have hσ : T.σ t = t := by
      rcases T.sigma_eq_self_or_isRightScattered htT with h | hrs
      · exact h
      · exact absurd hrs htnrs
    exact (hf.continuousWithinAt_of_sigma_eq t htT hσ).mono sdiff_subset
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hTinter : MeasurableSet ((T : Set ℝ) ∩ f ⁻¹' U) := by
    have hsplit : (T : Set ℝ) ∩ f ⁻¹' U =
        (S ∩ f ⁻¹' U) ∪ (T.rightScatteredSet ∩ f ⁻¹' U) := by
      ext t
      simp only [S, mem_inter_iff, mem_union, Set.mem_sdiff, mem_preimage]
      constructor
      · intro ⟨htT, hft⟩
        by_cases hrs : t ∈ T.rightScatteredSet
        · exact Or.inr ⟨hrs, hft⟩
        · exact Or.inl ⟨⟨htT, hrs⟩, hft⟩
      · rintro (⟨⟨htT, _⟩, hft⟩ | ⟨hrs, hft⟩)
        · exact ⟨htT, hft⟩
        · exact ⟨T.rightScatteredSet_subset hrs, hft⟩
    rw [hsplit]
    apply MeasurableSet.union
    · have hopen : ∀ x ∈ S ∩ f ⁻¹' U, ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ V ∩ S ⊆ f ⁻¹' U := by
        intro x ⟨hxS, hfx⟩
        have hnhds : f ⁻¹' U ∈ 𝓝[S] x := (hcontS x hxS) (hU.mem_nhds hfx)
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnhds
        obtain ⟨W, hW, hWsub⟩ := hnhds
        obtain ⟨V, hVW, hVopen, hxV⟩ := mem_nhds_iff.mp hW
        exact ⟨V, hVopen, hxV, (inter_subset_inter_left S hVW).trans hWsub⟩
      choose V hVopen hxV hVsub using hopen
      let W : Set ℝ := ⋃ x : ↥(S ∩ f ⁻¹' U), V x.1 x.2
      have hWopen : IsOpen W := isOpen_iUnion fun x ↦ hVopen x.1 x.2
      have heq : S ∩ f ⁻¹' U = S ∩ W := by
        ext t
        constructor
        · intro ht
          exact ⟨ht.1, mem_iUnion.mpr ⟨⟨t, ht⟩, hxV t ht⟩⟩
        · rintro ⟨htS, htW⟩
          obtain ⟨⟨x, hx⟩, htV⟩ := mem_iUnion.mp htW
          exact ⟨htS, hVsub x hx ⟨htV, htS⟩⟩
      rw [heq]
      exact hSmeas.inter hWopen.measurableSet
    · exact (T.countable_rightScatteredSet.mono inter_subset_left).measurableSet
  by_cases h0 : (0 : E) ∈ U
  · have heq : ((T : Set ℝ).indicator f) ⁻¹' U = ((T : Set ℝ) ∩ f ⁻¹' U) ∪ (T : Set ℝ)ᶜ := by
      ext t
      by_cases ht : t ∈ (T : Set ℝ)
      · simp [ht]
      · simp [ht, h0]
    rw [heq]
    exact hTinter.union T.isClosed.measurableSet.compl
  · have heq : ((T : Set ℝ).indicator f) ⁻¹' U = (T : Set ℝ) ∩ f ⁻¹' U := by
      ext t
      by_cases ht : t ∈ (T : Set ℝ)
      · simp [ht]
      · simp [ht, h0]
    rw [heq]
    exact hTinter

end Measurability

end TimeScale
