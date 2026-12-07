/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Matrix.Exponential

/-!
# `Δ`-integrals over `[t, ∞)` (Bohner & Peterson, §5.4)

Section 5.4 uses integrals `∫_t^∞ g(τ) Δτ` with `∫_{t₀}^∞ |g(τ)| Δτ < ∞`. We take them as Bochner
integrals over `[t, ∞)` with respect to the `Δ`-measure, so convergence is absolute.

## Main definitions

* `TimeScale.deltaIntegralIci T g t`: `∫_t^∞ g(τ) Δτ`.

## Main statements

* `TimeScale.Systems.deltaIntegral_add_deltaIntegralIci`: `∫_a^b g + ∫_b^∞ g = ∫_a^∞ g`.
* `TimeScale.Systems.tendsto_deltaIntegralIci`: `∫_t^∞ g → 0` as `t → ∞`.
* `TimeScale.Systems.hasDeltaDerivAt_deltaIntegralIci`: `(∫_t^∞ g)^Δ = -g(t)`.
-/

@[expose] public section
open Set Filter Topology MeasureTheory

namespace TimeScale.Systems

open TimeScale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : TimeScale}

/-- `∫_t^∞ g(τ) Δτ`, the Bochner integral over `[t, ∞)` with respect to `μ_Δ`. -/
noncomputable def _root_.TimeScale.deltaIntegralIci (T : TimeScale) (g : ℝ → E) (t : ℝ) : E :=
  ∫ τ in Ici t, g τ ∂T.deltaMeasure

section Measurable

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [NormedSpace ℝ E] in
theorem _root_.TimeScale.IsRdContinuous.aestronglyMeasurable_restrict {g : ℝ → E}
    (hg : T.IsRdContinuous g) (s : Set ℝ) :
    AEStronglyMeasurable g (T.deltaMeasure.restrict s) :=
  hg.measurable_indicator.stronglyMeasurable.aestronglyMeasurable.congr
    (ae_restrict_of_ae (T.ae_eq_indicator_deltaMeasure g).symm)

omit [NormedSpace ℝ E] in
/-- An rd-continuous function dominated on `T ∩ [a, ∞)` by an integrable function is integrable
on `[a, ∞)`. -/
theorem integrableOn_Ici_of_norm_le {g : ℝ → E} (hg : T.IsRdContinuous g) {h : ℝ → ℝ} {a : ℝ}
    (hh : IntegrableOn h (Ici a) T.deltaMeasure) (hle : ∀ τ ∈ T, a ≤ τ → ‖g τ‖ ≤ h τ) :
    IntegrableOn g (Ici a) T.deltaMeasure := by
  refine Integrable.mono' hh (hg.aestronglyMeasurable_restrict _) ?_
  filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure,
    ae_restrict_mem measurableSet_Ici] with τ hτ hτa
  exact hle τ hτ hτa

omit [NormedSpace ℝ E] in
/-- Integrability on `[a, ∞)` transfers to `[b, ∞)` for any `b ∈ T`. -/
theorem integrableOn_Ici_of_mem {g : ℝ → E} (hg : T.IsRdContinuous g) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hi : IntegrableOn g (Ici a) T.deltaMeasure) :
    IntegrableOn g (Ici b) T.deltaMeasure := by
  rcases le_total a b with hab | hba
  · exact hi.mono_set (Ici_subset_Ici.mpr hab)
  · rw [← Ico_union_Ici_eq_Ici hba]
    exact (hg.integrableOn_Ico hb ha).union hi

end Measurable

theorem norm_deltaIntegralIci_le {g : ℝ → E} {h : ℝ → ℝ} {t : ℝ}
    (hh : IntegrableOn h (Ici t) T.deltaMeasure) (hle : ∀ τ ∈ T, t ≤ τ → ‖g τ‖ ≤ h τ) :
    ‖T.deltaIntegralIci g t‖ ≤ T.deltaIntegralIci h t := by
  refine norm_integral_le_of_norm_le hh ?_
  filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure,
    ae_restrict_mem measurableSet_Ici] with τ hτ hτt
  exact hle τ hτ hτt

theorem norm_deltaIntegral_le {g : ℝ → E} {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hh : IntegrableOn h (Ico a b) T.deltaMeasure) (hle : ∀ τ ∈ T, a ≤ τ → τ < b → ‖g τ‖ ≤ h τ) :
    ‖T.deltaIntegral g a b‖ ≤ T.deltaIntegral h a b := by
  rw [T.deltaIntegral_of_le _ hab, T.deltaIntegral_of_le _ hab]
  refine norm_integral_le_of_norm_le hh ?_
  filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure,
    ae_restrict_mem measurableSet_Ico] with τ hτ hτt
  exact hle τ hτ hτt.1 hτt.2

theorem deltaIntegralIci_nonneg {h : ℝ → ℝ} {t : ℝ} (hle : ∀ τ ∈ T, t ≤ τ → 0 ≤ h τ) :
    0 ≤ T.deltaIntegralIci h t := by
  refine setIntegral_nonneg_ae measurableSet_Ici ?_
  filter_upwards [T.ae_mem_deltaMeasure] with τ hτ hτt
  exact hle τ hτ hτt

theorem deltaIntegralIci_mono_left {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hh : IntegrableOn h (Ici a) T.deltaMeasure) (hle : ∀ τ ∈ T, a ≤ τ → 0 ≤ h τ) :
    T.deltaIntegralIci h b ≤ T.deltaIntegralIci h a := by
  refine setIntegral_mono_set hh ?_ (Eventually.of_forall (Ici_subset_Ici.mpr hab))
  filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure,
    ae_restrict_mem measurableSet_Ici] with τ hτ hτa
  exact hle τ hτ hτa

/-- `∫_a^b g Δτ + ∫_b^∞ g Δτ = ∫_a^∞ g Δτ`. -/
theorem deltaIntegral_add_deltaIntegralIci {g : ℝ → E} {a b : ℝ}
    (hg : IntegrableOn g (Ici a) T.deltaMeasure) (hab : a ≤ b) :
    T.deltaIntegral g a b + T.deltaIntegralIci g b = T.deltaIntegralIci g a := by
  rw [T.deltaIntegral_of_le _ hab, TimeScale.deltaIntegralIci, TimeScale.deltaIntegralIci,
    ← setIntegral_union (disjoint_left.mpr fun x (hx : x ∈ Ico a b) (hx' : x ∈ Ici b) ↦
        (not_le.mpr hx.2) hx') measurableSet_Ici (hg.mono_set Ico_subset_Ici_self)
      (hg.mono_set (Ici_subset_Ici.mpr hab)), Ico_union_Ici_eq_Ici hab]

/-- `∫_t^∞ g Δτ → 0` as `t → ∞`. -/
theorem tendsto_deltaIntegralIci {g : ℝ → E} {a : ℝ}
    (hg : IntegrableOn g (Ici a) T.deltaMeasure) :
    Tendsto (T.deltaIntegralIci g) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (μ := T.deltaMeasure) (f := g) (s := Ici)
    (fun _ ↦ measurableSet_Ici) (fun _ _ h ↦ Ici_subset_Ici.mpr h) ⟨a, hg⟩
  have he : (⋂ t : ℝ, Ici t) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact ⟨x + 1, by linarith⟩
  rwa [he, Measure.restrict_empty, integral_zero_measure] at h

/-- Changing `g` off `T` does not change `∫_t^∞ g Δτ`. -/
theorem deltaIntegralIci_congr {g₁ g₂ : ℝ → E} (h : ∀ τ ∈ T, g₁ τ = g₂ τ) (t : ℝ) :
    T.deltaIntegralIci g₁ t = T.deltaIntegralIci g₂ t := by
  refine setIntegral_congr_ae measurableSet_Ici ?_
  filter_upwards [T.ae_mem_deltaMeasure] with τ hτ _
  exact h τ hτ

/-- A continuous linear map commutes with `∫_t^∞ · Δτ`. -/
theorem deltaIntegralIci_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F) {g : ℝ → E} {t : ℝ}
    (hg : IntegrableOn g (Ici t) T.deltaMeasure) :
    T.deltaIntegralIci (fun τ ↦ L (g τ)) t = L (T.deltaIntegralIci g t) :=
  L.integral_comp_comm hg

theorem deltaIntegralIci_sub {g₁ g₂ : ℝ → E} {t : ℝ} (h₁ : IntegrableOn g₁ (Ici t) T.deltaMeasure)
    (h₂ : IntegrableOn g₂ (Ici t) T.deltaMeasure) :
    T.deltaIntegralIci (fun τ ↦ g₁ τ - g₂ τ) t =
      T.deltaIntegralIci g₁ t - T.deltaIntegralIci g₂ t :=
  integral_sub h₁ h₂

theorem deltaIntegralIci_const_mul {h : ℝ → ℝ} (c : ℝ) (t : ℝ) :
    T.deltaIntegralIci (fun τ ↦ c * h τ) t = c * T.deltaIntegralIci h t :=
  integral_const_mul c _

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- `∫_s^∞ g = ∫_a^∞ g - ∫_a^s g` for every `s ∈ T`. -/
theorem deltaIntegralIci_eq_sub {g : ℝ → E} (hg : T.IsRdContinuous g) {a s : ℝ} (ha : a ∈ T)
    (hs : s ∈ T) (hi : IntegrableOn g (Ici a) T.deltaMeasure) :
    T.deltaIntegralIci g s = T.deltaIntegralIci g a - T.deltaIntegral g a s := by
  rcases le_total a s with has | hsa
  · rw [← deltaIntegral_add_deltaIntegralIci hi has]
    abel
  · have hi' : IntegrableOn g (Ici s) T.deltaMeasure := by
      rw [← Ico_union_Ici_eq_Ici hsa]
      exact (hg.integrableOn_Ico hs ha).union hi
    rw [← deltaIntegral_add_deltaIntegralIci hi' hsa, T.deltaIntegral_symm g s a]
    abel

/-- `(∫_t^∞ g Δτ)^Δ = -g(t)` for rd-continuous `g` integrable on `[a, ∞)`. -/
theorem hasDeltaDerivAt_deltaIntegralIci {g : ℝ → E} (hg : T.IsRdContinuous g) {a t : ℝ}
    (ha : a ∈ T) (ht : t ∈ T) (hi : IntegrableOn g (Ici a) T.deltaMeasure) :
    T.HasDeltaDerivAt (T.deltaIntegralIci g) (-g t) t := by
  have h := (T.hasDeltaDerivAt_const (T.deltaIntegralIci g a) t).sub
    (T.hasDeltaDerivAt_deltaIntegral hg ha ht)
  rw [zero_sub] at h
  exact h.congr ht fun s hs ↦ (deltaIntegralIci_eq_sub hg ha hs hi).symm

theorem continuousOn_deltaIntegralIci {g : ℝ → E} (hg : T.IsRdContinuous g) {a : ℝ}
    (ha : a ∈ T) (hi : IntegrableOn g (Ici a) T.deltaMeasure) :
    ContinuousOn (T.deltaIntegralIci g) (T : Set ℝ) :=
  T.continuousOn_of_hasDeltaDerivAt fun _ ht ↦
    hasDeltaDerivAt_deltaIntegralIci hg ha (T.kappa_subset ht) hi

end TimeScale.Systems
