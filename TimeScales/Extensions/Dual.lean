/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.RdContinuous

/-!
# The dual (reflected) time scale `-T`

Reflecting a time scale `T` through the origin interchanges the forward and backward jump
operators: `σ_{-T}(-t) = -ρ_T(t)` and `ρ_{-T}(-t) = -σ_T(t)`. This is how the nabla calculus of
Bohner & Peterson §8.4 is obtained from the delta calculus of Chapter 1 in
`TimeScales.Extensions.Nabla`.

## Main definitions

* `TimeScale.dual T`: the time scale `-T = {-t : t ∈ T}`.
* `TimeScale.ν T`: the backward graininess `ν(t) = t - ρ(t)` (§8.4).
* `TimeScale.kappaSub T`: the set `T_κ`, which is `T` with a right-scattered minimum removed
  (§8.4).

## Main results

* `TimeScale.sigma_dual`, `TimeScale.rho_dual`, `TimeScale.mu_dual`: the jump operators of `-T`.
* `TimeScale.isRightDense_dual` and friends: the classification of points is mirrored.
* `TimeScale.mem_kappa_dual`: `(-T)^κ = -(T_κ)`.
* `TimeScale.map_neg_nhdsWithin_dual`: neighborhoods within `-T` are the reflected neighborhoods
  within `T`.
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace TimeScale

variable (T : TimeScale) {t x : ℝ}

/-- The dual time scale `-T = {-t : t ∈ T}`. -/
def dual : TimeScale where
  carrier := -(T : Set ℝ)
  isClosed' := T.isClosed.neg
  nonempty' := T.nonempty.neg

@[simp]
theorem coe_dual : (T.dual : Set ℝ) = -(T : Set ℝ) := rfl

@[simp]
theorem mem_dual : x ∈ T.dual ↔ -x ∈ T := Iff.rfl

@[simp]
theorem dual_dual : T.dual.dual = T := TimeScale.ext fun x ↦ by simp

/-- The backward graininess `ν(t) = t - ρ(t)` (Bohner & Peterson, §8.4). -/
noncomputable def ν (t : ℝ) : ℝ := t - T.ρ t

theorem nu_nonneg (t : ℝ) : 0 ≤ T.ν t := sub_nonneg.mpr (T.rho_le t)

private theorem neg_setOf_lt (y : ℝ) :
    {s : ℝ | s ∈ T.dual ∧ y < s} = -{u : ℝ | u ∈ T ∧ u < -y} := by
  ext s; simp

private theorem neg_setOf_gt (y : ℝ) :
    {s : ℝ | s ∈ T.dual ∧ s < y} = -{u : ℝ | u ∈ T ∧ -y < u} := by
  ext s; simp

/-- `σ_{-T}(x) = -ρ_T(-x)`. -/
theorem sigma_dual (x : ℝ) : T.dual.σ x = -T.ρ (-x) := by
  unfold σ ρ
  have hex : (∃ s ∈ T.dual, x < s) ↔ ∃ u ∈ T, u < -x :=
    ⟨fun ⟨s, hs, h⟩ ↦ ⟨-s, hs, neg_lt_neg h⟩, fun ⟨u, hu, h⟩ ↦ ⟨-u, by simpa using hu,
      lt_neg_of_lt_neg h⟩⟩
  by_cases h : ∃ u ∈ T, u < -x
  · rw [ite_eq_left (hex.mpr h), ite_eq_left h, neg_setOf_lt, Real.sInf_neg]
  · rw [ite_eq_right (mt hex.mp h), ite_eq_right h, neg_neg]

/-- `ρ_{-T}(x) = -σ_T(-x)`. -/
theorem rho_dual (x : ℝ) : T.dual.ρ x = -T.σ (-x) := by
  have := T.dual.sigma_dual (-x)
  rw [dual_dual, neg_neg] at this
  rw [this, neg_neg]

/-- `μ_{-T}(x) = ν_T(-x)`. -/
theorem mu_dual (x : ℝ) : T.dual.μ x = T.ν (-x) := by
  simp only [μ, ν, sigma_dual]; ring

/-- `ν_{-T}(x) = μ_T(-x)`. -/
theorem nu_dual (x : ℝ) : T.dual.ν x = T.μ (-x) := by
  simp only [μ, ν, rho_dual]; ring

theorem isRightScattered_dual : T.dual.IsRightScattered x ↔ T.IsLeftScattered (-x) := by
  simp only [IsRightScattered, IsLeftScattered, mem_dual, sigma_dual]
  exact and_congr_right fun _ ↦ lt_neg

theorem isLeftScattered_dual : T.dual.IsLeftScattered x ↔ T.IsRightScattered (-x) := by
  simp only [IsRightScattered, IsLeftScattered, mem_dual, rho_dual]
  exact and_congr_right fun _ ↦ neg_lt

theorem isRightDense_dual : T.dual.IsRightDense x ↔ T.IsLeftDense (-x) := by
  simp only [IsRightDense, IsLeftDense, mem_dual, sigma_dual, neg_eq_iff_eq_neg]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨s, hs, h⟩ ↦ ⟨-s, hs, neg_lt_neg h⟩, fun ⟨u, hu, h⟩ ↦ ⟨-u, by simpa using hu,
      lt_neg_of_lt_neg h⟩⟩

theorem isLeftDense_dual : T.dual.IsLeftDense x ↔ T.IsRightDense (-x) := by
  have := T.dual.isRightDense_dual (x := -x)
  rw [dual_dual, neg_neg] at this
  exact this.symm

theorem isGreatest_dual : IsGreatest (T.dual : Set ℝ) x ↔ IsLeast (T : Set ℝ) (-x) := by
  refine and_congr Iff.rfl ⟨fun h u hu ↦ ?_, fun h a ha ↦ ?_⟩
  · exact neg_le.mp (h (show -u ∈ T.dual by simpa using hu))
  · exact neg_le_neg_iff.mp (h ha)

/-- The set `T_κ` (Bohner & Peterson, §8.4): `T` with a right-scattered minimum removed.
As for `T^κ` (`TimeScale.kappa`), we remove a minimum that is not right-dense, so that a
singleton gives `∅`. -/
def kappaSub (T : TimeScale) : Set ℝ :=
  {t ∈ T | ¬(IsLeast (T : Set ℝ) t ∧ ¬T.IsRightDense t)}

theorem kappaSub_subset : T.kappaSub ⊆ (T : Set ℝ) := fun _ h ↦ h.1

/-- `(-T)^κ = -(T_κ)`. -/
theorem mem_kappa_dual : x ∈ T.dual.kappa ↔ -x ∈ T.kappaSub := by
  simp only [kappa, kappaSub, mem_ofPred_eq, mem_dual, isGreatest_dual, isLeftDense_dual]

/-- `(-T)_κ = -(T^κ)`. -/
theorem mem_kappaSub_dual : x ∈ T.dual.kappaSub ↔ -x ∈ T.kappa := by
  have := T.dual.mem_kappa_dual (x := -x)
  rw [dual_dual, neg_neg] at this
  exact this.symm

theorem mem_kappaSub_of_lt {s : ℝ} (ht : t ∈ T) (hs : s ∈ T) (hst : s < t) : t ∈ T.kappaSub :=
  ⟨ht, fun h ↦ absurd (h.1.2 hs) (not_le.mpr hst)⟩

theorem mem_kappaSub_of_isLeftScattered (h : T.IsLeftScattered t) : t ∈ T.kappaSub := by
  obtain ⟨s, hs, hst⟩ := h.exists_lt
  exact T.mem_kappaSub_of_lt h.mem hs hst

theorem mem_kappaSub_of_isLeftDense (h : T.IsLeftDense t) : t ∈ T.kappaSub := by
  obtain ⟨s, hs, hst⟩ := h.exists_lt
  exact T.mem_kappaSub_of_lt h.mem hs hst

theorem mem_kappaSub_of_isRightDense (h : T.IsRightDense t) : t ∈ T.kappaSub :=
  ⟨h.mem, fun h' ↦ h'.2 h⟩

/-- At a point of `T_κ` with `ρ(t) = t`, `t` is an accumulation point of `T`. -/
theorem accPt_of_mem_kappaSub_of_rho_eq (ht : t ∈ T.kappaSub) (hρ : T.ρ t = t) :
    AccPt t (𝓟 (T : Set ℝ)) := by
  have h1 : -t ∈ T.dual.kappa := by simpa [mem_kappa_dual] using ht
  have h2 : T.dual.σ (-t) = -t := by rw [sigma_dual, neg_neg, hρ]
  have hacc := T.dual.accPt_of_mem_kappa_of_sigma_eq h1 h2
  rw [accPt_iff_frequently] at hacc ⊢
  have e : 𝓝 (-t) = Filter.map (fun s : ℝ ↦ -s) (𝓝 t) := by
    simpa using ((Homeomorph.neg ℝ).map_nhds_eq t).symm
  rw [e, frequently_map] at hacc
  exact hacc.mono fun s ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (by rw [h]), by simpa using h2⟩

/-! ### Neighborhoods -/

/-- Neighborhoods within `-T` of `-t` are the images under negation of the neighborhoods
within `T` of `t`. -/
theorem map_neg_nhdsWithin_dual (t : ℝ) :
    Filter.map (fun s : ℝ ↦ -s) (𝓝[(T : Set ℝ)] t) = 𝓝[(T.dual : Set ℝ)] (-t) := by
  have := (Homeomorph.neg ℝ).isEmbedding.map_nhdsWithin_eq (T : Set ℝ) t
  simpa [Set.image_neg_eq_neg] using this

theorem eventually_nhdsWithin_dual {p : ℝ → Prop} :
    (∀ᶠ y in 𝓝[(T.dual : Set ℝ)] (-t), p y) ↔ ∀ᶠ s in 𝓝[(T : Set ℝ)] t, p (-s) := by
  rw [← map_neg_nhdsWithin_dual]; rfl

theorem continuousWithinAt_dual_iff {α : Type*} [TopologicalSpace α] {f : ℝ → α} :
    ContinuousWithinAt (fun x ↦ f (-x)) (T.dual : Set ℝ) (-t) ↔
      ContinuousWithinAt f (T : Set ℝ) t := by
  simp only [ContinuousWithinAt, neg_neg, ← map_neg_nhdsWithin_dual, tendsto_map'_iff,
    Function.comp_def]

end TimeScale
