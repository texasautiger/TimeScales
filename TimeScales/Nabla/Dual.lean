/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Basic

/-!
# The dual time scale and the backward graininess (Anderson–Bullock–Erbe–Peterson–Tran, §1)

This file sets up the *nabla* side of time scale calculus, following
Anderson, Bullock, Erbe, Peterson and Tran, *Nabla dynamic equations on time scales*
(Chapter 3 of *Advances in Dynamic Equations on Time Scales*, Bohner & Peterson eds., 2003).

The nabla calculus on `T` is the mirror image of the delta calculus on the *dual* time scale
`T* = -T = {-t : t ∈ T}`. Throughout the `TimeScale.Nabla` development we use this duality to
reuse the existing delta results of the library rather than duplicating them.

## Main definitions

* `TimeScale.dual`: the reflected time scale `-T`.
* `TimeScale.ν`: the backward graininess `ν(t) = t - ρ(t)`.
* `TimeScale.kappaNabla`: the set `T_κ`, obtained from `T` by removing a right-scattered
  minimum (the nabla analogue of `T^κ`).

## Main results

* `TimeScale.sigma_dual`, `TimeScale.rho_dual`, `TimeScale.mu_dual`: the jump operators and the
  graininess of `-T` in terms of those of `T`.
* `TimeScale.isRightDense_dual_iff`, `TimeScale.isLeftDense_dual_iff`, ...: point
  classification is exchanged left ↔ right under duality.
* `TimeScale.neg_mem_kappa_dual_iff`: `-t ∈ (-T)^κ ↔ t ∈ T_κ`.
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace TimeScale

/-- The *dual* time scale `T* = -T = {-t : t ∈ T}`. -/
def dual (T : TimeScale) : TimeScale :=
  ⟨Neg.neg ⁻¹' (T : Set ℝ), T.isClosed.preimage continuous_neg,
    let ⟨t, ht⟩ := T.nonempty; ⟨-t, by simpa using ht⟩⟩

section Dual

variable (T : TimeScale) {t u : ℝ}

@[simp]
theorem mem_dual : u ∈ T.dual ↔ -u ∈ T :=
  Iff.rfl

theorem coe_dual : (T.dual : Set ℝ) = Neg.neg ⁻¹' (T : Set ℝ) :=
  rfl

@[simp]
theorem dual_dual : T.dual.dual = T := by
  ext t
  simp

private theorem set_gt_dual (u : ℝ) :
    {s : ℝ | s ∈ T.dual ∧ u < s} = -{s : ℝ | s ∈ T ∧ s < -u} := by
  ext s
  simp only [mem_dual, Set.mem_ofPred_eq, Set.mem_neg]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

private theorem set_lt_dual (u : ℝ) :
    {s : ℝ | s ∈ T.dual ∧ s < u} = -{s : ℝ | s ∈ T ∧ -u < s} := by
  ext s
  simp only [mem_dual, Set.mem_ofPred_eq, Set.mem_neg]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

private theorem exists_gt_dual_iff (u : ℝ) :
    (∃ s ∈ T.dual, u < s) ↔ ∃ s ∈ T, s < -u := by
  constructor
  · rintro ⟨s, hs, hus⟩; exact ⟨-s, hs, by linarith⟩
  · rintro ⟨s, hs, hsu⟩; exact ⟨-s, by simpa using hs, by linarith⟩

private theorem exists_lt_dual_iff (u : ℝ) :
    (∃ s ∈ T.dual, s < u) ↔ ∃ s ∈ T, -u < s := by
  constructor
  · rintro ⟨s, hs, hsu⟩; exact ⟨-s, hs, by linarith⟩
  · rintro ⟨s, hs, hus⟩; exact ⟨-s, by simpa using hs, by linarith⟩

/-- The forward jump of `-T` is the reflected backward jump of `T`. -/
theorem sigma_dual (u : ℝ) : T.dual.σ u = -T.ρ (-u) := by
  by_cases h : ∃ s ∈ T, s < -u
  · rw [T.dual.sigma_eq_sInf ((T.exists_gt_dual_iff u).mpr h), T.rho_eq_sSup h,
      set_gt_dual, Real.sInf_neg]
  · rw [T.dual.sigma_eq_self_of_not_exists (fun h' ↦ h ((T.exists_gt_dual_iff u).mp h')),
      T.rho_eq_self_of_not_exists h, neg_neg]

/-- The backward jump of `-T` is the reflected forward jump of `T`. -/
theorem rho_dual (u : ℝ) : T.dual.ρ u = -T.σ (-u) := by
  have := T.dual.sigma_dual (-u)
  rw [dual_dual, neg_neg] at this
  rw [this, neg_neg]

theorem sigma_neg_dual (t : ℝ) : T.dual.σ (-t) = -T.ρ t := by
  rw [sigma_dual, neg_neg]

theorem rho_neg_dual (t : ℝ) : T.dual.ρ (-t) = -T.σ t := by
  rw [rho_dual, neg_neg]

/-! ### The backward graininess -/

/-- The backward graininess function `ν(t) = t - ρ(t)`. -/
noncomputable def ν (T : TimeScale) (t : ℝ) : ℝ :=
  t - T.ρ t

theorem nu_nonneg (t : ℝ) : 0 ≤ T.ν t :=
  sub_nonneg.mpr (T.rho_le t)

theorem rho_add_nu (t : ℝ) : T.ρ t + T.ν t = t := by
  unfold ν; ring

theorem rho_eq_sub_nu (t : ℝ) : T.ρ t = t - T.ν t := by
  unfold ν; ring

theorem nu_eq_zero_iff (t : ℝ) : T.ν t = 0 ↔ T.ρ t = t := by
  unfold ν; constructor <;> intro h <;> linarith

theorem nu_pos_iff (t : ℝ) : 0 < T.ν t ↔ T.ρ t < t := by
  unfold ν; constructor <;> intro h <;> linarith

/-- The graininess of `-T` is the reflected backward graininess of `T`. -/
theorem mu_dual (u : ℝ) : T.dual.μ u = T.ν (-u) := by
  unfold μ ν
  rw [sigma_dual]
  ring

theorem mu_neg_dual (t : ℝ) : T.dual.μ (-t) = T.ν t := by
  rw [mu_dual, neg_neg]

theorem nu_dual (u : ℝ) : T.dual.ν u = T.μ (-u) := by
  unfold μ ν
  rw [rho_dual]
  ring

/-! ### Classification of points under duality -/

theorem isRightDense_dual_iff : T.dual.IsRightDense (-t) ↔ T.IsLeftDense t := by
  unfold IsRightDense IsLeftDense
  rw [sigma_neg_dual, mem_dual, neg_neg, exists_gt_dual_iff, neg_neg, neg_inj]

theorem isLeftDense_dual_iff : T.dual.IsLeftDense (-t) ↔ T.IsRightDense t := by
  unfold IsRightDense IsLeftDense
  rw [rho_neg_dual, mem_dual, neg_neg, exists_lt_dual_iff, neg_neg, neg_inj]

theorem isRightScattered_dual_iff : T.dual.IsRightScattered (-t) ↔ T.IsLeftScattered t := by
  unfold IsRightScattered IsLeftScattered
  rw [sigma_neg_dual, mem_dual, neg_neg, neg_lt_neg_iff]

theorem isLeftScattered_dual_iff : T.dual.IsLeftScattered (-t) ↔ T.IsRightScattered t := by
  unfold IsRightScattered IsLeftScattered
  rw [rho_neg_dual, mem_dual, neg_neg, neg_lt_neg_iff]

theorem isGreatest_dual_iff : IsGreatest (T.dual : Set ℝ) (-t) ↔ IsLeast (T : Set ℝ) t := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun s hs ↦ ?_⟩
    have := h2 (show -s ∈ T.dual by simpa using hs)
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun s hs ↦ ?_⟩
    have := h2 (show -s ∈ T by simpa using hs)
    linarith

theorem isLeast_dual_iff : IsLeast (T.dual : Set ℝ) (-t) ↔ IsGreatest (T : Set ℝ) t := by
  have := T.dual.isGreatest_dual_iff (t := -t)
  rw [dual_dual, neg_neg] at this
  exact this.symm

/-- Left-scattered points of `T` are classified in the usual trichotomy. -/
theorem isLeftScattered_or_rho_eq (ht : t ∈ T) : T.IsLeftScattered t ∨ T.ρ t = t := by
  rcases lt_or_eq_of_le (T.rho_le t) with h | h
  · exact Or.inl ⟨ht, h⟩
  · exact Or.inr h

/-! ### The set `T_κ` -/

/-- The set `T_κ` (Anderson et al., §1): `T` with a right-scattered minimum removed.
As for `TimeScale.kappa`, a minimum that is not right-dense is removed, which for a singleton
time scale yields `∅` and guarantees uniqueness of nabla derivatives on `T_κ`. -/
def kappaNabla (T : TimeScale) : Set ℝ :=
  {t ∈ T | ¬(IsLeast (T : Set ℝ) t ∧ ¬T.IsRightDense t)}

theorem kappaNabla_subset : T.kappaNabla ⊆ (T : Set ℝ) :=
  fun _ ht ↦ ht.1

theorem neg_mem_kappa_dual_iff : -t ∈ T.dual.kappa ↔ t ∈ T.kappaNabla := by
  change (-t ∈ T.dual ∧ ¬(IsGreatest (T.dual : Set ℝ) (-t) ∧ ¬T.dual.IsLeftDense (-t))) ↔
    (t ∈ T ∧ ¬(IsLeast (T : Set ℝ) t ∧ ¬T.IsRightDense t))
  rw [mem_dual, neg_neg, isGreatest_dual_iff, isLeftDense_dual_iff]

theorem mem_kappa_dual_iff : u ∈ T.dual.kappa ↔ -u ∈ T.kappaNabla := by
  rw [← neg_mem_kappa_dual_iff, neg_neg]

theorem mem_kappaNabla_of_lt {s : ℝ} (ht : t ∈ T) (hs : s ∈ T) (hst : s < t) :
    t ∈ T.kappaNabla := by
  rw [← neg_mem_kappa_dual_iff]
  exact T.dual.mem_kappa_of_lt (s := -s) (by simpa using ht) (by simpa using hs) (by linarith)

theorem mem_kappaNabla_of_isLeftScattered (h : T.IsLeftScattered t) : t ∈ T.kappaNabla := by
  rw [← neg_mem_kappa_dual_iff]
  exact T.dual.mem_kappa_of_isRightScattered ((T.isRightScattered_dual_iff).mpr h)

theorem mem_kappaNabla_of_isLeftDense (h : T.IsLeftDense t) : t ∈ T.kappaNabla := by
  rw [← neg_mem_kappa_dual_iff]
  exact T.dual.mem_kappa_of_isRightDense ((T.isRightDense_dual_iff).mpr h)

/-! ### Neighborhoods under reflection -/

theorem map_neg_nhdsWithin_dual (t : ℝ) :
    Filter.map Neg.neg (𝓝[(T : Set ℝ)] t) = 𝓝[(T.dual : Set ℝ)] (-t) := by
  have := (Homeomorph.neg ℝ).isEmbedding.map_nhdsWithin_eq (T : Set ℝ) t
  simp only [Homeomorph.coe_neg] at this
  rw [this, Set.image_neg_eq_neg]
  rfl

theorem map_neg_nhdsWithin_dual' (u : ℝ) :
    Filter.map Neg.neg (𝓝[(T.dual : Set ℝ)] u) = 𝓝[(T : Set ℝ)] (-u) := by
  have := T.dual.map_neg_nhdsWithin_dual u
  rwa [dual_dual] at this

end Dual

end TimeScale
