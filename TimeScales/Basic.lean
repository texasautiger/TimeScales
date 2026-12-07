/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Time Scales: Basic Definitions and Structure

This file formalizes Section 1.1 of Bohner and Peterson's
*Dynamic Equations on Time Scales: An Introduction with Applications* (2001).

## Main definitions

* `TimeScale`: A nonempty closed subset of `ℝ`.
* `TimeScale.σ`: The forward jump operator `σ(t) = inf {s ∈ T | t < s}` (with `σ(max T) = max T`).
* `TimeScale.ρ`: The backward jump operator `ρ(t) = sup {s ∈ T | s < t}` (with `ρ(min T) = min T`).
* `TimeScale.μ`: The graininess function `μ(t) = σ(t) - t`.
* `TimeScale.IsRightScattered`, `TimeScale.IsRightDense`, `TimeScale.IsLeftScattered`,
  `TimeScale.IsLeftDense`, `TimeScale.IsIsolated`, `TimeScale.IsDense`:
  Classification of points in a time scale (Definition 1.1).
* `TimeScale.kappa`: The truncated time scale `T^κ`, obtained by removing a left-scattered
  maximum if one exists.

## Main results

* `TimeScale.sigma_mem`, `TimeScale.rho_mem`: Closure of `T` under `σ` and `ρ`.
* `TimeScale.sigma_mono`, `TimeScale.rho_mono`: Monotonicity of `σ` and `ρ` on `T`.
* `TimeScale.sigma_rho_of_isLeftScattered`, `TimeScale.rho_sigma_of_isRightScattered`:
  Inverse relationships at scattered points.
* `TimeScale.countable_rightScatteredSet`, `TimeScale.countable_leftScatteredSet`:
  A time scale has at most countably many right-scattered and left-scattered points.
-/

@[expose] public section

open Set Filter Topology

/-- A *time scale* `T` is a nonempty closed subset of `ℝ` (Bohner & Peterson, Definition 1.1). -/
structure TimeScale where
  /-- The underlying subset of `ℝ`. -/
  carrier : Set ℝ
  /-- A time scale is closed in `ℝ`. -/
  isClosed' : IsClosed carrier
  /-- A time scale is nonempty. -/
  nonempty' : carrier.Nonempty

namespace TimeScale

instance : SetLike TimeScale ℝ where
  coe T := T.carrier
  coe_injective T₁ T₂ h := by
    cases T₁
    cases T₂
    congr

@[simp]
theorem mem_carrier {T : TimeScale} {t : ℝ} : t ∈ T.carrier ↔ t ∈ T :=
  Iff.rfl

@[simp]
theorem coe_mk (s : Set ℝ) (hc : IsClosed s) (hne : s.Nonempty) :
    ((⟨s, hc, hne⟩ : TimeScale) : Set ℝ) = s :=
  rfl

@[ext]
theorem ext {T₁ T₂ : TimeScale} (h : ∀ t, t ∈ T₁ ↔ t ∈ T₂) : T₁ = T₂ :=
  SetLike.ext h

/-- The underlying set of a time scale is closed in `ℝ`. -/
theorem isClosed (T : TimeScale) : IsClosed (T : Set ℝ) :=
  T.isClosed'

/-- The underlying set of a time scale is nonempty. -/
theorem nonempty (T : TimeScale) : (T : Set ℝ).Nonempty :=
  T.nonempty'

/-! ### Forward and backward jump operators and graininess -/

/-- The forward jump operator `σ : ℝ → ℝ` on a time scale `T`:
`σ(t) = inf {s ∈ T | t < s}` if `T` contains points strictly greater than `t`,
and `σ(t) = t` otherwise (Bohner & Peterson, Definition 1.1). -/
noncomputable def σ (T : TimeScale) (t : ℝ) : ℝ :=
  open scoped Classical in
  if ∃ s ∈ T, t < s then sInf {s : ℝ | s ∈ T ∧ t < s} else t

/-- The backward jump operator `ρ : ℝ → ℝ` on a time scale `T`:
`ρ(t) = sup {s ∈ T | s < t}` if `T` contains points strictly less than `t`,
and `ρ(t) = t` otherwise (Bohner & Peterson, Definition 1.1). -/
noncomputable def ρ (T : TimeScale) (t : ℝ) : ℝ :=
  open scoped Classical in
  if ∃ s ∈ T, s < t then sSup {s : ℝ | s ∈ T ∧ s < t} else t

/-- The graininess function `μ(t) = σ(t) - t` (Bohner & Peterson, Definition 1.1). -/
noncomputable def μ (T : TimeScale) (t : ℝ) : ℝ :=
  T.σ t - t

/-- Convenience composition `f^σ(t) = f(σ(t))` (Bohner & Peterson, Definition 1.15). -/
noncomputable def sigmaComp (T : TimeScale) {α : Type*} (f : ℝ → α) : ℝ → α :=
  fun t ↦ f (T.σ t)

section JumpOperators

variable (T : TimeScale) {t s x : ℝ}

theorem sigma_eq_sInf (h : ∃ s ∈ T, t < s) :
    T.σ t = sInf {s : ℝ | s ∈ T ∧ t < s} := by
  unfold σ
  simp [h]

theorem sigma_eq_self_of_not_exists (h : ¬∃ s ∈ T, t < s) :
    T.σ t = t := by
  unfold σ
  simp [h]

theorem sigma_eq_self_of_isGreatest (h : IsGreatest (T : Set ℝ) t) :
    T.σ t = t := by
  apply T.sigma_eq_self_of_not_exists
  rintro ⟨s, hs, hts⟩
  exact not_lt.mpr (h.2 hs) hts

theorem rho_eq_sSup (h : ∃ s ∈ T, s < t) :
    T.ρ t = sSup {s : ℝ | s ∈ T ∧ s < t} := by
  unfold ρ
  simp [h]

theorem rho_eq_self_of_not_exists (h : ¬∃ s ∈ T, s < t) :
    T.ρ t = t := by
  unfold ρ
  simp [h]

theorem rho_eq_self_of_isLeast (h : IsLeast (T : Set ℝ) t) :
    T.ρ t = t := by
  apply T.rho_eq_self_of_not_exists
  rintro ⟨s, hs, hst⟩
  exact not_lt.mpr (h.2 hs) hst

private theorem bddBelow_gt (t : ℝ) : BddBelow {s : ℝ | s ∈ T ∧ t < s} :=
  ⟨t, fun _ hs ↦ le_of_lt hs.2⟩

private theorem bddAbove_lt (t : ℝ) : BddAbove {s : ℝ | s ∈ T ∧ s < t} :=
  ⟨t, fun _ hs ↦ le_of_lt hs.2⟩

/-- For every `t ∈ T`, `t ≤ σ(t)`. -/
theorem le_sigma (t : ℝ) : t ≤ T.σ t := by
  by_cases h : ∃ s ∈ T, t < s
  · rw [T.sigma_eq_sInf h]
    exact le_csInf h (fun _ hs ↦ le_of_lt hs.2)
  · rw [T.sigma_eq_self_of_not_exists h]

/-- For every `t`, `ρ(t) ≤ t`. -/
theorem rho_le (t : ℝ) : T.ρ t ≤ t := by
  by_cases h : ∃ s ∈ T, s < t
  · rw [T.rho_eq_sSup h]
    exact csSup_le h (fun _ hs ↦ le_of_lt hs.2)
  · rw [T.rho_eq_self_of_not_exists h]

/-- Since `T` is closed, `σ(t) ∈ T` for every `t ∈ T`. -/
theorem sigma_mem (ht : t ∈ T) : T.σ t ∈ T := by
  by_cases h : ∃ s ∈ T, t < s
  · rw [T.sigma_eq_sInf h]
    have hmem : sInf {s : ℝ | s ∈ T ∧ t < s} ∈ closure {s : ℝ | s ∈ T ∧ t < s} :=
      csInf_mem_closure h (T.bddBelow_gt t)
    have hsub : closure {s : ℝ | s ∈ T ∧ t < s} ⊆ (T : Set ℝ) :=
      closure_minimal (fun _ hs ↦ hs.1) T.isClosed
    exact hsub hmem
  · rw [T.sigma_eq_self_of_not_exists h]
    exact ht

/-- Since `T` is closed, `ρ(t) ∈ T` for every `t ∈ T`. -/
theorem rho_mem (ht : t ∈ T) : T.ρ t ∈ T := by
  by_cases h : ∃ s ∈ T, s < t
  · rw [T.rho_eq_sSup h]
    have hmem : sSup {s : ℝ | s ∈ T ∧ s < t} ∈ closure {s : ℝ | s ∈ T ∧ s < t} :=
      csSup_mem_closure h (T.bddAbove_lt t)
    have hsub : closure {s : ℝ | s ∈ T ∧ s < t} ⊆ (T : Set ℝ) :=
      closure_minimal (fun _ hs ↦ hs.1) T.isClosed
    exact hsub hmem
  · rw [T.rho_eq_self_of_not_exists h]
    exact ht

/-- If `s ∈ T` and `t < s`, then `σ(t) ≤ s`. -/
theorem sigma_le_of_lt (hs : s ∈ T) (hts : t < s) : T.σ t ≤ s := by
  rw [T.sigma_eq_sInf ⟨s, hs, hts⟩]
  exact csInf_le (T.bddBelow_gt t) ⟨hs, hts⟩

/-- If `s ∈ T` and `s < t`, then `s ≤ ρ(t)`. -/
theorem le_rho_of_lt (hs : s ∈ T) (hst : s < t) : s ≤ T.ρ t := by
  rw [T.rho_eq_sSup ⟨s, hs, hst⟩]
  exact le_csSup (T.bddAbove_lt t) ⟨hs, hst⟩

/-- There are no points of `T` strictly between `t` and `σ(t)`. -/
theorem not_mem_of_lt_of_lt_sigma (h1 : t < x) (h2 : x < T.σ t) : x ∉ T := by
  intro hx
  exact not_le.mpr h2 (T.sigma_le_of_lt hx h1)

/-- The open interval `(t, σ(t))` is disjoint from `T`. -/
theorem Ioo_sigma_disjoint (t : ℝ) : Disjoint (Ioo t (T.σ t)) (T : Set ℝ) :=
  disjoint_left.mpr fun _ hx ↦ T.not_mem_of_lt_of_lt_sigma hx.1 hx.2

/-- There are no points of `T` strictly between `ρ(t)` and `t`. -/
theorem not_mem_of_rho_lt_of_lt (h1 : T.ρ t < x) (h2 : x < t) : x ∉ T := by
  intro hx
  exact not_le.mpr h1 (T.le_rho_of_lt hx h2)

/-- The open interval `(ρ(t), t)` is disjoint from `T`. -/
theorem Ioo_rho_disjoint (t : ℝ) : Disjoint (Ioo (T.ρ t) t) (T : Set ℝ) :=
  disjoint_left.mpr fun _ hx ↦ T.not_mem_of_rho_lt_of_lt hx.1 hx.2

/-- `σ` is monotone on `T`. -/
theorem sigma_mono (hs : s ∈ T) (hts : t ≤ s) : T.σ t ≤ T.σ s := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · exact le_rfl
  · exact (T.sigma_le_of_lt hs hlt).trans (T.le_sigma s)

/-- `ρ` is monotone on `T`. -/
theorem rho_mono (ht : t ∈ T) (hts : t ≤ s) : T.ρ t ≤ T.ρ s := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · exact le_rfl
  · exact (T.rho_le t).trans (T.le_rho_of_lt ht hlt)

/-- Graininess is always nonnegative: `0 ≤ μ(t)`. -/
theorem mu_nonneg (t : ℝ) : 0 ≤ T.μ t :=
  sub_nonneg.mpr (T.le_sigma t)

@[simp]
theorem add_mu (t : ℝ) : t + T.μ t = T.σ t :=
  add_sub_cancel t (T.σ t)

theorem mu_eq_zero_iff (t : ℝ) : T.μ t = 0 ↔ T.σ t = t :=
  sub_eq_zero

theorem mu_pos_iff (t : ℝ) : 0 < T.μ t ↔ t < T.σ t :=
  sub_pos

/-- If `s ∈ T` and `t < s`, then `μ(t) ≤ s - t`. -/
theorem mu_le_sub (hs : s ∈ T) (hts : t < s) : T.μ t ≤ s - t :=
  sub_le_sub_right (T.sigma_le_of_lt hs hts) t

end JumpOperators

/-! ### Classification of points (Definition 1.1) -/

/-- A point `t ∈ T` is *right-scattered* if `t < σ(t)`. -/
def IsRightScattered (T : TimeScale) (t : ℝ) : Prop :=
  t ∈ T ∧ t < T.σ t

/-- A point `t ∈ T` is *right-dense* if `σ(t) = t` and `t < sup T`
(i.e. `T` contains points strictly greater than `t`). -/
def IsRightDense (T : TimeScale) (t : ℝ) : Prop :=
  t ∈ T ∧ T.σ t = t ∧ ∃ s ∈ T, t < s

/-- A point `t ∈ T` is *left-scattered* if `ρ(t) < t`. -/
def IsLeftScattered (T : TimeScale) (t : ℝ) : Prop :=
  t ∈ T ∧ T.ρ t < t

/-- A point `t ∈ T` is *left-dense* if `ρ(t) = t` and `inf T < t`
(i.e. `T` contains points strictly less than `t`). -/
def IsLeftDense (T : TimeScale) (t : ℝ) : Prop :=
  t ∈ T ∧ T.ρ t = t ∧ ∃ s ∈ T, s < t

/-- A point `t ∈ T` is *isolated* if it is both left-scattered and right-scattered. -/
def IsIsolated (T : TimeScale) (t : ℝ) : Prop :=
  T.IsLeftScattered t ∧ T.IsRightScattered t

/-- A point `t ∈ T` is *dense* if it is both left-dense and right-dense. -/
def IsDense (T : TimeScale) (t : ℝ) : Prop :=
  T.IsLeftDense t ∧ T.IsRightDense t

section Classification

variable (T : TimeScale) {t : ℝ}

theorem IsRightScattered.mem (h : T.IsRightScattered t) : t ∈ T := h.1
theorem IsRightScattered.lt_sigma (h : T.IsRightScattered t) : t < T.σ t := h.2
theorem IsRightScattered.mu_pos (h : T.IsRightScattered t) : 0 < T.μ t :=
  (T.mu_pos_iff t).mpr h.2

theorem IsRightScattered.exists_gt (h : T.IsRightScattered t) : ∃ s ∈ T, t < s := by
  by_contra hc
  have := T.sigma_eq_self_of_not_exists hc
  linarith [h.2]

theorem IsRightDense.mem (h : T.IsRightDense t) : t ∈ T := h.1
theorem IsRightDense.sigma_eq (h : T.IsRightDense t) : T.σ t = t := h.2.1
theorem IsRightDense.mu_eq_zero (h : T.IsRightDense t) : T.μ t = 0 :=
  (T.mu_eq_zero_iff t).mpr h.2.1
theorem IsRightDense.exists_gt (h : T.IsRightDense t) : ∃ s ∈ T, t < s := h.2.2

theorem IsLeftScattered.mem (h : T.IsLeftScattered t) : t ∈ T := h.1
theorem IsLeftScattered.rho_lt (h : T.IsLeftScattered t) : T.ρ t < t := h.2

theorem IsLeftScattered.exists_lt (h : T.IsLeftScattered t) : ∃ s ∈ T, s < t := by
  by_contra hc
  have := T.rho_eq_self_of_not_exists hc
  linarith [h.2]

theorem IsLeftDense.mem (h : T.IsLeftDense t) : t ∈ T := h.1
theorem IsLeftDense.rho_eq (h : T.IsLeftDense t) : T.ρ t = t := h.2.1
theorem IsLeftDense.exists_lt (h : T.IsLeftDense t) : ∃ s ∈ T, s < t := h.2.2

theorem isRightScattered_iff_mu_pos (ht : t ∈ T) :
    T.IsRightScattered t ↔ 0 < T.μ t := by
  simp [IsRightScattered, ht, mu_pos_iff]

/-- Every point of `T` either satisfies `σ(t) = t` or is right-scattered. -/
theorem sigma_eq_self_or_isRightScattered (ht : t ∈ T) :
    T.σ t = t ∨ T.IsRightScattered t := by
  rcases eq_or_lt_of_le (T.le_sigma t) with h | h
  · exact Or.inl h.symm
  · exact Or.inr ⟨ht, h⟩

/-- Every point of `T` is right-scattered, right-dense, or the maximum of `T`. -/
theorem isRightScattered_or_isRightDense_or_isGreatest (ht : t ∈ T) :
    T.IsRightScattered t ∨ T.IsRightDense t ∨ IsGreatest (T : Set ℝ) t := by
  by_cases h : ∃ s ∈ T, t < s
  · rcases eq_or_lt_of_le (T.le_sigma t) with heq | hlt
    · exact Or.inr (Or.inl ⟨ht, heq.symm, h⟩)
    · exact Or.inl ⟨ht, hlt⟩
  · right; right
    refine ⟨ht, fun s hs ↦ ?_⟩
    by_contra hlt
    exact h ⟨s, hs, not_le.mp hlt⟩

/-- Every point of `T` is left-scattered, left-dense, or the minimum of `T`. -/
theorem isLeftScattered_or_isLeftDense_or_isLeast (ht : t ∈ T) :
    T.IsLeftScattered t ∨ T.IsLeftDense t ∨ IsLeast (T : Set ℝ) t := by
  by_cases h : ∃ s ∈ T, s < t
  · rcases eq_or_lt_of_le (T.rho_le t) with heq | hlt
    · exact Or.inr (Or.inl ⟨ht, heq, h⟩)
    · exact Or.inl ⟨ht, hlt⟩
  · right; right
    refine ⟨ht, fun s hs ↦ ?_⟩
    by_contra hlt
    exact h ⟨s, hs, not_le.mp hlt⟩

/-- `t ∈ T` is right-dense iff every right-hand neighborhood `(t, t + ε)` meets `T`. -/
theorem isRightDense_iff (ht : t ∈ T) :
    T.IsRightDense t ↔ ∀ ε > 0, ∃ s ∈ T, t < s ∧ s < t + ε := by
  constructor
  · intro h ε hε
    have hlt : sInf {s : ℝ | s ∈ T ∧ t < s} < t + ε := by
      rw [← T.sigma_eq_sInf h.exists_gt, h.sigma_eq]
      linarith
    have hne : {s : ℝ | s ∈ T ∧ t < s}.Nonempty :=
      let ⟨s, hs, hts⟩ := h.exists_gt; ⟨s, hs, hts⟩
    rcases exists_lt_of_csInf_lt hne hlt with ⟨s, ⟨hsT, hts⟩, hsε⟩
    exact ⟨s, hsT, hts, hsε⟩
  · intro h
    obtain ⟨s₀, hs₀T, hts₀, _⟩ := h 1 one_pos
    refine ⟨ht, ?_, ⟨s₀, hs₀T, hts₀⟩⟩
    apply le_antisymm _ (T.le_sigma t)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨s, hsT, hts, hsε⟩ := h ε hε
    exact (T.sigma_le_of_lt hsT hts).trans hsε.le

/-- `t ∈ T` is left-dense iff every left-hand neighborhood `(t - ε, t)` meets `T`. -/
theorem isLeftDense_iff (ht : t ∈ T) :
    T.IsLeftDense t ↔ ∀ ε > 0, ∃ s ∈ T, t - ε < s ∧ s < t := by
  constructor
  · intro h ε hε
    have hlt : t - ε < sSup {s : ℝ | s ∈ T ∧ s < t} := by
      rw [← T.rho_eq_sSup h.exists_lt, h.rho_eq]
      linarith
    have hne : {s : ℝ | s ∈ T ∧ s < t}.Nonempty :=
      let ⟨s, hs, hst⟩ := h.exists_lt; ⟨s, hs, hst⟩
    rcases exists_lt_of_lt_csSup hne hlt with ⟨s, ⟨hsT, hst⟩, hsε⟩
    exact ⟨s, hsT, hsε, hst⟩
  · intro h
    obtain ⟨s₀, hs₀T, _, hs₀t⟩ := h 1 one_pos
    refine ⟨ht, ?_, ⟨s₀, hs₀T, hs₀t⟩⟩
    apply le_antisymm (T.rho_le t)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨s, hsT, hsε, hst⟩ := h ε hε
    have h1 : s ≤ T.ρ t := T.le_rho_of_lt hsT hst
    linarith

/-- `t ∈ T` is right-dense iff `nhdsWithin t (T ∩ Ioi t)` is `NeBot`. -/
theorem isRightDense_iff_nhdsWithin_Ioi_neBot (ht : t ∈ T) :
    T.IsRightDense t ↔ (𝓝[(T : Set ℝ) ∩ Ioi t] t).NeBot := by
  rw [T.isRightDense_iff ht, nhdsWithin_neBot]
  constructor
  · intro h U hU
    rw [Metric.mem_nhds_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU
    obtain ⟨s, hsT, hts, hsε⟩ := h ε hε
    refine ⟨s, hball ?_, hsT, hts⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
    linarith
  · intro h ε hε
    obtain ⟨s, hsball, hsT, hts⟩ := h (Metric.ball_mem_nhds t hε)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hts)] at hsball
    exact ⟨s, hsT, hts, by linarith⟩

/-- `t ∈ T` is left-dense iff `nhdsWithin t (T ∩ Iio t)` is `NeBot`. -/
theorem isLeftDense_iff_nhdsWithin_Iio_neBot (ht : t ∈ T) :
    T.IsLeftDense t ↔ (𝓝[(T : Set ℝ) ∩ Iio t] t).NeBot := by
  rw [T.isLeftDense_iff ht, nhdsWithin_neBot]
  constructor
  · intro h U hU
    rw [Metric.mem_nhds_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU
    obtain ⟨s, hsT, hsε, hst⟩ := h ε hε
    refine ⟨s, hball ?_, hsT, hst⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hst)]
    linarith
  · intro h ε hε
    obtain ⟨s, hsball, hsT, hst⟩ := h (Metric.ball_mem_nhds t hε)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hst)] at hsball
    exact ⟨s, hsT, by linarith, hst⟩

/-- If `t` is left-scattered, then `σ(ρ(t)) = t` and `ρ(t)` is right-scattered. -/
theorem sigma_rho_of_isLeftScattered (h : T.IsLeftScattered t) :
    T.σ (T.ρ t) = t := by
  apply le_antisymm
  · exact T.sigma_le_of_lt h.mem h.rho_lt
  · by_contra hlt
    have hlt' : T.σ (T.ρ t) < t := not_le.mp hlt
    rcases eq_or_lt_of_le (T.le_sigma (T.ρ t)) with heq | hgt
    · have hrd : T.IsRightDense (T.ρ t) := ⟨T.rho_mem h.mem, heq.symm, ⟨t, h.mem, h.rho_lt⟩⟩
      obtain ⟨s, hsT, h1, h2⟩ := (T.isRightDense_iff (T.rho_mem h.mem)).mp hrd
        (t - T.ρ t) (sub_pos.mpr h.rho_lt)
      exact T.not_mem_of_rho_lt_of_lt h1 (by linarith) hsT
    · exact T.not_mem_of_rho_lt_of_lt hgt hlt' (T.sigma_mem (T.rho_mem h.mem))

theorem isRightScattered_rho_of_isLeftScattered (h : T.IsLeftScattered t) :
    T.IsRightScattered (T.ρ t) :=
  ⟨T.rho_mem h.mem, by rw [T.sigma_rho_of_isLeftScattered h]; exact h.rho_lt⟩

/-- If `t` is right-scattered, then `ρ(σ(t)) = t` and `σ(t)` is left-scattered. -/
theorem rho_sigma_of_isRightScattered (h : T.IsRightScattered t) :
    T.ρ (T.σ t) = t := by
  apply le_antisymm
  · by_contra hlt
    have hgt : t < T.ρ (T.σ t) := not_le.mp hlt
    rcases eq_or_lt_of_le (T.rho_le (T.σ t)) with heq | hlt'
    · have hld : T.IsLeftDense (T.σ t) := ⟨T.sigma_mem h.mem, heq, ⟨t, h.mem, h.lt_sigma⟩⟩
      obtain ⟨s, hsT, h1, h2⟩ := (T.isLeftDense_iff (T.sigma_mem h.mem)).mp hld
        (T.σ t - t) (sub_pos.mpr h.lt_sigma)
      exact T.not_mem_of_lt_of_lt_sigma (by linarith) h2 hsT
    · exact T.not_mem_of_lt_of_lt_sigma hgt hlt' (T.rho_mem (T.sigma_mem h.mem))
  · exact T.le_rho_of_lt h.mem h.lt_sigma

theorem isLeftScattered_sigma_of_isRightScattered (h : T.IsRightScattered t) :
    T.IsLeftScattered (T.σ t) :=
  ⟨T.sigma_mem h.mem, by rw [T.rho_sigma_of_isRightScattered h]; exact h.lt_sigma⟩

/-- At a non-right-dense point, `s ≤ t` eventually for `s ∈ T` near `t`. -/
theorem eventually_le_of_not_isRightDense (ht : t ∈ T) (h : ¬T.IsRightDense t) :
    ∀ᶠ s in 𝓝[(T : Set ℝ)] t, s ≤ t := by
  rcases T.isRightScattered_or_isRightDense_or_isGreatest ht with hrs | hrd | hmax
  · have hmem : Iio (T.σ t) ∈ 𝓝 t := Iio_mem_nhds hrs.lt_sigma
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs_lt hsT
    by_contra hgt
    exact T.not_mem_of_lt_of_lt_sigma (not_le.mp hgt) hs_lt hsT
  · exact absurd hrd h
  · filter_upwards [self_mem_nhdsWithin] with s hsT
    exact hmax.2 hsT

/-- At a non-left-dense point, `s ≥ t` eventually for `s ∈ T` near `t`. -/
theorem eventually_ge_of_not_isLeftDense (ht : t ∈ T) (h : ¬T.IsLeftDense t) :
    ∀ᶠ s in 𝓝[(T : Set ℝ)] t, t ≤ s := by
  rcases T.isLeftScattered_or_isLeftDense_or_isLeast ht with hls | hld | hmin
  · have hmem : Ioi (T.ρ t) ∈ 𝓝 t := Ioi_mem_nhds hls.rho_lt
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs_gt hsT
    by_contra hlt
    exact T.not_mem_of_rho_lt_of_lt hs_gt (not_le.mp hlt) hsT
  · exact absurd hld h
  · filter_upwards [self_mem_nhdsWithin] with s hsT
    exact hmin.2 hsT

end Classification

/-! ### The truncated set `T^κ` -/

/-- The derived set `T^κ` (Bohner & Peterson, Definition 1.1):
removes any maximum of `T` that is not left-dense (for any nontrivial time scale this is
precisely removing a left-scattered maximum, and for a singleton `{t₀}` it gives `∅`, ensuring
uniqueness of the `Δ`-derivative at every point of `T^κ`). -/
def kappa (T : TimeScale) : Set ℝ :=
  {t ∈ T | ¬(IsGreatest (T : Set ℝ) t ∧ ¬T.IsLeftDense t)}

section Kappa

variable (T : TimeScale) {t s : ℝ}

theorem mem_kappa_iff :
    t ∈ T.kappa ↔ t ∈ T ∧ ¬(IsGreatest (T : Set ℝ) t ∧ ¬T.IsLeftDense t) :=
  Iff.rfl

/-- For any nontrivial time scale (at least two points), `T^κ` is literally `T` with a
left-scattered maximum removed, matching Bohner & Peterson Definition 1.1 verbatim. -/
theorem mem_kappa_iff_of_nontrivial (hnt : (T : Set ℝ).Nontrivial) :
    t ∈ T.kappa ↔ t ∈ T ∧ ¬(IsGreatest (T : Set ℝ) t ∧ T.IsLeftScattered t) := by
  refine and_congr_right fun ht ↦ not_congr <| and_congr_right fun hmax ↦ ?_
  constructor
  · intro hnld
    rcases T.isLeftScattered_or_isLeftDense_or_isLeast ht with hls | hld | hmin
    · exact hls
    · exact absurd hld hnld
    · obtain ⟨a, ha, b, hb, hab⟩ := hnt
      exact absurd ((le_antisymm (hmax.2 ha) (hmin.2 ha)).trans
        (le_antisymm (hmax.2 hb) (hmin.2 hb)).symm) hab
  · intro hls hld
    linarith [hld.rho_eq, hls.rho_lt]

theorem kappa_subset : T.kappa ⊆ (T : Set ℝ) :=
  fun _ h ↦ h.1

theorem mem_kappa_of_lt (ht : t ∈ T) (hs : s ∈ T) (hts : t < s) : t ∈ T.kappa :=
  ⟨ht, fun h ↦ not_le.mpr hts (h.1.2 hs)⟩

theorem mem_kappa_of_isRightScattered (h : T.IsRightScattered t) : t ∈ T.kappa := by
  obtain ⟨s, hs, hts⟩ := h.exists_gt
  exact T.mem_kappa_of_lt h.mem hs hts

theorem mem_kappa_of_isRightDense (h : T.IsRightDense t) : t ∈ T.kappa := by
  obtain ⟨s, hs, hts⟩ := h.exists_gt
  exact T.mem_kappa_of_lt h.mem hs hts

theorem mem_kappa_of_isLeftDense (h : T.IsLeftDense t) : t ∈ T.kappa :=
  ⟨h.mem, fun ⟨_, hnld⟩ ↦ hnld h⟩

theorem kappa_eq_self_of_no_max (h : ∀ t ∈ T, ∃ s ∈ T, t < s) : T.kappa = (T : Set ℝ) :=
  Subset.antisymm T.kappa_subset fun t ht ↦
    let ⟨_, hs, hts⟩ := h t ht
    T.mem_kappa_of_lt ht hs hts

/-- If `t ∈ T^κ` satisfies `σ(t) = t`, then `t` is either right-dense or left-dense,
hence an accumulation point of `T`. -/
theorem isRightDense_or_isLeftDense_of_mem_kappa_of_sigma_eq
    (ht : t ∈ T.kappa) (hσ : T.σ t = t) :
    T.IsRightDense t ∨ T.IsLeftDense t := by
  rcases T.isRightScattered_or_isRightDense_or_isGreatest ht.1 with hrs | hrd | hmax
  · exact absurd hσ (ne_of_gt hrs.lt_sigma)
  · exact Or.inl hrd
  · right
    by_contra hnld
    exact ht.2 ⟨hmax, hnld⟩

theorem accPt_of_isRightDense (h : T.IsRightDense t) :
    AccPt t (𝓟 (T : Set ℝ)) := by
  rw [accPt_iff_nhds]
  intro U hU
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  obtain ⟨s, hsT, hts, hsε⟩ := (T.isRightDense_iff h.mem).mp h ε hε
  refine ⟨s, ⟨hball ?_, hsT⟩, ne_of_gt hts⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
  linarith

theorem accPt_of_isLeftDense (h : T.IsLeftDense t) :
    AccPt t (𝓟 (T : Set ℝ)) := by
  rw [accPt_iff_nhds]
  intro U hU
  rw [Metric.mem_nhds_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU
  obtain ⟨s, hsT, hsε, hst⟩ := (T.isLeftDense_iff h.mem).mp h ε hε
  refine ⟨s, ⟨hball ?_, hsT⟩, ne_of_lt hst⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hst)]
  linarith

theorem accPt_of_mem_kappa_of_sigma_eq
    (ht : t ∈ T.kappa) (hσ : T.σ t = t) :
    AccPt t (𝓟 (T : Set ℝ)) := by
  rcases T.isRightDense_or_isLeftDense_of_mem_kappa_of_sigma_eq ht hσ with h | h
  · exact T.accPt_of_isRightDense h
  · exact T.accPt_of_isLeftDense h

end Kappa

/-! ### Restriction to a closed interval -/

/-- Restrict a time scale `T` to the closed interval `[a, b]` (`a ∈ T`, `a ≤ b`). -/
def restrictIcc (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hab : a ≤ b) : TimeScale :=
  ⟨(T : Set ℝ) ∩ Icc a b, T.isClosed.inter isClosed_Icc, ⟨a, ha, le_rfl, hab⟩⟩

theorem coe_restrictIcc (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hab : a ≤ b) :
    (T.restrictIcc ha hab : Set ℝ) = (T : Set ℝ) ∩ Icc a b :=
  rfl

@[simp]
theorem mem_restrictIcc_iff (T : TimeScale) {a b t : ℝ} (ha : a ∈ T) (hab : a ≤ b) :
    t ∈ T.restrictIcc ha hab ↔ t ∈ T ∧ a ≤ t ∧ t ≤ b :=
  Iff.rfl

theorem sigma_restrictIcc_eq (T : TimeScale) {a b t : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (ht : t ∈ (T : Set ℝ) ∩ Ico a b) :
    (T.restrictIcc ha hab).σ t = T.σ t := by
  let T' := T.restrictIcc ha hab
  have hb' : b ∈ T' := ⟨hb, hab, le_rfl⟩
  have hex' : ∃ s ∈ T', t < s := ⟨b, hb', ht.2.2⟩
  have hex : ∃ s ∈ T, t < s := ⟨b, hb, ht.2.2⟩
  apply le_antisymm
  · rcases eq_or_lt_of_le (T.sigma_le_of_lt hb ht.2.2) with hσb | hσb
    · rw [hσb]
      exact T'.sigma_le_of_lt hb' ht.2.2
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt : sInf {s : ℝ | s ∈ T ∧ t < s} < min (T.σ t + ε) b := by
        rw [← T.sigma_eq_sInf hex]
        exact lt_min (by linarith) hσb
      obtain ⟨s, ⟨hsT, hts⟩, hsmin⟩ :=
        exists_lt_of_csInf_lt (⟨b, hb, ht.2.2⟩ : Set.Nonempty {s : ℝ | s ∈ T ∧ t < s}) hlt
      have hs' : s ∈ T' := ⟨hsT, ht.2.1.trans hts.le, (lt_of_lt_of_le hsmin (min_le_right _ _)).le⟩
      exact (T'.sigma_le_of_lt hs' hts).trans (le_of_lt (lt_of_lt_of_le hsmin (min_le_left _ _)))
  · rw [T.sigma_eq_sInf hex, T'.sigma_eq_sInf hex']
    refine le_csInf hex' ?_
    rintro s ⟨hs', hts⟩
    exact csInf_le ⟨t, fun _ hu ↦ le_of_lt hu.2⟩ ⟨hs'.1, hts⟩

theorem mu_restrictIcc_eq (T : TimeScale) {a b t : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (ht : t ∈ (T : Set ℝ) ∩ Ico a b) :
    (T.restrictIcc ha hab).μ t = T.μ t := by
  simp only [μ, T.sigma_restrictIcc_eq ha hb hab ht]

/-- The right endpoint is fixed by the forward jump on the restriction. -/
theorem sigma_restrictIcc_right (T : TimeScale) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≤ b) : (T.restrictIcc ha hab).σ b = b := by
  apply (T.restrictIcc ha hab).sigma_eq_self_of_isGreatest
  exact ⟨⟨hb, hab, le_rfl⟩, fun _ hs ↦ hs.2.2⟩

theorem mu_restrictIcc_right (T : TimeScale) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≤ b) : (T.restrictIcc ha hab).μ b = 0 := by
  simp [μ, T.sigma_restrictIcc_right ha hb hab]

/-- The kappa set of a singleton restriction is empty. -/
theorem kappa_restrictIcc_self (T : TimeScale) {a : ℝ} (ha : a ∈ T) :
    (T.restrictIcc ha le_rfl).kappa = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have hta : t = a := le_antisymm ht.1.2.2 ht.1.2.1
  subst t
  apply ht.2
  constructor
  · exact ⟨ht.1, fun _ hs ↦ hs.2.2⟩
  · intro h
    obtain ⟨s, hs, hsa⟩ := h.exists_lt
    exact not_lt_of_ge hs.2.1 hsa

/-! ### Countability of scattered points -/

/-- The set of all right-scattered points of `T`. -/
def rightScatteredSet (T : TimeScale) : Set ℝ :=
  {t | T.IsRightScattered t}

/-- The set of all left-scattered points of `T`. -/
def leftScatteredSet (T : TimeScale) : Set ℝ :=
  {t | T.IsLeftScattered t}

theorem rightScatteredSet_subset (T : TimeScale) : T.rightScatteredSet ⊆ (T : Set ℝ) :=
  fun _ h ↦ h.mem

theorem leftScatteredSet_subset (T : TimeScale) : T.leftScatteredSet ⊆ (T : Set ℝ) :=
  fun _ h ↦ h.mem

/-- Every time scale has at most countably many right-scattered points. -/
theorem countable_rightScatteredSet (T : TimeScale) : T.rightScatteredSet.Countable := by
  have hex : ∀ t : T.rightScatteredSet, ∃ q : ℚ, (t : ℝ) < q ∧ (q : ℝ) < T.σ t :=
    fun t ↦ exists_rat_btwn t.2.lt_sigma
  choose f hf1 hf2 using hex
  have hinj : Function.Injective f := by
    intro t₁ t₂ hfeq
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : T.σ t₁ ≤ t₂ := T.sigma_le_of_lt t₂.2.mem hlt
      have h2 : (f t₁ : ℝ) < T.σ t₁ := hf2 t₁
      have h3 : (t₂ : ℝ) < (f t₂ : ℝ) := hf1 t₂
      rw [hfeq] at h2
      linarith
    · have h1 : T.σ t₂ ≤ t₁ := T.sigma_le_of_lt t₁.2.mem hgt
      have h2 : (f t₂ : ℝ) < T.σ t₂ := hf2 t₂
      have h3 : (t₁ : ℝ) < (f t₁ : ℝ) := hf1 t₁
      rw [← hfeq] at h2
      linarith
  exact Set.countable_coe_iff.mp (hinj.countable)

/-- Every time scale has at most countably many left-scattered points. -/
theorem countable_leftScatteredSet (T : TimeScale) : T.leftScatteredSet.Countable := by
  have hex : ∀ t : T.leftScatteredSet, ∃ q : ℚ, T.ρ t < q ∧ (q : ℝ) < t :=
    fun t ↦ exists_rat_btwn t.2.rho_lt
  choose f hf1 hf2 using hex
  have hinj : Function.Injective f := by
    intro t₁ t₂ hfeq
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (t₁ : ℝ) ≤ T.ρ t₂ := T.le_rho_of_lt t₁.2.mem hlt
      have h2 : T.ρ t₂ < (f t₂ : ℝ) := hf1 t₂
      have h3 : (f t₁ : ℝ) < (t₁ : ℝ) := hf2 t₁
      rw [hfeq] at h3
      linarith
    · have h1 : (t₂ : ℝ) ≤ T.ρ t₁ := T.le_rho_of_lt t₂.2.mem hgt
      have h2 : T.ρ t₁ < (f t₁ : ℝ) := hf1 t₁
      have h3 : (f t₂ : ℝ) < (t₂ : ℝ) := hf2 t₂
      rw [← hfeq] at h3
      linarith
  exact Set.countable_coe_iff.mp (hinj.countable)

end TimeScale
