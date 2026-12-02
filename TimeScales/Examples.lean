/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import TimeScales.DeltaDeriv

/-!
# Concrete Time Scales and Examples

This file formalizes Section 1.3 of Martin Bohner and Allan Peterson,
*Dynamic Equations on Time Scales: An Introduction with Applications* (Birkhäuser, 2001).

## Main definitions

* `TimeScale.reals`: The real line `ℝ`, where `σ(t) = t`, `μ(t) = 0`, and `Δ`-differentiation
  coincides with ordinary differentiation `HasDerivAt`.
* `TimeScale.closedIcc a b hab`: The compact real interval `[a, b]`.
* `TimeScale.integers`: The integer lattice `ℤ`, where `σ(n) = n + 1`, `μ(n) = 1`, and
  `f^Δ(n) = f(n + 1) - f(n)` is the forward difference operator.
* `TimeScale.hIntegers h hh`: The uniform lattice `hℤ` (`h > 0`), where `σ(t) = t + h`,
  `μ(t) = h`, and `f^Δ(t) = (f(t + h) - f(t)) / h`.
* `TimeScale.qNumbers q hq`: The quantum time scale `q^ℕ₀ = {q^n | n ∈ ℕ}` (`q > 1`), where
  `σ(q^n) = q^(n + 1)`, `μ(q^n) = (q - 1) * q^n`, and `f^Δ(t) = (f(q * t) - f(t)) / ((q - 1) * t)`
  is the Jackson `q`-derivative.
* `TimeScale.qClosure q hq`: The two-sided quantum time scale `q^ℤ ∪ {0}` (`q > 1`), where
  `0` is a right-dense minimum (`σ(0) = 0`, `μ(0) = 0`) and `σ(q^n) = q^(n + 1)`,
  `ρ(q^n) = q^(n - 1)`, `μ(q^n) = (q - 1) * q^n` for all `n ∈ ℤ`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

/-! ### The real line `ℝ` -/

/-- The real line `ℝ` as a time scale. -/
def reals : TimeScale where
  carrier := univ
  isClosed' := isClosed_univ
  nonempty' := univ_nonempty

@[simp]
theorem mem_reals (t : ℝ) : t ∈ reals := trivial

@[simp]
theorem coe_reals : (reals : Set ℝ) = univ := rfl

@[simp]
theorem sigma_reals (t : ℝ) : reals.σ t = t := by
  have hex : ∃ s ∈ reals, t < s := ⟨t + 1, trivial, by linarith⟩
  rw [reals.sigma_eq_sInf hex]
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    exact csInf_le ⟨t, fun _ hs ↦ hs.2.le⟩ ⟨trivial, by linarith⟩
  · exact le_csInf hex (fun _ hs ↦ hs.2.le)

@[simp]
theorem rho_reals (t : ℝ) : reals.ρ t = t := by
  have hex : ∃ s ∈ reals, s < t := ⟨t - 1, trivial, by linarith⟩
  rw [reals.rho_eq_sSup hex]
  apply le_antisymm
  · exact csSup_le hex (fun _ hs ↦ hs.2.le)
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hle : t - ε ≤ sSup {s : ℝ | s ∈ reals ∧ s < t} :=
      le_csSup ⟨t, fun _ hs ↦ hs.2.le⟩ ⟨trivial, by linarith⟩
    linarith

@[simp]
theorem mu_reals (t : ℝ) : reals.μ t = 0 := by
  simp [TimeScale.μ]

theorem isRightDense_reals (t : ℝ) : reals.IsRightDense t :=
  ⟨trivial, sigma_reals t, ⟨t + 1, trivial, by linarith⟩⟩

theorem isLeftDense_reals (t : ℝ) : reals.IsLeftDense t :=
  ⟨trivial, rho_reals t, ⟨t - 1, trivial, by linarith⟩⟩

theorem isDense_reals (t : ℝ) : reals.IsDense t :=
  ⟨isLeftDense_reals t, isRightDense_reals t⟩

@[simp]
theorem kappa_reals : reals.kappa = univ :=
  reals.kappa_eq_self_of_no_max fun t _ ↦ ⟨t + 1, trivial, by linarith⟩

/-- On `T = ℝ`, `Δ`-differentiation is identical to ordinary differentiation `HasDerivAt`. -/
theorem hasDeltaDerivAt_reals_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t : ℝ} :
    reals.HasDeltaDerivAt f f' t ↔ HasDerivAt f f' t := by
  rw [reals.hasDeltaDerivAt_iff_hasDerivWithinAt (sigma_reals t), coe_reals,
    hasDerivWithinAt_univ]

/-! ### Compact real intervals `[a, b]` -/

/-- A nonempty compact interval `[a, b]` (`a ≤ b`) as a time scale. -/
def closedIcc (a b : ℝ) (hab : a ≤ b) : TimeScale where
  carrier := Icc a b
  isClosed' := isClosed_Icc
  nonempty' := ⟨a, left_mem_Icc.mpr hab⟩

@[simp]
theorem mem_closedIcc {a b : ℝ} {hab : a ≤ b} {t : ℝ} :
    t ∈ closedIcc a b hab ↔ a ≤ t ∧ t ≤ b :=
  Iff.rfl

theorem sigma_closedIcc {a b : ℝ} {hab : a ≤ b} {t : ℝ} (ht : t ∈ closedIcc a b hab) :
    (closedIcc a b hab).σ t = t := by
  rcases eq_or_lt_of_le ht.2 with ht2 | hlt
  · rw [ht2]
    exact (closedIcc a b hab).sigma_eq_self_of_isGreatest
      ⟨right_mem_Icc.mpr hab, fun _ hs ↦ hs.2⟩
  · have hex : ∃ s ∈ closedIcc a b hab, t < s := ⟨b, right_mem_Icc.mpr hab, hlt⟩
    rw [(closedIcc a b hab).sigma_eq_sInf hex]
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      let s := min b (t + ε)
      have hs : s ∈ closedIcc a b hab ∧ t < s := by
        refine ⟨⟨le_min (ht.1.trans hlt.le) (by linarith [ht.1]), min_le_left _ _⟩,
          lt_min hlt (by linarith)⟩
      have hbdd : BddBelow {u : ℝ | u ∈ closedIcc a b hab ∧ t < u} := ⟨t, fun _ hu ↦ hu.2.le⟩
      exact (csInf_le hbdd hs).trans (min_le_right _ _)
    · exact le_csInf hex (fun _ hs ↦ hs.2.le)

theorem mu_closedIcc {a b : ℝ} {hab : a ≤ b} {t : ℝ} (ht : t ∈ closedIcc a b hab) :
    (closedIcc a b hab).μ t = 0 := by
  simp [TimeScale.μ, sigma_closedIcc ht]

theorem kappa_closedIcc {a b : ℝ} (hab : a < b) :
    (closedIcc a b hab.le).kappa = Icc a b := by
  ext t
  constructor
  · exact fun h ↦ h.1
  · intro ht
    rcases eq_or_lt_of_le ht.2 with ht2 | hlt
    · subst ht2
      refine ⟨ht, fun ⟨_, hnld⟩ ↦ hnld ?_⟩
      rw [(closedIcc a t hab.le).isLeftDense_iff ht]
      intro ε hε
      refine ⟨max a (t - ε / 2), ⟨le_max_left _ _, max_le hab.le (by linarith)⟩, ?_, ?_⟩
      · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      · exact max_lt hab (by linarith)
    · exact (closedIcc a b hab.le).mem_kappa_of_lt ht (right_mem_Icc.mpr hab.le) hlt

/-! ### The integer lattice `ℤ` -/

theorem isClosed_range_intCast : IsClosed (range (Int.cast : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hlt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun heq ↦ hx ⟨⌊x⌋, heq⟩
  have hgt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  refine ⟨min (x - ⌊x⌋) ((⌊x⌋ : ℝ) + 1 - x), lt_min (by linarith) (by linarith), ?_⟩
  intro y hy ⟨n, hn⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hy1 : (⌊x⌋ : ℝ) < y := by
    have := (abs_lt.mp (lt_of_lt_of_le hy (min_le_left _ _))).1
    linarith
  have hy2 : y < (⌊x⌋ : ℝ) + 1 := by
    have := (abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _))).2
    linarith
  rw [← hn] at hy1 hy2
  have hn1 : ⌊x⌋ < n := by exact_mod_cast hy1
  have hn2 : n < ⌊x⌋ + 1 := by exact_mod_cast hy2
  omega

/-- The integer lattice `ℤ ⊂ ℝ` as a time scale. -/
def integers : TimeScale where
  carrier := range (Int.cast : ℤ → ℝ)
  isClosed' := isClosed_range_intCast
  nonempty' := ⟨0, 0, Int.cast_zero⟩

@[simp]
theorem intCast_mem_integers (n : ℤ) : (n : ℝ) ∈ integers :=
  ⟨n, rfl⟩

@[simp]
theorem sigma_integers (n : ℤ) : integers.σ (n : ℝ) = (n : ℝ) + 1 := by
  have hex : ∃ s ∈ integers, (n : ℝ) < s := ⟨(n + 1 : ℤ), ⟨n + 1, rfl⟩, by push_cast; linarith⟩
  rw [integers.sigma_eq_sInf hex]
  apply le_antisymm
  · exact csInf_le ⟨(n : ℝ), fun _ hs ↦ hs.2.le⟩
      ⟨⟨n + 1, by push_cast; rfl⟩, by linarith⟩
  · refine le_csInf hex ?_
    rintro s ⟨⟨m, rfl⟩, hnm⟩
    have hm : n + 1 ≤ m := Int.add_one_le_iff.mpr (by exact_mod_cast hnm)
    exact_mod_cast hm

@[simp]
theorem rho_integers (n : ℤ) : integers.ρ (n : ℝ) = (n : ℝ) - 1 := by
  have hex : ∃ s ∈ integers, s < (n : ℝ) := ⟨(n - 1 : ℤ), ⟨n - 1, rfl⟩, by push_cast; linarith⟩
  rw [integers.rho_eq_sSup hex]
  apply le_antisymm
  · refine csSup_le hex ?_
    rintro s ⟨⟨m, rfl⟩, hmn⟩
    have hm : m ≤ n - 1 := Int.le_sub_one_iff.mpr (by exact_mod_cast hmn)
    exact_mod_cast hm
  · exact le_csSup ⟨(n : ℝ), fun _ hs ↦ hs.2.le⟩
      ⟨⟨n - 1, by push_cast; rfl⟩, by linarith⟩

@[simp]
theorem mu_integers (n : ℤ) : integers.μ (n : ℝ) = 1 := by
  simp [TimeScale.μ]

theorem isRightScattered_integers (n : ℤ) : integers.IsRightScattered (n : ℝ) :=
  ⟨intCast_mem_integers n, by rw [sigma_integers]; linarith⟩

theorem isLeftScattered_integers (n : ℤ) : integers.IsLeftScattered (n : ℝ) :=
  ⟨intCast_mem_integers n, by rw [rho_integers]; linarith⟩

theorem isIsolated_integers (n : ℤ) : integers.IsIsolated (n : ℝ) :=
  ⟨isLeftScattered_integers n, isRightScattered_integers n⟩

@[simp]
theorem kappa_integers : integers.kappa = (integers : Set ℝ) := by
  refine integers.kappa_eq_self_of_no_max ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨((n + 1 : ℤ) : ℝ), intCast_mem_integers (n + 1), by push_cast; linarith⟩

/-- Every point of `ℤ` is isolated in `ℤ`, so every function is continuous within `ℤ`. -/
theorem continuousWithinAt_integers {α : Type*} [TopologicalSpace α] (f : ℝ → α) (n : ℤ) :
    ContinuousWithinAt f (integers : Set ℝ) (n : ℝ) := by
  have hev : ∀ᶠ s in 𝓝[(integers : Set ℝ)] (n : ℝ), s = (n : ℝ) := by
    have h1 := integers.eventually_le_of_not_isRightDense (intCast_mem_integers n)
      fun hrd ↦ ne_of_lt (isRightScattered_integers n).lt_sigma hrd.sigma_eq.symm
    have h2 := integers.eventually_ge_of_not_isLeftDense (intCast_mem_integers n)
      fun hld ↦ ne_of_lt (isLeftScattered_integers n).rho_lt hld.rho_eq
    filter_upwards [h1, h2] with s hs1 hs2
    exact le_antisymm hs1 hs2
  exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by rw [hs])

/-- On `T = ℤ`, every function `f : ℝ → E` is `Δ`-differentiable everywhere, and its
`Δ`-derivative is the forward difference `f(n + 1) - f(n)`. -/
theorem hasDeltaDerivAt_integers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (n : ℤ) :
    integers.HasDeltaDerivAt f (f ((n : ℝ) + 1) - f (n : ℝ)) (n : ℝ) := by
  rw [integers.hasDeltaDerivAt_iff_of_isRightScattered (isRightScattered_integers n)]
  refine ⟨continuousWithinAt_integers f n, ?_⟩
  simp [sigma_integers, mu_integers]

/-! ### The uniform lattice `hℤ` (`h > 0`) -/

theorem isClosed_hIntegers {h : ℝ} (hh : 0 < h) :
    IsClosed (range fun n : ℤ ↦ h * (n : ℝ)) := by
  have heq : (range fun n : ℤ ↦ h * (n : ℝ)) =
      (fun x : ℝ ↦ h⁻¹ * x) ⁻¹' (range (Int.cast : ℤ → ℝ)) := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, by field_simp [hh.ne']⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      calc h * (n : ℝ) = h * (h⁻¹ * x) := by rw [hn]
        _ = x := by field_simp [hh.ne']
  rw [heq]
  exact isClosed_range_intCast.preimage (continuous_const.mul continuous_id)

/-- The uniform lattice `hℤ = {h * n | n ∈ ℤ}` for `h > 0` as a time scale. -/
def hIntegers (h : ℝ) (hh : 0 < h) : TimeScale where
  carrier := range fun n : ℤ ↦ h * (n : ℝ)
  isClosed' := isClosed_hIntegers hh
  nonempty' := ⟨0, 0, by simp⟩

theorem mul_intCast_mem_hIntegers {h : ℝ} (hh : 0 < h) (n : ℤ) :
    h * (n : ℝ) ∈ hIntegers h hh :=
  ⟨n, rfl⟩

theorem sigma_hIntegers {h : ℝ} (hh : 0 < h) (n : ℤ) :
    (hIntegers h hh).σ (h * (n : ℝ)) = h * (n : ℝ) + h := by
  have hex : ∃ s ∈ hIntegers h hh, h * (n : ℝ) < s :=
    ⟨h * ((n + 1 : ℤ) : ℝ), ⟨n + 1, rfl⟩, by push_cast; linarith⟩
  rw [(hIntegers h hh).sigma_eq_sInf hex]
  apply le_antisymm
  · exact csInf_le ⟨h * (n : ℝ), fun _ hs ↦ hs.2.le⟩
      ⟨⟨n + 1, by push_cast; ring⟩, by linarith⟩
  · refine le_csInf hex ?_
    rintro s ⟨⟨m, rfl⟩, hnm⟩
    have hlt : (n : ℝ) < (m : ℝ) := lt_of_mul_lt_mul_left hnm hh.le
    have hm : n + 1 ≤ m := Int.add_one_le_iff.mpr (by exact_mod_cast hlt)
    have hm' : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith

theorem rho_hIntegers {h : ℝ} (hh : 0 < h) (n : ℤ) :
    (hIntegers h hh).ρ (h * (n : ℝ)) = h * (n : ℝ) - h := by
  have hex : ∃ s ∈ hIntegers h hh, s < h * (n : ℝ) :=
    ⟨h * ((n - 1 : ℤ) : ℝ), ⟨n - 1, rfl⟩, by push_cast; linarith⟩
  rw [(hIntegers h hh).rho_eq_sSup hex]
  apply le_antisymm
  · refine csSup_le hex ?_
    rintro s ⟨⟨m, rfl⟩, hmn⟩
    have hlt : (m : ℝ) < (n : ℝ) := lt_of_mul_lt_mul_left hmn hh.le
    have hm : m ≤ n - 1 := Int.le_sub_one_iff.mpr (by exact_mod_cast hlt)
    have hm' : (m : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hm
    nlinarith
  · exact le_csSup ⟨h * (n : ℝ), fun _ hs ↦ hs.2.le⟩
      ⟨⟨n - 1, by push_cast; ring⟩, by linarith⟩

theorem mu_hIntegers {h : ℝ} (hh : 0 < h) (n : ℤ) :
    (hIntegers h hh).μ (h * (n : ℝ)) = h := by
  simp [TimeScale.μ, sigma_hIntegers hh n]

/-- On `T = hℤ`, the `Δ`-derivative of any function is the step-`h` forward difference quotient. -/
theorem hasDeltaDerivAt_hIntegers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : 0 < h) (f : ℝ → E) (n : ℤ) :
    (hIntegers h hh).HasDeltaDerivAt f
      (h⁻¹ • (f (h * (n : ℝ) + h) - f (h * (n : ℝ)))) (h * (n : ℝ)) := by
  have hrs : (hIntegers h hh).IsRightScattered (h * (n : ℝ)) :=
    ⟨mul_intCast_mem_hIntegers hh n, by rw [sigma_hIntegers hh n]; linarith⟩
  have hls : (hIntegers h hh).IsLeftScattered (h * (n : ℝ)) :=
    ⟨mul_intCast_mem_hIntegers hh n, by rw [rho_hIntegers hh n]; linarith⟩
  rw [(hIntegers h hh).hasDeltaDerivAt_iff_of_isRightScattered hrs]
  refine ⟨?_, by simp [sigma_hIntegers hh n, mu_hIntegers hh n]⟩
  have hev : ∀ᶠ s in 𝓝[((hIntegers h hh) : Set ℝ)] (h * (n : ℝ)), s = h * (n : ℝ) := by
    have h1 := (hIntegers h hh).eventually_le_of_not_isRightDense hrs.mem
      fun hrd ↦ ne_of_lt hrs.lt_sigma hrd.sigma_eq.symm
    have h2 := (hIntegers h hh).eventually_ge_of_not_isLeftDense hls.mem
      fun hld ↦ ne_of_lt hls.rho_lt hld.rho_eq
    filter_upwards [h1, h2] with s hs1 hs2
    exact le_antisymm hs1 hs2
  exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by rw [hs])

/-! ### The quantum time scale `q^ℕ₀` (`q > 1`) -/

theorem isClosed_qNumbers {q : ℝ} (hq : 1 < q) :
    IsClosed (range fun n : ℕ ↦ q ^ n) := by
  have hmono : StrictMono (fun n : ℕ ↦ q ^ n) := pow_right_strictMono₀ hq
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have htend : Tendsto (fun n : ℕ ↦ q ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend (|x| + 2)).exists
  -- Any `q^n` with `n ≥ N` is at distance `> 1` from `x`.
  -- Only finitely many `n < N` can lie close to `x`, and none equals `x`.
  let S : Finset ℕ := Finset.range N
  have hne : ∀ n ∈ S, x ≠ q ^ n := fun n _ heq ↦ hx ⟨n, heq.symm⟩
  by_cases hS : S.Nonempty
  · let d := S.inf' hS (fun n ↦ |x - q ^ n|)
    have hd : 0 < d := by
      rw [Finset.lt_inf'_iff]
      intro n hn
      exact abs_pos.mpr (sub_ne_zero.mpr (hne n hn))
    refine ⟨min 1 d, lt_min one_pos hd, ?_⟩
    rintro y hy ⟨n, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    by_cases hn : n < N
    · have hmem : n ∈ S := Finset.mem_range.mpr hn
      have hle : d ≤ |x - q ^ n| := Finset.inf'_le _ hmem
      have hlt : |q ^ n - x| < d := lt_of_lt_of_le hy (min_le_right _ _)
      rw [abs_sub_comm] at hlt
      linarith
    · push Not at hn
      have hge : |x| + 2 ≤ q ^ n := hN.trans (hmono.monotone hn)
      have hlt : |q ^ n - x| < 1 := lt_of_lt_of_le hy (min_le_left _ _)
      have h1 : q ^ n - x < 1 := (abs_lt.mp hlt).2
      have h2 : x ≤ |x| := le_abs_self x
      linarith
  · refine ⟨1, one_pos, ?_⟩
    rintro y hy ⟨n, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hN0 : N = 0 := by
      by_contra h0
      exact hS ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero h0)⟩
    have hge : |x| + 2 ≤ q ^ n := hN.trans (hmono.monotone (by omega))
    have h1 : q ^ n - x < 1 := (abs_lt.mp hy).2
    have h2 : x ≤ |x| := le_abs_self x
    linarith

/-- The quantum time scale `q^ℕ₀ = {q^n | n ∈ ℕ}` for `q > 1` (Bohner & Peterson, Section 1.3). -/
def qNumbers (q : ℝ) (hq : 1 < q) : TimeScale where
  carrier := range fun n : ℕ ↦ q ^ n
  isClosed' := isClosed_qNumbers hq
  nonempty' := ⟨1, 0, pow_zero q⟩

theorem pow_mem_qNumbers {q : ℝ} (hq : 1 < q) (n : ℕ) : q ^ n ∈ qNumbers q hq :=
  ⟨n, rfl⟩

theorem sigma_qNumbers {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (qNumbers q hq).σ (q ^ n) = q ^ (n + 1) := by
  have hmono : StrictMono (fun k : ℕ ↦ q ^ k) := pow_right_strictMono₀ hq
  have hex : ∃ s ∈ qNumbers q hq, q ^ n < s :=
    ⟨q ^ (n + 1), pow_mem_qNumbers hq (n + 1), hmono (Nat.lt_succ_self n)⟩
  rw [(qNumbers q hq).sigma_eq_sInf hex]
  apply le_antisymm
  · exact csInf_le ⟨q ^ n, fun _ hs ↦ hs.2.le⟩
      ⟨pow_mem_qNumbers hq (n + 1), hmono (Nat.lt_succ_self n)⟩
  · refine le_csInf hex ?_
    rintro s ⟨⟨m, rfl⟩, hnm⟩
    have hm : n + 1 ≤ m := Nat.succ_le_of_lt (hmono.lt_iff_lt.mp hnm)
    exact hmono.monotone hm

theorem mu_qNumbers {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (qNumbers q hq).μ (q ^ n) = (q - 1) * q ^ n := by
  unfold TimeScale.μ
  rw [sigma_qNumbers hq n, pow_succ]
  ring

/-- On `T = q^ℕ₀`, every function `f : ℝ → E` is `Δ`-differentiable everywhere, and its
`Δ`-derivative is the **Jackson `q`-derivative** `(f(q * t) - f(t)) / ((q - 1) * t)`. -/
theorem hasDeltaDerivAt_qNumbers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 1 < q) (f : ℝ → E) (n : ℕ) :
    (qNumbers q hq).HasDeltaDerivAt f
      (((q - 1) * q ^ n)⁻¹ • (f (q * q ^ n) - f (q ^ n))) (q ^ n) := by
  have hmono : StrictMono (fun k : ℕ ↦ q ^ k) := pow_right_strictMono₀ hq
  have hrs : (qNumbers q hq).IsRightScattered (q ^ n) :=
    ⟨pow_mem_qNumbers hq n, by rw [sigma_qNumbers hq n]; exact hmono (Nat.lt_succ_self n)⟩
  rw [(qNumbers q hq).hasDeltaDerivAt_iff_of_isRightScattered hrs]
  refine ⟨?_, ?_⟩
  · -- Every point of `q^ℕ₀` is isolated on both sides (either left-scattered or `min = 1`).
    have hnld : ¬(qNumbers q hq).IsLeftDense (q ^ n) := by
      intro hld
      rcases n with _ | k
      · obtain ⟨s, ⟨m, rfl⟩, hlt⟩ := hld.exists_lt
        have : (1 : ℝ) ≤ q ^ m := one_le_pow₀ hq.le
        simp only [pow_zero] at hlt
        linarith
      · obtain ⟨s, ⟨m, rfl⟩, h1, h2⟩ :=
          ((qNumbers q hq).isLeftDense_iff (pow_mem_qNumbers hq (k + 1))).mp hld
            (q ^ (k + 1) - q ^ k) (sub_pos.mpr (hmono (Nat.lt_succ_self k)))
        have hlt1 : k < m := hmono.lt_iff_lt.mp (by linarith)
        have hlt2 : m < k + 1 := hmono.lt_iff_lt.mp h2
        omega
    have hev : ∀ᶠ s in 𝓝[((qNumbers q hq) : Set ℝ)] (q ^ n), s = q ^ n := by
      have h1 := (qNumbers q hq).eventually_le_of_not_isRightDense hrs.mem
        fun hrd ↦ ne_of_lt hrs.lt_sigma hrd.sigma_eq.symm
      have h2 := (qNumbers q hq).eventually_ge_of_not_isLeftDense hrs.mem hnld
      filter_upwards [h1, h2] with s hs1 hs2
      exact le_antisymm hs1 hs2
    exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by rw [hs])
  · rw [sigma_qNumbers hq n, mu_qNumbers hq n, pow_succ']

/-! ### The two-sided quantum time scale `q^ℤ ∪ {0}` (`q > 1`) -/

theorem isClosed_qClosure {q : ℝ} (hq : 1 < q) :
    IsClosed (insert (0 : ℝ) (range fun n : ℤ ↦ q ^ n)) := by
  have hq0 : 0 < q := by linarith
  have hmono : StrictMono (fun n : ℤ ↦ q ^ n) := zpow_right_strictMono₀ hq
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hx0 : x ≠ 0 := fun h ↦ hx (Or.inl h)
  have hxr : ∀ n : ℤ, x ≠ q ^ n := fun n h ↦ hx (Or.inr ⟨n, h.symm⟩)
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · refine ⟨Iio 0, ?_, isOpen_Iio, hneg⟩
    rintro y hy (rfl | ⟨n, rfl⟩)
    · exact lt_irrefl 0 hy
    · exact not_lt_of_ge (zpow_nonneg hq0.le n) hy
  · obtain ⟨M, hM⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hq) (x + 1)).exists
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hq) (x⁻¹ + 1)).exists
    have hqN_pos : (0 : ℝ) < q ^ N := pow_pos hq0 N
    have hlow : q ^ (-(N : ℤ)) < x := by
      rw [zpow_neg, zpow_natCast]
      have hxinv : x⁻¹ < q ^ N := by linarith
      exact (inv_lt_comm₀ hpos hqN_pos).mp hxinv
    have hhigh : x < q ^ (M : ℤ) := by
      rw [zpow_natCast]; linarith
    let S : Finset ℤ := (Finset.Icc (-(N : ℤ)) (M : ℤ)).filter (fun k ↦ q ^ k < x)
    have hS : S.Nonempty := ⟨-(N : ℤ), Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hlow⟩⟩
    let k : ℤ := S.max' hS
    have hk_mem : k ∈ S := Finset.max'_mem S hS
    have hk_lt : q ^ k < x := (Finset.mem_filter.mp hk_mem).2
    have hle_k1 : x ≤ q ^ (k + 1) := by
      by_contra hlt
      push Not at hlt
      have hk1_le : k + 1 ≤ M := le_of_lt (hmono.lt_iff_lt.mp (hlt.trans hhigh))
      have hk_ge : -(N : ℤ) ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).1
      have hk1_mem : k + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, hk1_le⟩, hlt⟩
      have := Finset.le_max' S (k + 1) hk1_mem
      omega
    have hx_lt_k1 : x < q ^ (k + 1) := lt_of_le_of_ne hle_k1 (hxr (k + 1))
    refine ⟨Ioo (q ^ k) (q ^ (k + 1)), ?_, isOpen_Ioo, ⟨hk_lt, hx_lt_k1⟩⟩
    rintro y ⟨hy1, hy2⟩ (rfl | ⟨m, rfl⟩)
    · exact not_lt_of_ge (zpow_nonneg hq0.le k) hy1
    · have hkm : k < m := hmono.lt_iff_lt.mp hy1
      have hmk1 : m < k + 1 := hmono.lt_iff_lt.mp hy2
      omega

/-- The two-sided quantum time scale `q^ℤ ∪ {0}` for `q > 1` (Bohner & Peterson, Section 1.3),
where `0` is a right-dense minimum and every `q^n` (`n ∈ ℤ`) is isolated. -/
noncomputable def qClosure (q : ℝ) (hq : 1 < q) : TimeScale where
  carrier := insert (0 : ℝ) (range fun n : ℤ ↦ q ^ n)
  isClosed' := isClosed_qClosure hq
  nonempty' := ⟨0, Or.inl rfl⟩

theorem zero_mem_qClosure {q : ℝ} (hq : 1 < q) : (0 : ℝ) ∈ qClosure q hq :=
  Or.inl rfl

theorem zpow_mem_qClosure {q : ℝ} (hq : 1 < q) (n : ℤ) : q ^ n ∈ qClosure q hq :=
  Or.inr ⟨n, rfl⟩

theorem sigma_qClosure_zpow {q : ℝ} (hq : 1 < q) (n : ℤ) :
    (qClosure q hq).σ (q ^ n) = q ^ (n + 1) := by
  have hmono : StrictMono (fun k : ℤ ↦ q ^ k) := zpow_right_strictMono₀ hq
  have hex : ∃ s ∈ qClosure q hq, q ^ n < s :=
    ⟨q ^ (n + 1), zpow_mem_qClosure hq (n + 1), hmono (by omega)⟩
  rw [(qClosure q hq).sigma_eq_sInf hex]
  apply le_antisymm
  · exact csInf_le ⟨q ^ n, fun _ hs ↦ hs.2.le⟩
      ⟨zpow_mem_qClosure hq (n + 1), hmono (by omega)⟩
  · refine le_csInf hex ?_
    rintro s ⟨rfl | ⟨m, rfl⟩, hnm⟩
    · exact absurd hnm (not_lt_of_ge (zpow_nonneg (by linarith) n))
    · have hm : n + 1 ≤ m := by
        have := hmono.lt_iff_lt.mp hnm
        omega
      exact hmono.monotone hm

theorem rho_qClosure_zpow {q : ℝ} (hq : 1 < q) (n : ℤ) :
    (qClosure q hq).ρ (q ^ n) = q ^ (n - 1) := by
  have hq0 : 0 < q := by linarith
  have hmono : StrictMono (fun k : ℤ ↦ q ^ k) := zpow_right_strictMono₀ hq
  have hex : ∃ s ∈ qClosure q hq, s < q ^ n :=
    ⟨q ^ (n - 1), zpow_mem_qClosure hq (n - 1), hmono (by omega)⟩
  rw [(qClosure q hq).rho_eq_sSup hex]
  apply le_antisymm
  · refine csSup_le hex ?_
    rintro s ⟨rfl | ⟨m, rfl⟩, hmn⟩
    · exact zpow_nonneg hq0.le (n - 1)
    · have hm : m ≤ n - 1 := by
        have := hmono.lt_iff_lt.mp hmn
        omega
      exact hmono.monotone hm
  · exact le_csSup ⟨q ^ n, fun _ hs ↦ hs.2.le⟩
      ⟨zpow_mem_qClosure hq (n - 1), hmono (by omega)⟩

theorem mu_qClosure_zpow {q : ℝ} (hq : 1 < q) (n : ℤ) :
    (qClosure q hq).μ (q ^ n) = (q - 1) * q ^ n := by
  unfold TimeScale.μ
  rw [sigma_qClosure_zpow hq n, zpow_add_one₀ (by linarith : q ≠ 0)]
  ring

theorem sigma_qClosure_zero {q : ℝ} (hq : 1 < q) : (qClosure q hq).σ 0 = 0 := by
  have hq0 : 0 < q := by linarith
  have hex : ∃ s ∈ qClosure q hq, (0 : ℝ) < s :=
    ⟨1, Or.inr ⟨0, zpow_zero q⟩, one_pos⟩
  rw [(qClosure q hq).sigma_eq_sInf hex]
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hq) (ε⁻¹ + 1)).exists
    have hqN : (0 : ℝ) < q ^ N := pow_pos hq0 N
    have hlt : q ^ (-(N : ℤ)) < ε := by
      rw [zpow_neg, zpow_natCast]
      exact (inv_lt_comm₀ hε hqN).mp (by linarith)
    have hinf : sInf {s ∈ (qClosure q hq : Set ℝ) | 0 < s} ≤ q ^ (-(N : ℤ)) :=
      csInf_le ⟨0, fun _ hs ↦ hs.2.le⟩ ⟨zpow_mem_qClosure hq (-(N : ℤ)), zpow_pos hq0 _⟩
    exact hinf.trans hlt.le
  · exact le_csInf hex fun _ hs ↦ hs.2.le

theorem mu_qClosure_zero {q : ℝ} (hq : 1 < q) : (qClosure q hq).μ 0 = 0 := by
  simp [TimeScale.μ, sigma_qClosure_zero hq]

theorem isRightDense_qClosure_zero {q : ℝ} (hq : 1 < q) : (qClosure q hq).IsRightDense 0 :=
  ⟨zero_mem_qClosure hq, sigma_qClosure_zero hq, ⟨1, Or.inr ⟨0, zpow_zero q⟩, one_pos⟩⟩

end TimeScale
