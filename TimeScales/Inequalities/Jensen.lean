/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Inequalities.Holder

/-!
# Jensen's inequality (Bohner & Peterson, §6.3)

## Main statements

* `TimeScale.Inequalities.deltaIntegral_pos`: the `Δ`-integral of a positive rd-continuous
  function over a nondegenerate interval is positive.
* `ConvexOn.exists_affine_le_of_mem_interior` (inequality (6.2), Exercise 6.18): a convex
  function on an open interval has a supporting line at every point.
* `TimeScale.Inequalities.jensen` (Theorem 6.17): for `g` rd-continuous with values in an open
  interval `I` and `F` convex on `I`,
  `F((∫_a^b g Δt)/(b - a)) ≤ (∫_a^b F(g(t)) Δt)/(b - a)`.
* `TimeScale.Inequalities.jensen_log` (Example 6.19, any time scale) and
  `TimeScale.Inequalities.amgm_integers` (Example 6.20, the arithmetic-geometric mean
  inequality on `T = ℤ`).

## Implementation notes

The book takes `F : (c, d) → ℝ` continuous and convex; continuity is only used to make `F ∘ g`
rd-continuous, so it is replaced by the hypothesis that `F ∘ g` is rd-continuous. This is
genuinely needed: when `g` has a left-sided limit equal to an endpoint of `(c, d)` at a
left-dense point, `F ∘ g` can fail to have a left-sided limit there, and then
`∫_a^b F(g(t)) Δt` need not exist. The interval may be any open interval, bounded or not
(Example 6.19 uses `(0, ∞)`), so it is given as an open convex set `I ⊆ ℝ`. The values of `g`
are only constrained on `[a, b)`, the domain of integration.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

/-- **Inequality (6.2)** (Exercise 6.18). A function convex on an open set `I ⊆ ℝ` has a
supporting line at each `x₀ ∈ I`: there is `β` with `F(x) - F(x₀) ≥ β (x - x₀)` on `I`. -/
theorem ConvexOn.exists_affine_le_of_isOpen {F : ℝ → ℝ} {I : Set ℝ} (hF : ConvexOn ℝ I F)
    (hI : IsOpen I) {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    ∃ β : ℝ, ∀ x ∈ I, F x₀ + β * (x - x₀) ≤ F x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI x₀ hx₀
  have hmem : ∀ y, |y - x₀| < ε → y ∈ I := fun y hy ↦ hball (by rwa [Metric.mem_ball,
    Real.dist_eq])
  have hl : x₀ - ε / 2 ∈ I := hmem _ (by rw [abs_lt]; constructor <;> linarith)
  have hr : x₀ + ε / 2 ∈ I := hmem _ (by rw [abs_lt]; constructor <;> linarith)
  let S : Set ℝ := (fun x ↦ (F x₀ - F x) / (x₀ - x)) '' {x | x ∈ I ∧ x < x₀}
  have hSne : S.Nonempty := ⟨_, x₀ - ε / 2, ⟨hl, by linarith⟩, rfl⟩
  have hSbdd : ∀ y ∈ I, x₀ < y → ∀ s ∈ S, s ≤ (F y - F x₀) / (y - x₀) := by
    rintro y hy hxy _ ⟨x, ⟨hx, hxx⟩, rfl⟩
    exact hF.slope_mono_adjacent hx hy hxx hxy
  have hbdd : BddAbove S := ⟨_, hSbdd _ hr (by linarith)⟩
  refine ⟨sSup S, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have h := le_csSup hbdd (⟨x, ⟨hx, hlt⟩, rfl⟩ : (F x₀ - F x) / (x₀ - x) ∈ S)
    rw [div_le_iff₀ (by linarith)] at h
    nlinarith
  · simp
  · have h := csSup_le hSne (hSbdd x hx hgt)
    rw [le_div_iff₀ (by linarith)] at h
    linarith

namespace TimeScale.Inequalities

open TimeScale

variable {T : TimeScale}

/-- The `Δ`-integral of an rd-continuous function that is positive on `[a, b) ∩ T`, `a < b`, is
positive. -/
theorem deltaIntegral_pos {f : ℝ → ℝ} (hf : T.IsRdContinuous f) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hab : a < b) (h : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, 0 < f t) :
    0 < T.deltaIntegral f a b := by
  rw [T.deltaIntegral_of_le f hab.le]
  have hae : ∀ᵐ t ∂T.deltaMeasure.restrict (Ico a b), t ∈ (T : Set ℝ) ∩ Ico a b := by
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure,
      ae_restrict_mem measurableSet_Ico] with t h1 h2
    exact ⟨h1, h2⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae (by filter_upwards [hae] with t ht using
    (h t ht).le) (hf.integrableOn_Ico ha hb)]
  have hsub : Ico a b ∩ (T : Set ℝ) ⊆ Function.support f ∩ Ico a b :=
    fun t ⟨h1, h2⟩ ↦ ⟨(h t ⟨h2, h1⟩).ne', h1⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [measure_inter_conull T.deltaMeasure_compl, T.deltaMeasure_Ico ha hb]
  exact ENNReal.ofReal_pos.mpr (by linarith)

/-- The mean value `(∫_a^b g Δt)/(b - a)` of an rd-continuous `g` with values in an open convex
set `I` lies in `I`. -/
theorem mean_mem {g : ℝ → ℝ} (hg : T.IsRdContinuous g) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a < b) {I : Set ℝ} (hI : Convex ℝ I) (hgI : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, g t ∈ I) :
    T.deltaIntegral g a b / (b - a) ∈ I := by
  set m := T.deltaIntegral g a b / (b - a)
  have hba : 0 < b - a := by linarith
  have hint : T.deltaIntegral (fun _ ↦ m) a b = T.deltaIntegral g a b := by
    rw [T.deltaIntegral_const ha hb, smul_eq_mul]
    simp only [m]
    field_simp
  have haT : a ∈ (T : Set ℝ) ∩ Ico a b := ⟨ha, le_rfl, hab⟩
  by_contra hm
  have hside : (∀ t ∈ (T : Set ℝ) ∩ Ico a b, g t < m) ∨
      ∀ t ∈ (T : Set ℝ) ∩ Ico a b, m < g t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨t₁, ht₁, h₁⟩, ⟨t₂, ht₂, h₂⟩⟩ := hcon
    have hne : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, g t ≠ m := fun t ht he ↦ hm (he ▸ hgI t ht)
    have h₁' := lt_of_le_of_ne h₁ (hne t₁ ht₁).symm
    have h₂' := lt_of_le_of_ne h₂ (hne t₂ ht₂)
    exact hm (hI.ordConnected.out (hgI t₂ ht₂) (hgI t₁ ht₁) ⟨h₂'.le, h₁'.le⟩)
  rcases hside with hlt | hgt
  · have := deltaIntegral_pos ((isRdContinuous_const T m).sub hg) ha hb hab
      (fun t ht ↦ sub_pos.mpr (hlt t ht))
    rw [T.deltaIntegral_sub (isRdContinuous_const T m) hg ha hb, hint] at this
    linarith
  · have := deltaIntegral_pos (hg.sub (isRdContinuous_const T m)) ha hb hab
      (fun t ht ↦ sub_pos.mpr (hgt t ht))
    rw [T.deltaIntegral_sub hg (isRdContinuous_const T m) ha hb, hint] at this
    linarith

/-- **Theorem 6.17** (Jensen's inequality). Let `a < b` in `T`, let `I ⊆ ℝ` be an open interval
(an open convex set), `g` rd-continuous with `g(t) ∈ I` on `[a, b)`, and `F` convex on `I` with
`F ∘ g` rd-continuous. Then `F((∫_a^b g Δt)/(b - a)) ≤ (∫_a^b F(g(t)) Δt)/(b - a)`. -/
theorem jensen {g F : ℝ → ℝ} (hg : T.IsRdContinuous g) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a < b) {I : Set ℝ} (hIo : IsOpen I) (hF : ConvexOn ℝ I F)
    (hgI : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, g t ∈ I) (hFg : T.IsRdContinuous (fun t ↦ F (g t))) :
    F (T.deltaIntegral g a b / (b - a)) ≤ T.deltaIntegral (fun t ↦ F (g t)) a b / (b - a) := by
  set x₀ := T.deltaIntegral g a b / (b - a)
  have hba : 0 < b - a := by linarith
  have hx₀ : x₀ ∈ I := mean_mem hg ha hb hab hF.1 hgI
  obtain ⟨β, hβ⟩ := hF.exists_affine_le_of_isOpen hIo hx₀
  have hlin : T.IsRdContinuous (fun t ↦ F x₀ + β * (g t - x₀)) :=
    (isRdContinuous_const T _).add ((hg.sub (isRdContinuous_const T x₀)).const_mul β)
  have hmono := T.deltaIntegral_mono hlin hFg ha hb hab.le (fun t ht ↦ hβ _ (hgI t ht))
  have hval : T.deltaIntegral (fun t ↦ F x₀ + β * (g t - x₀)) a b = (b - a) * F x₀ := by
    rw [T.deltaIntegral_add (isRdContinuous_const T _)
        ((hg.sub (isRdContinuous_const T x₀)).const_mul β) ha hb,
      T.deltaIntegral_const_mul, T.deltaIntegral_sub hg (isRdContinuous_const T x₀) ha hb,
      T.deltaIntegral_const ha hb, T.deltaIntegral_const ha hb, smul_eq_mul, smul_eq_mul]
    have : T.deltaIntegral g a b = x₀ * (b - a) := by simp only [x₀]; field_simp
    rw [this]
    ring
  rw [hval] at hmono
  rw [le_div_iff₀ hba]
  linarith

/-- **Example 6.19**, on an arbitrary time scale: for `g > 0` on `[a, b)` with `g` and `log ∘ g`
rd-continuous, `(∫_a^b log g(t) Δt)/(b - a) ≤ log((∫_a^b g Δt)/(b - a))`. On `T = ℝ`,
`[a, b] = [0, 1]` this is `∫_0^1 g ≥ exp(∫_0^1 log g)`. -/
theorem jensen_log {g : ℝ → ℝ} (hg : T.IsRdContinuous g) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a < b) (hpos : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, 0 < g t)
    (hlog : T.IsRdContinuous (fun t ↦ Real.log (g t))) :
    T.deltaIntegral (fun t ↦ Real.log (g t)) a b / (b - a) ≤
      Real.log (T.deltaIntegral g a b / (b - a)) := by
  have h := jensen hg ha hb hab isOpen_Ioi strictConcaveOn_log_Ioi.concaveOn.neg hpos hlog.neg
  simp only [Pi.neg_apply] at h
  rw [T.deltaIntegral_neg, neg_div, neg_le_neg_iff] at h
  exact h

/-- Every function is rd-continuous on `T = ℤ`. -/
theorem isRdContinuous_integers (f : ℝ → ℝ) : integers.IsRdContinuous f := by
  refine ⟨fun t ⟨k, hk⟩ _ ↦ ?_, fun t hld ↦ ?_⟩
  · subst hk
    exact continuousWithinAt_integers f k
  · obtain ⟨k, rfl⟩ := hld.mem
    exact absurd hld.rho_eq (ne_of_lt (isLeftScattered_integers k).rho_lt)

/-- **Example 6.20** (arithmetic-geometric mean inequality), from Jensen's inequality on
`T = ℤ`: if `g(1), …, g(N) > 0`, then `(∏ g(t))^{1/N} ≤ (1/N) ∑ g(t)`. -/
theorem amgm_integers {g : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    (hpos : ∀ k ∈ Finset.Ico (1 : ℤ) (N + 1), 0 < g k) :
    (∏ k ∈ Finset.Ico (1 : ℤ) (N + 1), g k) ^ (1 / (N : ℝ)) ≤
      (1 / (N : ℝ)) * ∑ k ∈ Finset.Ico (1 : ℤ) (N + 1), g k := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (((1 : ℤ) : ℝ)) < (((N + 1 : ℤ) : ℝ)) := by push_cast; linarith
  have hposT : ∀ t ∈ (integers : Set ℝ) ∩ Ico (((1 : ℤ) : ℝ)) (((N + 1 : ℤ) : ℝ)), 0 < g t := by
    rintro t ⟨⟨k, rfl⟩, h1, h2⟩
    exact hpos k (Finset.mem_Ico.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩)
  have h := jensen_log (isRdContinuous_integers g) (intCast_mem_integers 1)
    (intCast_mem_integers (N + 1)) h1 hposT (isRdContinuous_integers _)
  rw [integers_deltaIntegral_eq_sum _ (by omega), integers_deltaIntegral_eq_sum _ (by omega)]
    at h
  have hlen : (((N + 1 : ℤ) : ℝ)) - (((1 : ℤ) : ℝ)) = N := by push_cast; ring
  rw [hlen] at h
  have hprod : 0 < ∏ k ∈ Finset.Ico (1 : ℤ) (N + 1), g k := Finset.prod_pos hpos
  have hsum : 0 < (∑ k ∈ Finset.Ico (1 : ℤ) (N + 1), g k) / N :=
    div_pos (Finset.sum_pos hpos ⟨1, by simp; omega⟩) hNr
  rw [← Real.log_prod (fun k hk ↦ (hpos k hk).ne')] at h
  rw [div_mul_eq_mul_div, one_mul, ← Real.exp_log hsum,
    ← Real.exp_log (Real.rpow_pos_of_pos hprod _), Real.log_rpow hprod]
  exact Real.exp_le_exp.mpr (by rw [one_div_mul_eq_div]; exact h)

end TimeScale.Inequalities
