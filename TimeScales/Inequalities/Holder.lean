/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Inequalities.Comparison

/-!
# Hölder's and Minkowski's inequalities (Bohner & Peterson, §6.2)

## Main statements

* `TimeScale.Inequalities.young` (inequality (6.1), Exercise 6.14).
* `TimeScale.Inequalities.holder` (Theorem 6.13): for rd-continuous `f, g` and conjugate
  exponents `p, q`,
  `∫_a^b |f g| Δt ≤ (∫_a^b |f|^p Δt)^{1/p} (∫_a^b |g|^q Δt)^{1/q}`.
* `TimeScale.Inequalities.cauchySchwarz`, `TimeScale.Inequalities.cauchySchwarz_sq`
  (Theorem 6.15).
* `TimeScale.Inequalities.minkowski` (Theorem 6.16).

## Implementation notes

The `Δ`-integral over `[a, b)` is a Bochner integral for the restricted measure
`T.deltaMeasure.restrict (Ico a b)`. An rd-continuous function is bounded on `[a, b] ∩ T`, so it
lies in every `L^p` for this finite measure (`TimeScale.Inequalities.memLp_restrict_Ico`), and
Theorem 6.13 is Mathlib's Hölder inequality `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`
for that measure. Theorem 6.13 is stated for conjugate exponents `p.HolderConjugate q`, which is
the book's `p > 1`, `q = p/(p - 1)` (`Real.HolderConjugate.conjExponent`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeScale.Inequalities

open TimeScale

variable {T : TimeScale}

/-- **Inequality (6.1)** (Exercise 6.14, Young's inequality): for `α, β ≥ 0` and conjugate
exponents `p, q`, `α^{1/p} β^{1/q} ≤ α/p + β/q`. -/
theorem young {α β p q : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpq : p.HolderConjugate q) :
    α ^ (1 / p) * β ^ (1 / q) ≤ α / p + β / q := by
  have h := Real.young_inequality_of_nonneg (Real.rpow_nonneg hα (1 / p))
    (Real.rpow_nonneg hβ (1 / q)) hpq
  rwa [← Real.rpow_mul hα, ← Real.rpow_mul hβ, one_div_mul_cancel hpq.ne_zero,
    one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one, Real.rpow_one] at h

/-- The restriction of `μ_Δ` to `[a, b)` (`a, b ∈ T`) is a finite measure. -/
theorem isFiniteMeasure_restrict_Ico {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    IsFiniteMeasure (T.deltaMeasure.restrict (Ico a b)) :=
  isFiniteMeasure_restrict.mpr (T.deltaMeasure_Ico_lt_top ha hb).ne

/-- An rd-continuous real function lies in every `L^r` of `μ_Δ` restricted to `[a, b)`. -/
theorem memLp_restrict_Ico {f : ℝ → ℝ} (hf : T.IsRdContinuous f) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (r : ENNReal) : MemLp f r (T.deltaMeasure.restrict (Ico a b)) := by
  have := isFiniteMeasure_restrict_Ico ha hb
  obtain ⟨M, -, hM⟩ := hf.exists_norm_le_on_Icc a b
  refine MemLp.of_bound (hf.integrableOn_Ico ha hb).aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure,
    ae_restrict_mem measurableSet_Ico] with t h1 h2
  exact hM t ⟨h1, Ico_subset_Icc_self h2⟩

/-- `x ↦ |f x|^r` is rd-continuous for rd-continuous `f` and `r ≥ 0`. -/
theorem _root_.TimeScale.IsRdContinuous.abs_rpow {f : ℝ → ℝ} (hf : T.IsRdContinuous f) {r : ℝ}
    (hr : 0 ≤ r) :
    T.IsRdContinuous (fun t ↦ |f t| ^ r) :=
  hf.comp_continuous ((Real.continuous_rpow_const hr).comp continuous_abs)

/-- `x ↦ |f x|` is rd-continuous for rd-continuous `f`. -/
theorem _root_.TimeScale.IsRdContinuous.abs {f : ℝ → ℝ} (hf : T.IsRdContinuous f) :
    T.IsRdContinuous (fun t ↦ |f t|) :=
  hf.comp_continuous continuous_abs

/-- `Δ`-integrals of nonnegative rd-continuous functions are nonnegative. -/
theorem deltaIntegral_nonneg {f : ℝ → ℝ} (hf : T.IsRdContinuous f) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≤ b) (h : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, 0 ≤ f t) :
    0 ≤ T.deltaIntegral f a b := by
  have := T.deltaIntegral_mono (isRdContinuous_const T 0) hf ha hb hab h
  rwa [T.deltaIntegral_const ha hb, smul_zero] at this

/-- **Theorem 6.13** (Hölder's inequality). For `a ≤ b` in `T`, rd-continuous `f, g`, and
conjugate exponents `p, q` (`p > 1`, `q = p/(p - 1)`),
`∫_a^b |f(t) g(t)| Δt ≤ (∫_a^b |f(t)|^p Δt)^{1/p} (∫_a^b |g(t)|^q Δt)^{1/q}`. -/
theorem holder {f g : ℝ → ℝ} (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {p q : ℝ} (hpq : p.HolderConjugate q) :
    T.deltaIntegral (fun t ↦ |f t * g t|) a b ≤
      T.deltaIntegral (fun t ↦ |f t| ^ p) a b ^ (1 / p) *
        T.deltaIntegral (fun t ↦ |g t| ^ q) a b ^ (1 / q) := by
  simp only [T.deltaIntegral_of_le _ hab, abs_mul]
  exact integral_mul_le_Lp_mul_Lq_of_nonneg hpq (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (memLp_restrict_Ico hf.abs ha hb _)
    (memLp_restrict_Ico hg.abs ha hb _)

/-- **Theorem 6.15** (Cauchy–Schwarz inequality), squared form:
`(∫_a^b |f(t) g(t)| Δt)² ≤ (∫_a^b f(t)² Δt) (∫_a^b g(t)² Δt)`. -/
theorem cauchySchwarz_sq {f g : ℝ → ℝ} (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) :
    T.deltaIntegral (fun t ↦ |f t * g t|) a b ^ 2 ≤
      T.deltaIntegral (fun t ↦ f t ^ 2) a b * T.deltaIntegral (fun t ↦ g t ^ 2) a b := by
  have h := holder hf hg ha hb hab Real.HolderConjugate.two_two
  have hsq : ∀ u : ℝ → ℝ, (fun t ↦ |u t| ^ (2 : ℝ)) = fun t ↦ u t ^ 2 := fun u ↦ by
    ext t; rw [Real.rpow_two, sq_abs]
  rw [hsq f, hsq g] at h
  have hF := deltaIntegral_nonneg (hf.mul hf |>.congr fun t _ ↦ (sq (f t)).symm) ha hb hab
    (fun t _ ↦ sq_nonneg (f t))
  have hG := deltaIntegral_nonneg (hg.mul hg |>.congr fun t _ ↦ (sq (g t)).symm) ha hb hab
    (fun t _ ↦ sq_nonneg (g t))
  have hL := deltaIntegral_nonneg (hf.mul hg).abs ha hb hab (fun t _ ↦ abs_nonneg (f t * g t))
  calc T.deltaIntegral (fun t ↦ |f t * g t|) a b ^ 2
      ≤ (T.deltaIntegral (fun t ↦ f t ^ 2) a b ^ (1 / 2 : ℝ) *
          T.deltaIntegral (fun t ↦ g t ^ 2) a b ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hF,
        ← Real.rpow_mul hG]
      norm_num

/-- **Theorem 6.15** (Cauchy–Schwarz inequality):
`∫_a^b |f(t) g(t)| Δt ≤ √(∫_a^b f(t)² Δt) √(∫_a^b g(t)² Δt)`. -/
theorem cauchySchwarz {f g : ℝ → ℝ} (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) :
    T.deltaIntegral (fun t ↦ |f t * g t|) a b ≤
      Real.sqrt (T.deltaIntegral (fun t ↦ f t ^ 2) a b) *
        Real.sqrt (T.deltaIntegral (fun t ↦ g t ^ 2) a b) := by
  rw [← Real.sqrt_mul' _ (deltaIntegral_nonneg (hg.mul hg |>.congr fun t _ ↦ (sq (g t)).symm)
    ha hb hab (fun t _ ↦ sq_nonneg (g t)))]
  exact Real.le_sqrt_of_sq_le (cauchySchwarz_sq hf hg ha hb hab)

/-- **Theorem 6.16** (Minkowski's inequality). For `a ≤ b` in `T`, `p > 1`, and rd-continuous
`f, g`,
`(∫_a^b |f + g|^p Δt)^{1/p} ≤ (∫_a^b |f|^p Δt)^{1/p} + (∫_a^b |g|^p Δt)^{1/p}`. -/
theorem minkowski {f g : ℝ → ℝ} (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {p : ℝ} (hp : 1 < p) :
    T.deltaIntegral (fun t ↦ |f t + g t| ^ p) a b ^ (1 / p) ≤
      T.deltaIntegral (fun t ↦ |f t| ^ p) a b ^ (1 / p) +
        T.deltaIntegral (fun t ↦ |g t| ^ p) a b ^ (1 / p) := by
  set q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 ≤ p := hpq.nonneg
  have hp1 : 0 ≤ p - 1 := hpq.sub_one_pos.le
  have hfg : T.IsRdContinuous (fun t ↦ f t + g t) := hf.add hg
  set S := T.deltaIntegral (fun t ↦ |f t + g t| ^ p) a b
  set A := T.deltaIntegral (fun t ↦ |f t| ^ p) a b ^ (1 / p)
  set B := T.deltaIntegral (fun t ↦ |g t| ^ p) a b ^ (1 / p)
  have hS0 : 0 ≤ S := deltaIntegral_nonneg (hfg.abs_rpow hp0) ha hb hab
    (fun t _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  have hA0 : 0 ≤ A := Real.rpow_nonneg (deltaIntegral_nonneg (hf.abs_rpow hp0) ha hb hab
    (fun t _ ↦ Real.rpow_nonneg (abs_nonneg _) p)) _
  have hB0 : 0 ≤ B := Real.rpow_nonneg (deltaIntegral_nonneg (hg.abs_rpow hp0) ha hb hab
    (fun t _ ↦ Real.rpow_nonneg (abs_nonneg _) p)) _
  -- `G = |f + g|^{p - 1}`, with `G^q = |f + g|^p`
  set G : ℝ → ℝ := fun t ↦ |f t + g t| ^ (p - 1)
  have hG : T.IsRdContinuous G := hfg.abs_rpow hp1
  have hGq : (fun t ↦ |G t| ^ q) = fun t ↦ |f t + g t| ^ p := by
    ext t
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
      hpq.sub_one_mul_conj]
  have h1 := holder hf hG ha hb hab hpq
  have h2 := holder hg hG ha hb hab hpq
  rw [hGq] at h1 h2
  -- `|f + g|^p ≤ |f| G + |g| G`
  have hsplit : S ≤ T.deltaIntegral (fun t ↦ |f t * G t|) a b +
      T.deltaIntegral (fun t ↦ |g t * G t|) a b := by
    rw [← T.deltaIntegral_add (hf.mul hG).abs (hg.mul hG).abs ha hb]
    refine T.deltaIntegral_mono (hfg.abs_rpow hp0) ((hf.mul hG).abs.add (hg.mul hG).abs)
      ha hb hab fun t _ ↦ ?_
    have hGt : 0 ≤ G t := Real.rpow_nonneg (abs_nonneg _) _
    rw [abs_mul, abs_mul, abs_of_nonneg hGt, ← add_mul]
    calc |f t + g t| ^ p = |f t + g t| * G t := by
          rw [← Real.rpow_one_add' (abs_nonneg _) (by linarith)]; ring_nf
      _ ≤ (|f t| + |g t|) * G t := by gcongr; exact abs_add_le _ _
  have hmain : S ≤ (A + B) * S ^ (1 / q) := by
    have := add_le_add h1 h2
    linarith
  rcases hS0.eq_or_lt with hS | hS
  · rw [← hS, Real.zero_rpow (one_div_ne_zero hpq.ne_zero)]
    exact add_nonneg hA0 hB0
  · have hSq : 0 < S ^ (1 / q) := Real.rpow_pos_of_pos hS _
    have hsplitS : S = S ^ (1 / p) * S ^ (1 / q) := by
      rw [← Real.rpow_add hS, hpq.one_div_add_one_div, div_one, Real.rpow_one]
    nth_rewrite 1 [hsplitS] at hmain
    exact le_of_mul_le_mul_right hmain hSq

end TimeScale.Inequalities
