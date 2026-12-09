/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Inequalities.Jensen

/-!
# Opial inequalities (Bohner & Peterson, §6.4)

## Main statements

* `TimeScale.Inequalities.hasDeltaDerivAt_sq` (formula (1.1)): `(y²)^Δ = (y + y^σ) y^Δ`.
* `TimeScale.Inequalities.opial_left`, `TimeScale.Inequalities.opial_right`: the two halves of
  the proof of Theorem 6.27, on `[a, u]` and `[u, b]`.
* `TimeScale.Inequalities.opial` (Theorem 6.23, Opial's inequality): if `x(0) = 0`, then
  `∫_0^h |(x + x^σ) x^Δ| Δt ≤ h ∫_0^h |x^Δ|² Δt`.
* `TimeScale.Inequalities.opial_eq_of_linear` (Exercise 6.24): equality for `x(t) = c t`.
* `TimeScale.Inequalities.opialConst`, `TimeScale.Inequalities.exists_opialConst` (the constant
  `α` of (6.6)).
* `TimeScale.Inequalities.opial_general` (Theorem 6.27) and
  `TimeScale.Inequalities.opial_two_point` (Theorem 6.28).
* `TimeScale.Inequalities.hasDeltaDerivAt_pow_succ` (Exercise 1.23) and
  `TimeScale.Inequalities.opial_pow` (Theorem 6.32).
* `TimeScale.Inequalities.opial_weighted` (Theorem 6.29).

## Implementation notes

Functions are real-valued and `x ∈ C¹_rd`: `x^Δ = x'` on `T^κ` with `x'` rd-continuous on `T`.
The book only asks `x` to be differentiable on `[0, h]`, but its proof integrates `|x^Δ|` and
`|x^Δ|²`, which needs `x^Δ ∈ C_rd`. We take the hypotheses on all of `T`, as in the rest of the
library; the inequalities only involve values on `[0, h]`.

The book assumes `0 ∈ T`. The statements here are for any left endpoint `a ∈ T`, with `h = b - a`;
the book's form is the case `a = 0`.

The display (6.6) defining `α` in Theorem 6.27 is lost in the text extract. From the end of the
proof, `α = min {max {u - a, b - u} : u ∈ [a, b] ∩ T}`, which equals
`(b - a)/2 + dist((a + b)/2, T)` using the function `dist(x, T)` introduced just before the
theorem (`TimeScale.Inequalities.opialConst`, `TimeScale.Inequalities.exists_opialConst`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeScale.Inequalities

open TimeScale

variable {T : TimeScale}

/-- **Formula (1.1)**: `(y²)^Δ = (y + y^σ) y^Δ`. -/
theorem hasDeltaDerivAt_sq {y : ℝ → ℝ} {y' t : ℝ} (hy : T.HasDeltaDerivAt y y' t) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ y s ^ 2) ((y t + y (T.σ t)) * y') t := by
  have h := hy.mul hy ht
  simp only [← sq] at h
  convert h using 1
  ring

/-- `x ∈ C¹_rd` gives `x(t) - x(s) = ∫_s^t x' Δτ`. -/
theorem sub_eq_deltaIntegral {x x' : ℝ → ℝ} (hx' : T.IsRdContinuous x')
    (hx : ∀ t ∈ T.kappa, T.HasDeltaDerivAt x (x' t) t) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    x t - x s = T.deltaIntegral x' s t :=
  (T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hx' hx hs ht).symm

/-- `|x(t) - x(s)| ≤ ∫_s^t |x'| Δτ` for `s ≤ t`. -/
theorem abs_sub_le_deltaIntegral {x x' : ℝ → ℝ} (hx' : T.IsRdContinuous x')
    (hx : ∀ t ∈ T.kappa, T.HasDeltaDerivAt x (x' t) t) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T)
    (hst : s ≤ t) :
    |x t - x s| ≤ T.deltaIntegral (fun τ ↦ |x' τ|) s t := by
  rw [sub_eq_deltaIntegral hx' hx hs ht, ← Real.norm_eq_abs]
  exact T.norm_deltaIntegral_le_deltaIntegral_norm hst

/-- `(∫_a^b |f| Δt)² ≤ (b - a) ∫_a^b f² Δt` (Theorem 6.15 with `g = 1`). -/
theorem deltaIntegral_abs_sq_le {f : ℝ → ℝ} (hf : T.IsRdContinuous f) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≤ b) :
    T.deltaIntegral (fun t ↦ |f t|) a b ^ 2 ≤ (b - a) * T.deltaIntegral (fun t ↦ f t ^ 2) a b := by
  have h := cauchySchwarz_sq hf (isRdContinuous_const T 1) ha hb hab
  simp only [mul_one, one_pow] at h
  rw [T.deltaIntegral_const ha hb, smul_eq_mul, mul_one] at h
  linarith

/-- The left half of the proof of Theorem 6.27: for `a ≤ u` in `T`,
`∫_a^u |(x + x^σ) x^Δ| ≤ (u - a) ∫_a^u |x^Δ|² + 2 |x(a)| ∫_a^u |x^Δ|`. -/
theorem opial_left {x x' : ℝ → ℝ} (hx' : T.IsRdContinuous x')
    (hx : ∀ t ∈ T.kappa, T.HasDeltaDerivAt x (x' t) t) {a u : ℝ} (ha : a ∈ T) (hu : u ∈ T)
    (hau : a ≤ u) :
    T.deltaIntegral (fun t ↦ |(x t + x (T.σ t)) * x' t|) a u ≤
      (u - a) * T.deltaIntegral (fun t ↦ x' t ^ 2) a u +
        2 * |x a| * T.deltaIntegral (fun t ↦ |x' t|) a u := by
  have hxc : ContinuousOn x (T : Set ℝ) := T.continuousOn_of_hasDeltaDerivAt hx
  have hxrd : T.IsRdContinuous x := IsRdContinuous.of_continuousOn hxc
  set c := |x a|
  let Y : ℝ → ℝ := fun t ↦ T.deltaIntegral (fun τ ↦ |x' τ|) a t
  have hY : ∀ t ∈ T, T.HasDeltaDerivAt Y |x' t| t :=
    fun t ht ↦ T.hasDeltaDerivAt_deltaIntegral hx'.abs ha ht
  have hYc : ContinuousOn Y (T : Set ℝ) := fun t ht ↦ (hY t ht).continuousWithinAt ht
  have hYrd : T.IsRdContinuous Y := IsRdContinuous.of_continuousOn hYc
  -- `G = Y² + 2 c Y` has derivative `(Y + Y^σ + 2c) |x'|`
  let G' : ℝ → ℝ := fun t ↦ (Y t + Y (T.σ t) + 2 * c) * |x' t|
  have hG : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (fun s ↦ Y s ^ 2 + 2 * c * Y s) (G' t) t := by
    intro t ht
    convert (hasDeltaDerivAt_sq (hY t ht.1) ht.1).add ((hY t ht.1).const_mul (2 * c)) using 1
    simp only [G']
    ring
  have hG'rd : T.IsRdContinuous G' :=
    ((hYrd.add hYrd.sigmaComp).add (isRdContinuous_const T _)).mul hx'.abs
  have hL : T.IsRdContinuous (fun t ↦ |(x t + x (T.σ t)) * x' t|) :=
    ((hxrd.add hxrd.sigmaComp).mul hx').abs
  have hle : T.deltaIntegral (fun t ↦ |(x t + x (T.σ t)) * x' t|) a u ≤ T.deltaIntegral G' a u := by
    refine T.deltaIntegral_mono hL hG'rd ha hu hau fun t ⟨htT, hat, htu⟩ ↦ ?_
    have hσT := T.sigma_mem htT
    have hσu : T.σ t ≤ u := T.sigma_le_of_lt hu htu
    have h1 : |x t| ≤ Y t + c := by
      have := abs_sub_le_deltaIntegral hx' hx ha htT hat
      have := abs_sub_abs_le_abs_sub (x t) (x a)
      linarith
    have h2 : |x (T.σ t)| ≤ Y (T.σ t) + c := by
      have := abs_sub_le_deltaIntegral hx' hx ha hσT (hat.trans (T.le_sigma t))
      have := abs_sub_abs_le_abs_sub (x (T.σ t)) (x a)
      linarith
    rw [abs_mul]
    simp only [G']
    gcongr
    calc |x t + x (T.σ t)| ≤ |x t| + |x (T.σ t)| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hGval := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hG'rd hG ha hu
  have hYa : Y a = 0 := T.deltaIntegral_self _ a
  rw [hYa] at hGval
  have hcs := deltaIntegral_abs_sq_le hx' ha hu hau
  have hY0 : 0 ≤ Y u := deltaIntegral_nonneg hx'.abs ha hu hau (fun t _ ↦ abs_nonneg _)
  change T.deltaIntegral (fun t ↦ |x' t|) a u ^ 2 ≤ _ at hcs
  change _ ≤ _ * _ + 2 * c * Y u
  nlinarith

/-- The right half of the proof of Theorem 6.27: for `u ≤ b` in `T`,
`∫_u^b |(x + x^σ) x^Δ| ≤ (b - u) ∫_u^b |x^Δ|² + 2 |x(b)| ∫_u^b |x^Δ|`. -/
theorem opial_right {x x' : ℝ → ℝ} (hx' : T.IsRdContinuous x')
    (hx : ∀ t ∈ T.kappa, T.HasDeltaDerivAt x (x' t) t) {u b : ℝ} (hu : u ∈ T) (hb : b ∈ T)
    (hub : u ≤ b) :
    T.deltaIntegral (fun t ↦ |(x t + x (T.σ t)) * x' t|) u b ≤
      (b - u) * T.deltaIntegral (fun t ↦ x' t ^ 2) u b +
        2 * |x b| * T.deltaIntegral (fun t ↦ |x' t|) u b := by
  have hxc : ContinuousOn x (T : Set ℝ) := T.continuousOn_of_hasDeltaDerivAt hx
  have hxrd : T.IsRdContinuous x := IsRdContinuous.of_continuousOn hxc
  set c := |x b|
  -- `Z(t) = ∫_t^b |x'|`, `Z^Δ = -|x'|`
  let Z : ℝ → ℝ := fun t ↦ T.deltaIntegral (fun τ ↦ |x' τ|) t b
  have hZ : ∀ t ∈ T, T.HasDeltaDerivAt Z (-|x' t|) t := by
    intro t ht
    have h := (T.hasDeltaDerivAt_deltaIntegral hx'.abs hb ht).neg
    have hZeq : Z = fun s ↦ -T.deltaIntegral (fun τ ↦ |x' τ|) b s := by
      funext s
      exact T.deltaIntegral_symm _ b s
    rw [hZeq]
    exact h
  have hZc : ContinuousOn Z (T : Set ℝ) := fun t ht ↦ (hZ t ht).continuousWithinAt ht
  have hZrd : T.IsRdContinuous Z := IsRdContinuous.of_continuousOn hZc
  let G' : ℝ → ℝ := fun t ↦ -((Z t + Z (T.σ t) + 2 * c) * |x' t|)
  have hG : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (fun s ↦ Z s ^ 2 + 2 * c * Z s) (G' t) t := by
    intro t ht
    convert (hasDeltaDerivAt_sq (hZ t ht.1) ht.1).add ((hZ t ht.1).const_mul (2 * c)) using 1
    simp only [G']
    ring
  have hG'rd : T.IsRdContinuous G' :=
    (((hZrd.add hZrd.sigmaComp).add (isRdContinuous_const T _)).mul hx'.abs).neg
  have hL : T.IsRdContinuous (fun t ↦ |(x t + x (T.σ t)) * x' t|) :=
    ((hxrd.add hxrd.sigmaComp).mul hx').abs
  have hle : T.deltaIntegral (fun t ↦ |(x t + x (T.σ t)) * x' t|) u b ≤
      T.deltaIntegral (fun t ↦ -G' t) u b := by
    refine T.deltaIntegral_mono hL hG'rd.neg hu hb hub fun t ⟨htT, hut, htb⟩ ↦ ?_
    have hσT := T.sigma_mem htT
    have hσb : T.σ t ≤ b := T.sigma_le_of_lt hb htb
    have h1 : |x t| ≤ Z t + c := by
      have := abs_sub_le_deltaIntegral hx' hx htT hb htb.le
      have := abs_sub_abs_le_abs_sub (x t) (x b)
      rw [abs_sub_comm] at this
      linarith
    have h2 : |x (T.σ t)| ≤ Z (T.σ t) + c := by
      have := abs_sub_le_deltaIntegral hx' hx hσT hb hσb
      have := abs_sub_abs_le_abs_sub (x (T.σ t)) (x b)
      rw [abs_sub_comm] at this
      linarith
    rw [abs_mul]
    simp only [G', neg_neg]
    gcongr
    calc |x t + x (T.σ t)| ≤ |x t| + |x (T.σ t)| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hGval := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hG'rd hG hu hb
  have hZb : Z b = 0 := T.deltaIntegral_self _ b
  rw [hZb] at hGval
  have hneg := T.deltaIntegral_neg G' u b
  have hcs := deltaIntegral_abs_sq_le hx' hu hb hub
  have hZ0 : 0 ≤ Z u := deltaIntegral_nonneg hx'.abs hu hb hub (fun t _ ↦ abs_nonneg _)
  change T.deltaIntegral (fun t ↦ |x' t|) u b ^ 2 ≤ _ at hcs
  change _ ≤ _ * _ + 2 * c * Z u
  nlinarith

/-- **Theorem 6.23** (Opial's inequality). If `x ∈ C¹_rd` and `x(a) = 0`, then
`∫_a^b |(x + x^σ) x^Δ| Δt ≤ (b - a) ∫_a^b |x^Δ|² Δt` (the book: `a = 0`, `b = h`). -/
theorem opial {x x' : ℝ → ℝ} (hx' : T.IsRdContinuous x')
    (hx : ∀ t ∈ T.kappa, T.HasDeltaDerivAt x (x' t) t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (hxa : x a = 0) :
    T.deltaIntegral (fun t ↦ |(x t + x (T.σ t)) * x' t|) a b ≤
      (b - a) * T.deltaIntegral (fun t ↦ x' t ^ 2) a b := by
  simpa [hxa] using opial_left hx' hx ha hb hab

/-- `∫_a^b (t + σ(t)) Δt = b² - a²` (formula (1.1) for `y(t) = t`). -/
theorem deltaIntegral_add_sigma {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.deltaIntegral (fun t ↦ t + T.σ t) a b = b ^ 2 - a ^ 2 := by
  have h := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt ((isRdContinuous_id T).add
    (isRdContinuous_sigma T)) (fun t ht ↦ by
      simpa using hasDeltaDerivAt_sq (T.hasDeltaDerivAt_id t) ht.1) ha hb
  simpa using h

/-- **Exercise 6.24**: Opial's inequality is an equality for `x(t) = c (t - a)`. -/
theorem opial_eq_of_linear (c : ℝ) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) :
    T.deltaIntegral (fun t ↦ |((c * (t - a)) + c * (T.σ t - a)) * c|) a b =
      (b - a) * T.deltaIntegral (fun _ ↦ c ^ 2) a b := by
  rw [T.deltaIntegral_const ha hb, smul_eq_mul]
  have hnn : ∀ t ∈ (T : Set ℝ) ∩ Ico a b,
      |((c * (t - a)) + c * (T.σ t - a)) * c| = c ^ 2 * (t + T.σ t) - 2 * a * c ^ 2 := by
    intro t ⟨_, hat, _⟩
    have : 0 ≤ (t - a) + (T.σ t - a) := by linarith [T.le_sigma t]
    rw [show ((c * (t - a)) + c * (T.σ t - a)) * c = c ^ 2 * ((t - a) + (T.σ t - a)) by ring,
      abs_of_nonneg (mul_nonneg (sq_nonneg c) this)]
    ring
  have hcongr := T.deltaIntegral_congr_Ico (a := a) (b := b) (fun t ht ↦ hnn t (by
    rwa [min_eq_left hab, max_eq_right hab] at ht))
  rw [hcongr, T.deltaIntegral_sub (((isRdContinuous_id T).add (isRdContinuous_sigma T)).const_mul _)
    (isRdContinuous_const T _) ha hb, T.deltaIntegral_const_mul, deltaIntegral_add_sigma ha hb,
    T.deltaIntegral_const ha hb, smul_eq_mul]
  ring


/-- The constant `α` of (6.6): `(b - a)/2 + dist((a + b)/2, T)`. -/
noncomputable def opialConst (T : TimeScale) (a b : ℝ) : ℝ :=
  (b - a) / 2 + Metric.infDist ((a + b) / 2) (T : Set ℝ)

/-- `α ≤ max {u - a, b - u}` for every `u ∈ T`. -/
theorem opialConst_le {a b u : ℝ} (hu : u ∈ T) : opialConst T a b ≤ max (u - a) (b - u) := by
  have h := Metric.infDist_le_dist_of_mem (x := (a + b) / 2) hu
  rw [Real.dist_eq] at h
  unfold opialConst
  rcases le_total u ((a + b) / 2) with h' | h'
  · rw [abs_of_nonneg (by linarith)] at h
    exact le_max_of_le_right (by linarith)
  · rw [abs_of_nonpos (by linarith)] at h
    exact le_max_of_le_left (by linarith)

/-- The minimum in (6.6) is attained: `α = min {max {u - a, b - u} : u ∈ [a, b] ∩ T}`. -/
theorem exists_opialConst {a b : ℝ} (ha : a ∈ T) (hab : a ≤ b) :
    ∃ u ∈ T, a ≤ u ∧ u ≤ b ∧ max (u - a) (b - u) = opialConst T a b := by
  obtain ⟨u, hu, hd⟩ := T.isClosed.exists_infDist_eq_dist ⟨a, ha⟩ ((a + b) / 2)
  have hle := Metric.infDist_le_dist_of_mem (x := (a + b) / 2) ha
  rw [hd, Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (a := (a + b) / 2 - a) (by linarith)] at hle
  have hu' := abs_le.mp hle
  refine ⟨u, hu, by linarith, by linarith, ?_⟩
  unfold opialConst
  rw [hd, Real.dist_eq]
  rcases le_total u ((a + b) / 2) with h' | h'
  · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring

/-- **Theorem 6.27.** For `x ∈ C¹_rd` and `a ≤ b` in `T`,
`∫_a^b |(x + x^σ) x^Δ| Δt ≤ α ∫_a^b |x^Δ|² Δt + 2β ∫_a^b |x^Δ| Δt`, where `α` is the constant
(6.6) and `β = max {|x(a)|, |x(b)|}`. -/
theorem opial_general {x x' : ℝ → ℝ} (hx' : T.IsRdContinuous x')
    (hx : ∀ t ∈ T.kappa, T.HasDeltaDerivAt x (x' t) t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) :
    T.deltaIntegral (fun t ↦ |(x t + x (T.σ t)) * x' t|) a b ≤
      opialConst T a b * T.deltaIntegral (fun t ↦ x' t ^ 2) a b +
        2 * max |x a| |x b| * T.deltaIntegral (fun t ↦ |x' t|) a b := by
  obtain ⟨u, hu, hau, hub, hα⟩ := exists_opialConst ha hab
  have hxrd : T.IsRdContinuous x :=
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt hx)
  have hL : T.IsRdContinuous (fun t ↦ |(x t + x (T.σ t)) * x' t|) :=
    ((hxrd.add hxrd.sigmaComp).mul hx').abs
  have hsq : T.IsRdContinuous (fun t ↦ x' t ^ 2) := hx'.mul hx' |>.congr fun t _ ↦ (sq _).symm
  rw [← T.deltaIntegral_add_adjacent hL ha hu hb, ← T.deltaIntegral_add_adjacent hsq ha hu hb,
    ← T.deltaIntegral_add_adjacent hx'.abs ha hu hb]
  have h1 := opial_left hx' hx ha hu hau
  have h2 := opial_right hx' hx hu hb hub
  have I1 := deltaIntegral_nonneg hsq ha hu hau (fun t _ ↦ sq_nonneg (x' t))
  have I2 := deltaIntegral_nonneg hsq hu hb hub (fun t _ ↦ sq_nonneg (x' t))
  have J1 := deltaIntegral_nonneg hx'.abs ha hu hau (fun t _ ↦ abs_nonneg (x' t))
  have J2 := deltaIntegral_nonneg hx'.abs hu hb hub (fun t _ ↦ abs_nonneg (x' t))
  have hα1 : u - a ≤ opialConst T a b := hα ▸ le_max_left _ _
  have hα2 : b - u ≤ opialConst T a b := hα ▸ le_max_right _ _
  have hβ1 : |x a| ≤ max |x a| |x b| := le_max_left _ _
  have hβ2 : |x b| ≤ max |x a| |x b| := le_max_right _ _
  have := mul_le_mul_of_nonneg_right hα1 I1
  have := mul_le_mul_of_nonneg_right hα2 I2
  have := mul_le_mul_of_nonneg_right hβ1 J1
  have := mul_le_mul_of_nonneg_right hβ2 J2
  nlinarith

/-- **Theorem 6.28.** If `x ∈ C¹_rd` and `x(a) = x(b) = 0`, then
`∫_a^b |(x + x^σ) x^Δ| Δt ≤ α ∫_a^b |x^Δ|² Δt` with `α` as in (6.6). -/
theorem opial_two_point {x x' : ℝ → ℝ} (hx' : T.IsRdContinuous x')
    (hx : ∀ t ∈ T.kappa, T.HasDeltaDerivAt x (x' t) t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (hxa : x a = 0) (hxb : x b = 0) :
    T.deltaIntegral (fun t ↦ |(x t + x (T.σ t)) * x' t|) a b ≤
      opialConst T a b * T.deltaIntegral (fun t ↦ x' t ^ 2) a b := by
  simpa [hxa, hxb] using opial_general hx' hx ha hb hab

/-- **Exercise 1.23**: `(y^{l+1})^Δ = (∑_{k=0}^{l} y^k (y^σ)^{l-k}) y^Δ`. -/
theorem hasDeltaDerivAt_pow_succ {y : ℝ → ℝ} {y' t : ℝ} (hy : T.HasDeltaDerivAt y y' t)
    (ht : t ∈ T) (l : ℕ) :
    T.HasDeltaDerivAt (fun s ↦ y s ^ (l + 1))
      ((∑ k ∈ Finset.range (l + 1), y t ^ k * y (T.σ t) ^ (l - k)) * y') t := by
  induction l with
  | zero => simpa using hy
  | succ l ih =>
    have h := ih.mul hy ht
    simp only [← pow_succ] at h
    convert h using 1
    rw [Finset.sum_range_succ' _ (l + 1)]
    simp only [Nat.add_sub_add_right, pow_zero, one_mul, Nat.sub_zero]
    rw [add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring


/-- Natural powers of an rd-continuous real function are rd-continuous. -/
theorem _root_.TimeScale.IsRdContinuous.pow {f : ℝ → ℝ} (hf : T.IsRdContinuous f) (n : ℕ) :
    T.IsRdContinuous (fun t ↦ f t ^ n) :=
  hf.comp_continuous (continuous_pow n)

/-- A finite sum of rd-continuous functions is rd-continuous. -/
theorem isRdContinuous_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, T.IsRdContinuous (f i)) :
    T.IsRdContinuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRdContinuous_const T (0 : ℝ)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `(∫_a^b |f| Δt)^{l+1} ≤ (b - a)^l ∫_a^b |f|^{l+1} Δt` (Theorem 6.13 with `f = 1`,
`p = (l + 1)/l`, `q = l + 1`). -/
theorem deltaIntegral_abs_pow_le {f : ℝ → ℝ} (hf : T.IsRdContinuous f) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≤ b) {l : ℕ} (hl : 1 ≤ l) :
    T.deltaIntegral (fun t ↦ |f t|) a b ^ (l + 1) ≤
      (b - a) ^ l * T.deltaIntegral (fun t ↦ |f t| ^ (l + 1)) a b := by
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set q : ℝ := (l : ℝ) + 1
  have hq : 1 < q := by simp only [q]; linarith
  have hpq := (Real.HolderConjugate.conjExponent hq).symm
  set P := Real.conjExponent q
  have h := holder (isRdContinuous_const T 1) hf ha hb hab hpq
  simp only [one_mul, abs_one, Real.one_rpow] at h
  rw [T.deltaIntegral_const ha hb, smul_eq_mul, mul_one] at h
  have hqpow : (fun t ↦ |f t| ^ q) = fun t ↦ |f t| ^ (l + 1) := by
    ext t
    rw [show q = ((l + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  rw [hqpow] at h
  have hI : 0 ≤ T.deltaIntegral (fun t ↦ |f t| ^ (l + 1)) a b :=
    deltaIntegral_nonneg (hf.abs.pow (l + 1)) ha hb hab (fun t _ ↦ by positivity)
  have hJ : 0 ≤ T.deltaIntegral (fun t ↦ |f t|) a b :=
    deltaIntegral_nonneg hf.abs ha hb hab (fun t _ ↦ abs_nonneg _)
  have hba : 0 ≤ b - a := by linarith
  have h2 := pow_le_pow_left₀ hJ h (l + 1)
  refine h2.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hba,
    ← Real.rpow_mul hI]
  have e1 : 1 / P * ((l + 1 : ℕ) : ℝ) = l := by
    simp only [P, Real.conjExponent, q]
    push_cast
    field_simp
    ring
  have e2 : 1 / q * ((l + 1 : ℕ) : ℝ) = 1 := by
    simp only [q]; push_cast; field_simp
  rw [e1, e2, Real.rpow_one, Real.rpow_natCast]

/-- **Theorem 6.32.** Let `l ≥ 1`. If `x ∈ C¹_rd` and `x(a) = 0`, then
`∫_a^b |(∑_{k=0}^{l} x^k (x^σ)^{l-k}) x^Δ| Δt ≤ (b - a)^l ∫_a^b |x^Δ|^{l+1} Δt`. -/
theorem opial_pow {x x' : ℝ → ℝ} (hx' : T.IsRdContinuous x')
    (hx : ∀ t ∈ T.kappa, T.HasDeltaDerivAt x (x' t) t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (hxa : x a = 0) {l : ℕ} (hl : 1 ≤ l) :
    T.deltaIntegral
        (fun t ↦ |(∑ k ∈ Finset.range (l + 1), x t ^ k * x (T.σ t) ^ (l - k)) * x' t|) a b ≤
      (b - a) ^ l * T.deltaIntegral (fun t ↦ |x' t| ^ (l + 1)) a b := by
  have hxrd : T.IsRdContinuous x :=
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt hx)
  let Y : ℝ → ℝ := fun t ↦ T.deltaIntegral (fun τ ↦ |x' τ|) a t
  have hY : ∀ t ∈ T, T.HasDeltaDerivAt Y |x' t| t :=
    fun t ht ↦ T.hasDeltaDerivAt_deltaIntegral hx'.abs ha ht
  have hYrd : T.IsRdContinuous Y :=
    IsRdContinuous.of_continuousOn fun t ht ↦ (hY t ht).continuousWithinAt ht
  let G' : ℝ → ℝ := fun t ↦
    (∑ k ∈ Finset.range (l + 1), Y t ^ k * Y (T.σ t) ^ (l - k)) * |x' t|
  have hG'rd : T.IsRdContinuous G' :=
    (isRdContinuous_finset_sum _ fun k _ ↦ (hYrd.pow k).mul (hYrd.sigmaComp.pow (l - k))).mul
      hx'.abs
  have hL : T.IsRdContinuous
      (fun t ↦ |(∑ k ∈ Finset.range (l + 1), x t ^ k * x (T.σ t) ^ (l - k)) * x' t|) :=
    ((isRdContinuous_finset_sum _ fun k _ ↦ (hxrd.pow k).mul (hxrd.sigmaComp.pow (l - k))).mul
      hx').abs
  have hle : T.deltaIntegral
      (fun t ↦ |(∑ k ∈ Finset.range (l + 1), x t ^ k * x (T.σ t) ^ (l - k)) * x' t|) a b ≤
      T.deltaIntegral G' a b := by
    refine T.deltaIntegral_mono hL hG'rd ha hb hab fun t ⟨htT, hat, htb⟩ ↦ ?_
    have h1 : |x t| ≤ Y t := by
      simpa [hxa] using abs_sub_le_deltaIntegral hx' hx ha htT hat
    have h2 : |x (T.σ t)| ≤ Y (T.σ t) := by
      simpa [hxa] using abs_sub_le_deltaIntegral hx' hx ha (T.sigma_mem htT)
        (hat.trans (T.le_sigma t))
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_pow, abs_pow]
    have h0 : 0 ≤ Y t := (abs_nonneg _).trans h1
    gcongr
  have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hG'rd
    (fun t ht ↦ hasDeltaDerivAt_pow_succ (hY t ht.1) ht.1 l) ha hb
  have hYa : Y a = 0 := T.deltaIntegral_self _ a
  simp only [hYa, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero] at hftc
  rw [hftc] at hle
  exact hle.trans (deltaIntegral_abs_pow_le hx' ha hb hab hl)


/-- **Theorem 6.29** (weighted Opial inequality). Let `p, q` be rd-continuous and positive on
`[a, b]`, with `1/p` rd-continuous and `q` nonincreasing on `[a, b] ∩ T`. If `x ∈ C¹_rd` and
`x(a) = 0`, then
`∫_a^b q^σ |(x + x^σ) x^Δ| Δt ≤ (∫_a^b 1/p Δt) (∫_a^b p q^σ |x^Δ|² Δt)`. -/
theorem opial_weighted {x x' p q : ℝ → ℝ} (hx' : T.IsRdContinuous x')
    (hx : ∀ t ∈ T.kappa, T.HasDeltaDerivAt x (x' t) t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (hxa : x a = 0) (hp : T.IsRdContinuous p)
    (hpinv : T.IsRdContinuous (fun t ↦ (p t)⁻¹))
    (hq : T.IsRdContinuous q) (hppos : ∀ t ∈ (T : Set ℝ) ∩ Icc a b, 0 < p t)
    (hqpos : ∀ t ∈ (T : Set ℝ) ∩ Icc a b, 0 < q t)
    (hqanti : AntitoneOn q ((T : Set ℝ) ∩ Icc a b)) :
    T.deltaIntegral (fun t ↦ q (T.σ t) * |(x t + x (T.σ t)) * x' t|) a b ≤
      T.deltaIntegral (fun t ↦ (p t)⁻¹) a b *
        T.deltaIntegral (fun t ↦ p t * q (T.σ t) * x' t ^ 2) a b := by
  have hxrd : T.IsRdContinuous x :=
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt hx)
  have hσI : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, T.σ t ∈ (T : Set ℝ) ∩ Icc a b :=
    fun t ht ↦ ⟨T.sigma_mem ht.1, ht.2.1.trans (T.le_sigma t), T.sigma_le_of_lt hb ht.2.2⟩
  -- `w = √(q^σ) |x'|` and `Y(t) = ∫_a^t w`
  set w : ℝ → ℝ := fun t ↦ Real.sqrt (q (T.σ t)) * |x' t|
  have hwrd : T.IsRdContinuous w :=
    (hq.sigmaComp.comp_continuous Real.continuous_sqrt).mul hx'.abs
  let Y : ℝ → ℝ := fun t ↦ T.deltaIntegral w a t
  have hY : ∀ t ∈ T, T.HasDeltaDerivAt Y (w t) t :=
    fun t ht ↦ T.hasDeltaDerivAt_deltaIntegral hwrd ha ht
  have hYrd : T.IsRdContinuous Y :=
    IsRdContinuous.of_continuousOn fun t ht ↦ (hY t ht).continuousWithinAt ht
  -- `√(q(t)) |x(t)| ≤ Y(t)` on `[a, b]`
  have hbound : ∀ t ∈ (T : Set ℝ) ∩ Icc a b, Real.sqrt (q t) * |x t| ≤ Y t := by
    intro t ⟨htT, hat, htb⟩
    have h1 := abs_sub_le_deltaIntegral hx' hx ha htT hat
    rw [hxa, sub_zero] at h1
    have hsq0 : 0 ≤ Real.sqrt (q t) := Real.sqrt_nonneg _
    calc Real.sqrt (q t) * |x t| ≤ Real.sqrt (q t) * T.deltaIntegral (fun τ ↦ |x' τ|) a t :=
          mul_le_mul_of_nonneg_left h1 hsq0
      _ = T.deltaIntegral (fun τ ↦ Real.sqrt (q t) * |x' τ|) a t :=
          (T.deltaIntegral_const_mul _ _ a t).symm
      _ ≤ Y t := by
          refine T.deltaIntegral_mono (hx'.abs.const_mul _) hwrd ha htT hat
            fun τ ⟨hτT, haτ, hτt⟩ ↦ ?_
          have hστ : T.σ τ ∈ (T : Set ℝ) ∩ Icc a b :=
            ⟨T.sigma_mem hτT, haτ.trans (T.le_sigma τ), (T.sigma_le_of_lt htT hτt).trans htb⟩
          have hle : q t ≤ q (T.σ τ) :=
            hqanti hστ ⟨htT, hat, htb⟩ (T.sigma_le_of_lt htT hτt)
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (abs_nonneg _)
  -- pointwise bound `q^σ |(x + x^σ) x'| ≤ (Y + Y^σ) w`
  have hL : T.IsRdContinuous (fun t ↦ q (T.σ t) * |(x t + x (T.σ t)) * x' t|) :=
    hq.sigmaComp.mul ((hxrd.add hxrd.sigmaComp).mul hx').abs
  have hG'rd : T.IsRdContinuous (fun t ↦ (Y t + Y (T.σ t)) * w t) :=
    (hYrd.add hYrd.sigmaComp).mul hwrd
  have hle : T.deltaIntegral (fun t ↦ q (T.σ t) * |(x t + x (T.σ t)) * x' t|) a b ≤
      T.deltaIntegral (fun t ↦ (Y t + Y (T.σ t)) * w t) a b := by
    refine T.deltaIntegral_mono hL hG'rd ha hb hab fun t ht ↦ ?_
    have htI : t ∈ (T : Set ℝ) ∩ Icc a b := ⟨ht.1, ht.2.1, ht.2.2.le⟩
    have hqt := hqpos t htI
    have hqσ := hqpos _ (hσI t ht)
    have hqle : q (T.σ t) ≤ q t := hqanti htI (hσI t ht) (T.le_sigma t)
    have h1 := hbound t htI
    have h2 := hbound _ (hσI t ht)
    set r := Real.sqrt (q t)
    set rσ := Real.sqrt (q (T.σ t))
    have hr : 0 < r := Real.sqrt_pos.mpr hqt
    have hrσ : 0 < rσ := Real.sqrt_pos.mpr hqσ
    have hr2 : r ^ 2 = q t := Real.sq_sqrt hqt.le
    have hrσ2 : rσ ^ 2 = q (T.σ t) := Real.sq_sqrt hqσ.le
    have hrr : rσ ≤ r := Real.sqrt_le_sqrt hqle
    -- `q^σ |x| ≤ rσ Y` and `q^σ |x^σ| = rσ (rσ |x^σ|) ≤ rσ Y^σ`
    have e1 : q (T.σ t) * |x t| ≤ rσ * Y t := by
      have : q (T.σ t) * |x t| = rσ * (rσ / r) * (r * |x t|) := by
        rw [← hrσ2]; field_simp
      rw [this]
      have hfrac : rσ / r ≤ 1 := (div_le_one hr).mpr hrr
      have hx0 : 0 ≤ r * |x t| := by positivity
      calc rσ * (rσ / r) * (r * |x t|) ≤ rσ * 1 * (r * |x t|) := by gcongr
        _ ≤ rσ * Y t := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 hrσ.le
    have e2 : q (T.σ t) * |x (T.σ t)| ≤ rσ * Y (T.σ t) := by
      rw [← hrσ2, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 hrσ.le
    rw [abs_mul]
    calc q (T.σ t) * (|x t + x (T.σ t)| * |x' t|)
        ≤ q (T.σ t) * ((|x t| + |x (T.σ t)|) * |x' t|) := by
          gcongr; exact abs_add_le _ _
      _ = (q (T.σ t) * |x t| + q (T.σ t) * |x (T.σ t)|) * |x' t| := by ring
      _ ≤ (rσ * Y t + rσ * Y (T.σ t)) * |x' t| := by gcongr
      _ = (Y t + Y (T.σ t)) * w t := by simp only [w, rσ]; ring
  have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hG'rd
    (fun t ht ↦ hasDeltaDerivAt_sq (hY t ht.1) ht.1) ha hb
  have hYa : Y a = 0 := T.deltaIntegral_self _ a
  rw [hYa] at hftc
  -- Cauchy–Schwarz: `Y(b)² ≤ (∫ 1/p)(∫ p q^σ x'²)`
  have hu : T.IsRdContinuous (fun t ↦ Real.sqrt ((p t)⁻¹)) :=
    hpinv.comp_continuous Real.continuous_sqrt
  have hv : T.IsRdContinuous (fun t ↦ Real.sqrt (p t) * w t) :=
    (hp.comp_continuous Real.continuous_sqrt).mul hwrd
  have hcs := cauchySchwarz_sq hu hv ha hb hab
  have hY_eq : Y b = T.deltaIntegral (fun t ↦ |Real.sqrt ((p t)⁻¹) * (Real.sqrt (p t) * w t)|)
      a b := by
    refine T.deltaIntegral_congr_Ico fun t ht ↦ ?_
    rw [min_eq_left hab, max_eq_right hab] at ht
    have hpt := hppos t ⟨ht.1, ht.2.1, ht.2.2.le⟩
    rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr hpt.le), inv_mul_cancel₀ hpt.ne',
      Real.sqrt_one, one_mul, abs_of_nonneg (by positivity)]
  have hU : T.deltaIntegral (fun t ↦ Real.sqrt ((p t)⁻¹) ^ 2) a b =
      T.deltaIntegral (fun t ↦ (p t)⁻¹) a b := by
    refine T.deltaIntegral_congr_Ico fun t ht ↦ ?_
    rw [min_eq_left hab, max_eq_right hab] at ht
    exact Real.sq_sqrt (inv_nonneg.mpr (hppos t ⟨ht.1, ht.2.1, ht.2.2.le⟩).le)
  have hV : T.deltaIntegral (fun t ↦ (Real.sqrt (p t) * w t) ^ 2) a b =
      T.deltaIntegral (fun t ↦ p t * q (T.σ t) * x' t ^ 2) a b := by
    refine T.deltaIntegral_congr_Ico fun t ht ↦ ?_
    rw [min_eq_left hab, max_eq_right hab] at ht
    have hpt := hppos t ⟨ht.1, ht.2.1, ht.2.2.le⟩
    have hqσ := hqpos _ (hσI t ht)
    simp only [w]
    rw [mul_pow, mul_pow, Real.sq_sqrt hpt.le, Real.sq_sqrt hqσ.le, sq_abs]
    ring
  rw [← hY_eq, hU, hV] at hcs
  have : T.deltaIntegral (fun t ↦ (Y t + Y (T.σ t)) * w t) a b = Y b ^ 2 := by
    rw [hftc]; ring
  linarith

end TimeScale.Inequalities
