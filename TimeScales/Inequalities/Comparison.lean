/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.LinearEquations
public import TimeScales.SelfAdjoint.Oscillation

/-!
# Comparison theorems, Bernoulli and Bihari inequalities (Bohner & Peterson, §6.1)

This file formalizes Section 6.1 of Bohner & Peterson, *Dynamic Equations on Time Scales*,
apart from Gronwall's inequality itself (Theorem 6.4) and Corollary 6.7, which are
`TimeScale.gronwall` and `TimeScale.gronwall_const` in `TimeScales/LinearEquations.lean`.

## Main statements

* `TimeScale.Inequalities.comparison` (Theorem 6.1): `y^Δ ≤ p y + f` with `p ∈ ℛ⁺` implies
  `y(t) ≤ y(t₀) e_p(t, t₀) + ∫_{t₀}^t e_p(t, σ(τ)) f(τ) Δτ` for `t ≥ t₀`;
  `TimeScale.Inequalities.comparison_Icc` is the local form on `[t₀, t₁]`.
* `TimeScale.Inequalities.bernoulli` (Theorem 6.2): `e_α(t, s) ≥ 1 + α (t - s)` for `t ≥ s`.
* `TimeScale.Inequalities.bernoulli_reals`, `TimeScale.Inequalities.bernoulli_integers`
  (Example 6.3).
* `TimeScale.Inequalities.gronwall_zero` (Corollary 6.6).
* `TimeScale.Inequalities.gronwall_affine` (Corollary 6.8).
* `TimeScale.Inequalities.comparison_nonlinear` (Theorem 6.9).
* `TimeScale.Inequalities.bihari` (Theorem 6.11) and `TimeScale.Inequalities.bihari_const`
  (Corollary 6.12).

## Implementation notes

All functions are real-valued. The book states the conclusions of Theorem 6.1 "for all `t ∈ T`";
the proof, and the conclusion, hold for `t ≥ t₀`, which is what is formalized. Likewise the
hypothesis `y^Δ ≤ p y + f` is only needed for `t ≥ t₀` (this is what makes Theorem 6.2 work for
`α < 0`, where `α y ≥ 0` fails for `t < s`).
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.Inequalities

open TimeScale

variable {T : TimeScale}

/-- **Theorem 2.39, real form**: `∫_{t₀}^t p(τ) e_p(t, σ(τ)) Δτ = e_p(t, t₀) - 1`. -/
theorem deltaIntegral_mul_deltaExpReal_sigma {p : ℝ → ℝ} (hp : T.IsRegressive p) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    T.deltaIntegral (fun τ ↦ p τ * T.deltaExpReal p t (T.σ τ)) t₀ t =
      T.deltaExpReal p t t₀ - 1 := by
  have hneg_rd : T.IsRdContinuous (fun τ ↦ -p τ * T.deltaExpReal p t (T.σ τ)) :=
    hp.rdContinuous.neg.mul
      ((IsRdContinuous.of_continuousOn (T.continuousOn_deltaExpReal_second hp ht)).sigmaComp)
  have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hneg_rd
    (fun s hs ↦ T.hasDeltaDerivAt_deltaExpReal_second hp ht hs.1) ht₀ ht
  rw [T.deltaExpReal_self] at hftc
  have h1 : T.deltaIntegral (fun τ ↦ p τ * T.deltaExpReal p t (T.σ τ)) t₀ t =
      (-1) * T.deltaIntegral (fun τ ↦ -p τ * T.deltaExpReal p t (T.σ τ)) t₀ t := by
    rw [← T.deltaIntegral_const_mul]
    exact T.deltaIntegral_congr_on (fun τ _ ↦ by ring) t₀ t
  rw [h1, hftc]
  ring

/-- **Theorem 6.1, local form.** If `y^Δ(t) ≤ p(t) y(t) + f(t)` for `t ∈ T^κ` with
`t₀ ≤ t < t₁`, then `y(t) ≤ y(t₀) e_p(t, t₀) + ∫_{t₀}^t e_p(t, σ(τ)) f(τ) Δτ` for all `t ∈ T` with
`t₀ ≤ t ≤ t₁`. -/
theorem comparison_Icc {y y' f p : ℝ → ℝ} (hy' : T.IsRdContinuous y')
    (hy : ∀ t ∈ T.kappa, T.HasDeltaDerivAt y (y' t) t) (hf : T.IsRdContinuous f)
    (hp : T.IsPosRegressive p) {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ T)
    (hineq : ∀ t ∈ T.kappa, t₀ ≤ t → t < t₁ → y' t ≤ p t * y t + f t) :
    ∀ t ∈ T, t₀ ≤ t → t ≤ t₁ →
      y t ≤ y t₀ * T.deltaExpReal p t t₀ +
        T.deltaIntegral (fun τ ↦ T.deltaExpReal p t (T.σ τ) * f τ) t₀ t := by
  have hreg : T.IsRegressive p := hp.isRegressive
  have hyc : ContinuousOn y (T : Set ℝ) := T.continuousOn_of_hasDeltaDerivAt hy
  have hE : T.IsRdContinuous (fun τ ↦ T.deltaExpReal p t₀ (T.σ τ)) :=
    (IsRdContinuous.of_continuousOn (T.continuousOn_deltaExpReal_second hreg ht₀)).sigmaComp
  let D : ℝ → ℝ := fun τ ↦ T.deltaExpReal p t₀ (T.σ τ) * (y' τ - p τ * y τ)
  have hD : ∀ s ∈ T.kappa,
      T.HasDeltaDerivAt (fun u ↦ T.deltaExpReal p t₀ u * y u) (D s) s := by
    intro s hs
    have hm := (T.hasDeltaDerivAt_deltaExpReal_second hreg ht₀ hs.1).mul (hy s hs) hs.1
    convert hm using 1
    simp only [D]
    ring
  have hD_rd : T.IsRdContinuous D :=
    hE.mul (hy'.sub (hp.rdContinuous.mul (IsRdContinuous.of_continuousOn hyc)))
  have hR_rd : T.IsRdContinuous (fun τ ↦ T.deltaExpReal p t₀ (T.σ τ) * f τ) := hE.mul hf
  intro t ht ht₀t htt₁
  have hftc : T.deltaIntegral D t₀ t = T.deltaExpReal p t₀ t * y t - y t₀ := by
    rw [T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hD_rd hD ht₀ ht, T.deltaExpReal_self, one_mul]
  have hle : T.deltaIntegral D t₀ t ≤
      T.deltaIntegral (fun τ ↦ T.deltaExpReal p t₀ (T.σ τ) * f τ) t₀ t := by
    refine T.deltaIntegral_mono hD_rd hR_rd ht₀ ht ht₀t fun τ ⟨hτT, ht₀τ, hτt⟩ ↦ ?_
    have hpos : 0 ≤ T.deltaExpReal p t₀ (T.σ τ) :=
      (T.deltaExpReal_pos hp ht₀ (T.sigma_mem hτT)).le
    have h := hineq τ (T.mem_kappa_of_lt hτT ht hτt) ht₀τ (hτt.trans_le htt₁)
    exact mul_le_mul_of_nonneg_left (by linarith) hpos
  rw [hftc] at hle
  have het : 0 < T.deltaExpReal p t t₀ := T.deltaExpReal_pos hp ht ht₀
  have hmul := mul_le_mul_of_nonneg_left hle het.le
  have hcancel : T.deltaExpReal p t t₀ * (T.deltaExpReal p t₀ t * y t - y t₀) =
      y t - y t₀ * T.deltaExpReal p t t₀ := by
    rw [mul_sub, ← mul_assoc, ← T.deltaExpReal_inv hreg ht ht₀,
      mul_inv_cancel₀ (T.deltaExpReal_ne_zero hreg ht ht₀), one_mul, mul_comm]
  have hint : T.deltaExpReal p t t₀ *
      T.deltaIntegral (fun τ ↦ T.deltaExpReal p t₀ (T.σ τ) * f τ) t₀ t =
      T.deltaIntegral (fun τ ↦ T.deltaExpReal p t (T.σ τ) * f τ) t₀ t := by
    rw [← T.deltaIntegral_const_mul]
    refine T.deltaIntegral_congr_on (fun τ hτ ↦ ?_) t₀ t
    rw [← mul_assoc, T.deltaExpReal_mul_deltaExpReal hreg ht ht₀ (T.sigma_mem hτ)]
  rw [hcancel, hint] at hmul
  linarith

/-- **Theorem 6.1** (comparison theorem). Let `y, f ∈ C_rd` with `y^Δ = y'` on `T^κ`,
`y' ∈ C_rd`, and `p ∈ ℛ⁺`. If `y^Δ(t) ≤ p(t) y(t) + f(t)` for all `t ∈ T^κ` with `t ≥ t₀`, then
`y(t) ≤ y(t₀) e_p(t, t₀) + ∫_{t₀}^t e_p(t, σ(τ)) f(τ) Δτ` for all `t ∈ T` with `t ≥ t₀`. -/
theorem comparison {y y' f p : ℝ → ℝ} (hy' : T.IsRdContinuous y')
    (hy : ∀ t ∈ T.kappa, T.HasDeltaDerivAt y (y' t) t) (hf : T.IsRdContinuous f)
    (hp : T.IsPosRegressive p) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hineq : ∀ t ∈ T.kappa, t₀ ≤ t → y' t ≤ p t * y t + f t) :
    ∀ t ∈ T, t₀ ≤ t →
      y t ≤ y t₀ * T.deltaExpReal p t t₀ +
        T.deltaIntegral (fun τ ↦ T.deltaExpReal p t (T.σ τ) * f τ) t₀ t :=
  fun t ht ht₀t ↦ comparison_Icc (t₁ := t) hy' hy hf hp ht₀
    (fun s hs ht₀s _ ↦ hineq s hs ht₀s) t ht ht₀t le_rfl

/-- **Theorem 6.2** (Bernoulli's inequality). If `α ∈ ℝ` is positively regressive
(`1 + μ(t) α > 0` on `T^κ`), then `e_α(t, s) ≥ 1 + α (t - s)` for all `s ≤ t` in `T`. -/
theorem bernoulli {α : ℝ} (hα : T.IsPosRegressive (fun _ ↦ α)) {s t : ℝ} (hs : s ∈ T)
    (ht : t ∈ T) (hst : s ≤ t) :
    1 + α * (t - s) ≤ T.deltaExpReal (fun _ ↦ α) t s := by
  have hcmp := comparison (y := fun u ↦ α * (u - s)) (y' := fun _ ↦ α) (f := fun _ ↦ α)
    (isRdContinuous_const T α)
    (fun u _ ↦ by
      simpa using ((T.hasDeltaDerivAt_id u).sub (T.hasDeltaDerivAt_const s u)).const_mul α)
    (isRdContinuous_const T α) hα hs
    (fun u _ hsu ↦ by nlinarith [sq_nonneg α]) t ht hst
  have hint := deltaIntegral_mul_deltaExpReal_sigma hα.isRegressive hs ht
  have heq : T.deltaIntegral (fun τ ↦ T.deltaExpReal (fun _ ↦ α) t (T.σ τ) * α) s t =
      T.deltaIntegral (fun τ ↦ α * T.deltaExpReal (fun _ ↦ α) t (T.σ τ)) s t :=
    T.deltaIntegral_congr_on (fun τ _ ↦ mul_comm _ _) s t
  simp only [sub_self, mul_zero, zero_mul, zero_add] at hcmp
  rw [heq, hint] at hcmp
  linarith

/-- **Example 6.3** (`T = ℝ`): `e^{α t} ≥ 1 + α t`. -/
theorem bernoulli_reals (α t : ℝ) : 1 + α * t ≤ Real.exp (α * t) := by
  linarith [Real.add_one_le_exp (α * t)]

/-- **Example 6.3** (`T = ℤ`): for `α > -1`, `(1 + α)^n ≥ 1 + α n` for `n ∈ ℕ`. This is the
case `T = ℤ`, `s = 0` of Theorem 6.2, using `e_α(n, 0) = (1 + α)^n` (Example 2.35). -/
theorem bernoulli_integers {α : ℝ} (hα : -1 < α) (n : ℕ) : 1 + α * n ≤ (1 + α) ^ n := by
  have hpos : integers.IsPosRegressive (fun _ ↦ α) :=
    ⟨isRdContinuous_const _ α, fun t ht ↦ by
      obtain ⟨k, rfl⟩ := ht.1
      rw [mu_integers]; linarith⟩
  have hb := bernoulli hpos (intCast_mem_integers 0) (intCast_mem_integers n)
    (by exact_mod_cast Int.natCast_nonneg n)
  have hexp : integers.deltaExpReal (fun _ ↦ α) ((n : ℤ) : ℝ) ((0 : ℤ) : ℝ) = (1 + α) ^ n := by
    have hC := integers_deltaExp_const (a := (α : ℂ)) (by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith) (m := 0) (n := n) (by omega)
    simp only [deltaExpReal]
    rw [hC]
    simp only [sub_zero, Int.toNat_natCast]
    norm_cast
  rw [hexp] at hb
  simpa using hb

/-- **Corollary 6.6.** If `y, p ∈ C_rd`, `p ≥ 0` and `y(t) ≤ ∫_{t₀}^t y(τ) p(τ) Δτ` for all
`t ≥ t₀`, then `y(t) ≤ 0` for all `t ≥ t₀`. -/
theorem gronwall_zero {y p : ℝ → ℝ} (hy : T.IsRdContinuous y) (hp_rd : T.IsRdContinuous p)
    (hp_nonneg : ∀ s ∈ T, 0 ≤ p s) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hineq : ∀ t ∈ T, t₀ ≤ t → y t ≤ T.deltaIntegral (fun τ ↦ p τ * y τ) t₀ t) :
    ∀ t ∈ T, t₀ ≤ t → y t ≤ 0 := by
  intro t ht ht₀t
  have h := T.gronwall_const hy hp_rd hp_nonneg ht₀ 0 (fun t ht h ↦ by simpa using hineq t ht h)
    t ht ht₀t
  simpa using h

/-- **Corollary 6.8.** Let `y ∈ C_rd` and `α, β, γ ∈ ℝ` with `γ > 0`. If
`y(t) ≤ α + β (t - t₀) + γ ∫_{t₀}^t y(τ) Δτ` for all `t ≥ t₀`, then
`y(t) ≤ (α + β/γ) e_γ(t, t₀) - β/γ` for all `t ≥ t₀`. -/
theorem gronwall_affine {y : ℝ → ℝ} (hy : T.IsRdContinuous y) {α β γ : ℝ} (hγ : 0 < γ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hineq : ∀ t ∈ T, t₀ ≤ t →
      y t ≤ α + β * (t - t₀) + γ * T.deltaIntegral y t₀ t) :
    ∀ t ∈ T, t₀ ≤ t → y t ≤ (α + β / γ) * T.deltaExpReal (fun _ ↦ γ) t t₀ - β / γ := by
  let p : ℝ → ℝ := fun _ ↦ γ
  let f : ℝ → ℝ := fun u ↦ α + β * (u - t₀)
  have hp_rd : T.IsRdContinuous p := isRdContinuous_const T γ
  have hpp : T.IsPosRegressive p :=
    ⟨hp_rd, fun s _ ↦ by have := mul_nonneg (T.mu_nonneg s) hγ.le; simp only [p]; linarith⟩
  have hreg : T.IsRegressive p := hpp.isRegressive
  have hf_rd : T.IsRdContinuous f :=
    (isRdContinuous_const T α).add ((isRdContinuous_id T).sub (isRdContinuous_const T t₀)
      |>.const_mul β)
  intro t ht ht₀t
  have hg := T.gronwall hy hf_rd hp_rd (fun _ _ ↦ hγ.le) ht₀ (fun s hs hs₀ ↦ by
    have h := hineq s hs hs₀
    have : T.deltaIntegral (fun τ ↦ p τ * y τ) t₀ s = γ * T.deltaIntegral y t₀ s :=
      T.deltaIntegral_const_mul γ y t₀ s
    rw [this]
    exact h) t ht ht₀t
  -- evaluate the Gronwall integral by parts with `w(τ) = e_γ(t, τ)`
  let w : ℝ → ℝ := fun u ↦ T.deltaExpReal p t u
  let w' : ℝ → ℝ := fun u ↦ -p u * T.deltaExpReal p t (T.σ u)
  have hw : ∀ s ∈ T.kappa, T.HasDeltaDerivAt w (w' s) s :=
    fun s hs ↦ T.hasDeltaDerivAt_deltaExpReal_second hreg ht hs.1
  have hwσ : T.IsRdContinuous (fun u ↦ T.deltaExpReal p t (T.σ u)) :=
    (IsRdContinuous.of_continuousOn (T.continuousOn_deltaExpReal_second hreg ht)).sigmaComp
  have hw'_rd : T.IsRdContinuous w' := hp_rd.neg.mul hwσ
  have hf : ∀ s ∈ T.kappa, T.HasDeltaDerivAt f β s := fun s _ ↦ by
    convert (T.hasDeltaDerivAt_const α s).add
      (((T.hasDeltaDerivAt_id s).sub (T.hasDeltaDerivAt_const t₀ s)).const_mul β) using 1
    ring
  have hparts := T.deltaIntegral_mul_deriv_sigma (f := w) (g := f) (f' := w')
    (g' := fun _ ↦ β) hw'_rd (isRdContinuous_const T β) hw hf ht₀ ht
  have hI1 : T.deltaIntegral (fun τ ↦ w (T.σ τ) * β) t₀ t =
      (β / γ) * (T.deltaExpReal p t t₀ - 1) := by
    rw [← deltaIntegral_mul_deltaExpReal_sigma hreg ht₀ ht, ← T.deltaIntegral_const_mul]
    refine T.deltaIntegral_congr_on (fun τ _ ↦ ?_) t₀ t
    change T.deltaExpReal p t (T.σ τ) * β = β / γ * (γ * T.deltaExpReal p t (T.σ τ))
    field_simp
  have hI2 : T.deltaIntegral (fun τ ↦ T.deltaExpReal p t (T.σ τ) * p τ * f τ) t₀ t =
      -T.deltaIntegral (fun τ ↦ w' τ * f τ) t₀ t := by
    rw [← T.deltaIntegral_neg]
    exact T.deltaIntegral_congr_on (fun τ _ ↦ by simp only [w']; ring) t₀ t
  have hwt : w t = 1 := T.deltaExpReal_self p t
  have hft : f t = α + β * (t - t₀) := rfl
  have hft₀ : f t₀ = α := by simp [f]
  rw [hI2] at hg
  rw [hI1, hwt, hft₀] at hparts
  have hfin : -T.deltaIntegral (fun τ ↦ w' τ * f τ) t₀ t =
      (β / γ) * (T.deltaExpReal p t t₀ - 1) - f t + w t₀ * α := by
    linarith
  rw [hfin] at hg
  simp only [w] at hg
  have : (α + β / γ) * T.deltaExpReal p t t₀ - β / γ =
      β / γ * (T.deltaExpReal p t t₀ - 1) + T.deltaExpReal p t t₀ * α := by ring
  simp only [p] at this hg
  linarith

/-- **Theorem 6.9** (nonlinear comparison). Let `g : ℝ → ℝ → ℝ` be nondecreasing in its second
argument, and let `v, w` be `Δ`-differentiable at every `t ≥ t₀` with
`v^Δ(t) ≤ g(t, v(t))` and `w^Δ(t) ≥ g(t, w(t))` for `t ∈ T^κ`, `t ≥ t₀`. Then `v(t₀) < w(t₀)`
implies `v(t) < w(t)` for all `t ≥ t₀`. -/
theorem comparison_nonlinear {g : ℝ → ℝ → ℝ} {v w v' w' : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hg : ∀ t ∈ T.kappa, t₀ ≤ t → ∀ x₁ x₂, x₁ ≤ x₂ → g t x₁ ≤ g t x₂)
    (hv : ∀ t ∈ T, t₀ ≤ t → T.HasDeltaDerivAt v (v' t) t)
    (hw : ∀ t ∈ T, t₀ ≤ t → T.HasDeltaDerivAt w (w' t) t)
    (hv' : ∀ t ∈ T.kappa, t₀ ≤ t → v' t ≤ g t (v t))
    (hw' : ∀ t ∈ T.kappa, t₀ ≤ t → g t (w t) ≤ w' t)
    (h₀ : v t₀ < w t₀) :
    ∀ t ∈ T, t₀ ≤ t → v t < w t := by
  refine T.induction ht₀ h₀ ?_ ?_ ?_
  · intro t ht ht₀t hrs hS
    have hk : t ∈ T.kappa := T.mem_kappa_of_isRightScattered hrs
    have ev := (hv t ht ht₀t).apply_sigma ht
    have ew := (hw t ht ht₀t).apply_sigma ht
    rw [smul_eq_mul] at ev ew
    have hd : v' t ≤ w' t :=
      (hv' t hk ht₀t).trans ((hg t hk ht₀t _ _ hS.le).trans (hw' t hk ht₀t))
    have := mul_le_mul_of_nonneg_left hd (T.mu_nonneg t)
    rw [ev, ew]
    linarith
  · intro t ht ht₀t _ hS
    have hc : ContinuousWithinAt (fun u ↦ w u - v u) (T : Set ℝ) t :=
      ((hw t ht ht₀t).continuousWithinAt ht).sub ((hv t ht ht₀t).continuousWithinAt ht)
    have hev : ∀ᶠ u in 𝓝[(T : Set ℝ)] t, 0 < w u - v u :=
      hc.eventually (lt_mem_nhds (by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨δ, hδ, fun s hs hts hsδ ↦ ?_⟩
    have := hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith) hs
    linarith
  · intro t ht ht₀t _ hprev
    have hle := SelfAdjoint.le_of_hasDeltaDerivAt_nonpos (f := fun u ↦ v u - w u)
      (f' := fun u ↦ v' u - w' u) ht₀ ht ht₀t.le
      (fun s hs h₁ h₂ ↦ ⟨(hv s hs h₁).sub (hw s hs h₁), by
        have hk : s ∈ T.kappa := T.mem_kappa_of_lt hs ht h₂
        have := (hv' s hk h₁).trans ((hg s hk h₁ _ _ (hprev s hs h₁ h₂).le).trans (hw' s hk h₁))
        linarith⟩)
      (((hv t ht ht₀t.le).continuousWithinAt ht).sub ((hw t ht ht₀t.le).continuousWithinAt ht))
    linarith

/-- **Theorem 6.11** (Bihari's inequality). Let `g : ℝ → ℝ` be nondecreasing, `y` such that
`g ∘ y ∈ C_rd`, `p ∈ C_rd` with `p ≥ 0`, and `f` `Δ`-differentiable with `f^Δ = f'` at every
`t ≥ t₀`. If `y(t) ≤ f(t) + ∫_{t₀}^t p(τ) g(y(τ)) Δτ` for all `t ≥ t₀`, then `y(t) < w(t)` for
all `t ≥ t₀`, where `w` solves `w^Δ = f^Δ(t) + p(t) g(w)`, `w(t₀) = w₀ > f(t₀)`. -/
theorem bihari {g : ℝ → ℝ} (hg : Monotone g) {y p f f' w : ℝ → ℝ}
    (hgy : T.IsRdContinuous (fun t ↦ g (y t))) (hp : T.IsRdContinuous p)
    (hp_nonneg : ∀ t ∈ T, 0 ≤ p t) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hf : ∀ t ∈ T, t₀ ≤ t → T.HasDeltaDerivAt f (f' t) t)
    (hineq : ∀ t ∈ T, t₀ ≤ t → y t ≤ f t + T.deltaIntegral (fun τ ↦ p τ * g (y τ)) t₀ t)
    (hw : ∀ t ∈ T, t₀ ≤ t → T.HasDeltaDerivAt w (f' t + p t * g (w t)) t)
    (hw₀ : f t₀ < w t₀) :
    ∀ t ∈ T, t₀ ≤ t → y t < w t := by
  let v : ℝ → ℝ := fun t ↦ f t + T.deltaIntegral (fun τ ↦ p τ * g (y τ)) t₀ t
  have hv : ∀ t ∈ T, t₀ ≤ t → T.HasDeltaDerivAt v (f' t + p t * g (y t)) t := fun t ht h ↦
    (hf t ht h).add (T.hasDeltaDerivAt_deltaIntegral (hp.mul hgy) ht₀ ht)
  have hcmp := comparison_nonlinear (g := fun t x ↦ f' t + p t * g x) ht₀
    (fun t hk _ x₁ x₂ h ↦ by
      have := mul_le_mul_of_nonneg_left (hg h) (hp_nonneg t hk.1)
      linarith)
    hv hw ?_ (fun t _ _ ↦ le_rfl) (by simpa [v] using hw₀)
  · intro t ht ht₀t
    exact (hineq t ht ht₀t).trans_lt (hcmp t ht ht₀t)
  · intro t hk ht₀t
    have := mul_le_mul_of_nonneg_left (hg (hineq t hk.1 ht₀t)) (hp_nonneg t hk.1)
    linarith

end TimeScale.Inequalities
