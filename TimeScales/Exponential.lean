/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TimeScales.DeltaIntegral
public import TimeScales.Regressive

/-!
# The Generalized Exponential Function on Time Scales

This file formalizes Section 2.2 of Martin Bohner and Allan Peterson,
*Dynamic Equations on Time Scales: An Introduction with Applications* (Birkhäuser, 2001).

## Main definitions

* `TimeScale.cylinder h z` (`ξ_h(z)`): the Hilger cylinder transformation, equal to `z` when
  `h = 0` and `Log(1 + h z) / h` when `h ≠ 0` (Definition 2.21).
* `TimeScale.deltaExp T p t t₀` (`e_p(t, t₀)`): the complex-valued generalized exponential
  function `exp (∫_{t₀}^t ξ_{μ(s)}(p(s)) Δs)` (Definition 2.30).
* `TimeScale.deltaExpReal T p t t₀`: the real-valued generalized exponential function for
  real regressive `p : ℝ → ℝ`.

## Main results

* `TimeScale.isRdContinuous_cylinder`: for any `p ∈ C_rd(T, ℂ)`, `t ↦ ξ_{μ(t)}(p(t))` is
  rd-continuous on `T`.
* `TimeScale.hasDeltaDerivAt_deltaExp` & `TimeScale.eq_mul_deltaExp_of_hasDeltaDerivAt`
  (Theorem 2.33): `e_p(·, t₀)` is the unique solution of the IVP `y^Δ = p(t) y`, `y(t₀) = 1`.
* **Theorem 2.36** (all algebraic properties):
  - `deltaExp_zero` (`e_0(t, s) = 1`),
  - `deltaExp_self` (`e_p(t, t) = 1`),
  - `deltaExp_sigma` (`e_p(σ(t), s) = (1 + μ(t) p(t)) e_p(t, s)`),
  - `deltaExp_inv` (`e_p(t, s)⁻¹ = e_p(s, t)`),
  - `deltaExp_mul_deltaExp` (semigroup property `e_p(t, u) e_p(u, s) = e_p(t, s)`),
  - `deltaExp_circlePlus` (`e_{p ⊕ q}(t, t₀) = e_p(t, t₀) e_q(t, t₀)`),
  - `deltaExp_circleMinus` (`e_{⊖ p}(t, t₀) = e_p(t, t₀)⁻¹ = e_p(t₀, t)`),
  - `deltaExp_circleSub` (`e_{p ⊖ q}(t, t₀) = e_p(t, t₀) / e_q(t, t₀)`),
  - `hasDeltaDerivAt_deltaExp_second` (`(e_p(s, ·))^Δ(t) = -p(t) e_p(s, σ(t))`).
* `TimeScale.deltaExp_ofReal_im_eq_zero`: for real regressive `p : ℝ → ℝ`, `e_p(t, t₀)` is
  real-valued (proved via complex conjugation and IVP uniqueness).
* `TimeScale.deltaExpReal_pos` (Theorem 2.48): if `p ∈ ℛ^+(T)`, then `e_p(t, t₀) > 0`.
* `TimeScale.reals_deltaExp_const`, `TimeScale.integers_deltaExp_const`: recovery of `e^{a(t - t₀)}`
  on `ℝ` and `(1 + a)^{n - m}` on `ℤ`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

/-! ### The Cylinder Transformation `ξ_h` (Definition 2.21) -/

/-- The Hilger cylinder transformation `ξ_h(z)`: `ξ_0(z) = z` and
`ξ_h(z) = Log(1 + h z) / h` for `h ≠ 0` (Bohner & Peterson, Definition 2.21). -/
noncomputable def cylinder (h : ℝ) (z : ℂ) : ℂ :=
  if h = 0 then z else Complex.log (1 + (h : ℂ) * z) / (h : ℂ)

@[simp]
theorem cylinder_zero (z : ℂ) : cylinder 0 z = z := by
  simp [cylinder]

theorem cylinder_of_ne_zero {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    cylinder h z = Complex.log (1 + (h : ℂ) * z) / (h : ℂ) := by
  simp [cylinder, hh]

@[simp]
theorem cylinder_apply_zero (h : ℝ) : cylinder h 0 = 0 := by
  by_cases hh : h = 0
  · simp [cylinder, hh]
  · simp [cylinder, hh]

/-- Fundamental exponential property of the cylinder transformation:
`exp(h * ξ_h(z)) = 1 + h * z` whenever `1 + h * z ≠ 0`. -/
theorem exp_mul_cylinder {h : ℝ} {z : ℂ} (hne : 1 + (h : ℂ) * z ≠ 0) :
    Complex.exp ((h : ℂ) * cylinder h z) = 1 + (h : ℂ) * z := by
  by_cases hh : h = 0
  · simp [hh]
  · rw [cylinder_of_ne_zero hh]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    rw [mul_div_cancel₀ _ hhC, Complex.exp_log hne]

/-- Continuity of the cylinder transformation at `h = 0`:
if `h(s) → 0` and `z(s) → z₀` along any filter `l`, then `ξ_{h(s)}(z(s)) → z₀`. -/
theorem tendsto_cylinder {α : Type*} {l : Filter α} {h : α → ℝ} {z : α → ℂ} {z₀ : ℂ}
    (hh : Tendsto h l (𝓝 0)) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun s ↦ cylinder (h s) (z s)) l (𝓝 z₀) := by
  -- Show `cylinder (h s) (z s) - z s → 0`, then add `z s → z₀`.
  suffices hdiff : Tendsto (fun s ↦ cylinder (h s) (z s) - z s) l (𝓝 0) by
    have hadd := hdiff.add hz
    simpa only [sub_add_cancel, zero_add] using hadd
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Derivative of `w ↦ Complex.log (1 + w)` at `0` is `1`.
  have hlog_deriv : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w)) 1 0 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + w) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add 1
    have h2 : HasDerivAt Complex.log (1 : ℂ)⁻¹ ((1 : ℂ) + 0) := by
      rw [add_zero]
      exact Complex.hasDerivAt_log (Or.inl zero_lt_one)
    simpa only [Function.comp_def, inv_one, mul_one] using h2.comp (0 : ℂ) h1
  have hlo := (hasDerivAt_iff_isLittleO.mp hlog_deriv)
  rw [Asymptotics.isLittleO_iff] at hlo
  have hcpos : 0 < ε / (2 * (‖z₀‖ + 1)) := div_pos hε (by positivity)
  have hev_log : ∀ᶠ w in 𝓝 (0 : ℂ),
      ‖Complex.log (1 + w) - w‖ ≤ (ε / (2 * (‖z₀‖ + 1))) * ‖w‖ := by
    filter_upwards [hlo hcpos] with w hw
    simpa only [add_zero, Complex.log_one, sub_zero, smul_eq_mul, mul_one] using hw
  have hprod : Tendsto (fun s ↦ (h s : ℂ) * z s) l (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using
      (Complex.continuous_ofReal.tendsto 0 |>.comp hh).mul hz
  have hz_bound : ∀ᶠ s in l, ‖z s‖ ≤ ‖z₀‖ + 1 := by
    have hball : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ one_pos
    filter_upwards [hz hball] with s hs
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hs
    have htri := norm_sub_norm_le (z s) z₀
    linarith
  filter_upwards [hprod hev_log, hz_bound] with s hlog_s hz_s
  rw [dist_zero_right]
  by_cases hhs : h s = 0
  · simp [hhs, hε]
  · rw [cylinder_of_ne_zero hhs]
    have hhC : (h s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhs
    have hrewrite : Complex.log (1 + (h s : ℂ) * z s) / (h s : ℂ) - z s =
        (Complex.log (1 + (h s : ℂ) * z s) - (h s : ℂ) * z s) / (h s : ℂ) := by
      field_simp [hhC]
    rw [hrewrite, norm_div]
    have hnorm_h : 0 < ‖(h s : ℂ)‖ := norm_pos_iff.mpr hhC
    have hlog_s' : ‖Complex.log (1 + (h s : ℂ) * z s) - (h s : ℂ) * z s‖ ≤
        (ε / (2 * (‖z₀‖ + 1))) * ‖(h s : ℂ) * z s‖ := hlog_s
    calc ‖Complex.log (1 + (h s : ℂ) * z s) - (h s : ℂ) * z s‖ / ‖(h s : ℂ)‖
        ≤ ((ε / (2 * (‖z₀‖ + 1))) * ‖(h s : ℂ) * z s‖) / ‖(h s : ℂ)‖ :=
          div_le_div_of_nonneg_right hlog_s' hnorm_h.le
      _ = (ε / (2 * (‖z₀‖ + 1))) * ‖z s‖ := by
          rw [norm_mul, mul_div_assoc, mul_comm ‖(h s : ℂ)‖, mul_div_assoc,
            div_self hnorm_h.ne', mul_one]
      _ ≤ (ε / (2 * (‖z₀‖ + 1))) * (‖z₀‖ + 1) := by gcongr
      _ = ε / 2 := by field_simp [show ‖z₀‖ + 1 ≠ 0 by positivity]
      _ < ε := half_lt_self hε

/-- For any rd-continuous `p : ℝ → ℂ`, the transformed function `t ↦ ξ_{μ(t)}(p(t))` is
rd-continuous on `T`. -/
theorem isRdContinuous_cylinder (T : TimeScale) {p : ℝ → ℂ} (hp : T.IsRdContinuous p) :
    T.IsRdContinuous (fun t ↦ cylinder (T.μ t) (p t)) where
  continuousWithinAt_of_sigma_eq t ht hσ := by
    have hμ0 : T.μ t = 0 := (T.mu_eq_zero_iff t).mpr hσ
    have hμ_tend : Tendsto T.μ (𝓝[(T : Set ℝ)] t) (𝓝 0) := by
      rw [← hμ0]
      exact T.isRdContinuous_mu.continuousWithinAt_of_sigma_eq t ht hσ
    have hp_tend : Tendsto p (𝓝[(T : Set ℝ)] t) (𝓝 (p t)) :=
      hp.continuousWithinAt_of_sigma_eq t ht hσ
    change Tendsto (fun s ↦ cylinder (T.μ s) (p s)) (𝓝[(T : Set ℝ)] t) (𝓝 (cylinder (T.μ t) (p t)))
    rw [hμ0, cylinder_zero]
    exact tendsto_cylinder hμ_tend hp_tend
  exists_left_limit t hld := by
    obtain ⟨l, hl⟩ := hp.exists_left_limit t hld
    exact ⟨l, tendsto_cylinder (T.tendsto_mu_left_zero hld) hl⟩

/-! ### The Generalized Exponential Function `e_p(t, t₀)` (Definition 2.30) -/

/-- The complex-valued generalized exponential function `e_p(t, t₀)` on a time scale `T`
(Bohner & Peterson, Definition 2.30):
`e_p(t, t₀) = exp (∫_{t₀}^t ξ_{μ(s)}(p(s)) Δs)`. -/
noncomputable def deltaExp (T : TimeScale) (p : ℝ → ℂ) (t t₀ : ℝ) : ℂ :=
  Complex.exp (T.deltaIntegral (fun s ↦ cylinder (T.μ s) (p s)) t₀ t)

section ComplexExponential

variable (T : TimeScale) {p q : ℝ → ℂ}

theorem deltaExp_ne_zero (p : ℝ → ℂ) (t t₀ : ℝ) : T.deltaExp p t t₀ ≠ 0 :=
  Complex.exp_ne_zero _

/-- **Theorem 2.36(ii)**: `e_p(t, t) = 1`. -/
@[simp]
theorem deltaExp_self (p : ℝ → ℂ) (t : ℝ) : T.deltaExp p t t = 1 := by
  simp [deltaExp]

/-- **Theorem 2.36(i)**: `e_0(t, t₀) = 1`. -/
@[simp]
theorem deltaExp_zero (t t₀ : ℝ) : T.deltaExp 0 t t₀ = 1 := by
  have h0 : T.deltaIntegral (fun _ ↦ (0 : ℂ)) t₀ t = 0 := by
    unfold deltaIntegral
    split_ifs <;> simp
  simp [deltaExp, cylinder_apply_zero, h0]

/-- **Theorem 2.36(iv)**: `e_p(t, t₀)⁻¹ = e_p(t₀, t)`. -/
theorem deltaExp_inv (p : ℝ → ℂ) (t t₀ : ℝ) :
    (T.deltaExp p t t₀)⁻¹ = T.deltaExp p t₀ t := by
  unfold deltaExp
  rw [← Complex.exp_neg, T.deltaIntegral_symm, neg_neg]

/-- **Theorem 2.36(v) (Semigroup property)**: `e_p(t, u) * e_p(u, s) = e_p(t, s)`. -/
theorem deltaExp_mul_deltaExp (hp : T.IsRdContinuous p) {t u s : ℝ}
    (ht : t ∈ T) (hu : u ∈ T) (hs : s ∈ T) :
    T.deltaExp p t u * T.deltaExp p u s = T.deltaExp p t s := by
  unfold deltaExp
  rw [← Complex.exp_add, add_comm,
    T.deltaIntegral_add_adjacent (T.isRdContinuous_cylinder hp) hs hu ht]

/-- **Theorem 2.36(iii)**: `e_p(σ(t), t₀) = (1 + μ(t) • p(t)) * e_p(t, t₀)`. -/
theorem deltaExp_sigma (hp : T.IsRegressive p) {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    T.deltaExp p (T.σ t) t₀ = (1 + T.μ t • p t) * T.deltaExp p t t₀ := by
  unfold deltaExp
  have hcyl : T.IsRdContinuous (fun s ↦ cylinder (T.μ s) (p s)) :=
    T.isRdContinuous_cylinder hp.rdContinuous
  rw [← T.deltaIntegral_add_adjacent hcyl ht₀ ht (T.sigma_mem ht), Complex.exp_add,
    T.deltaIntegral_sigma _ ht, mul_comm]
  congr 1
  have hne : 1 + (T.μ t : ℂ) * p t ≠ 0 := by
    simpa only [Complex.real_smul] using hp.one_add_mu_smul_ne_zero ht
  simpa only [Complex.real_smul] using exp_mul_cylinder hne

/-- **Theorem 2.33 (Existence)**: For any regressive `p : ℝ → ℂ` and `t₀ ∈ T`,
`t ↦ e_p(t, t₀)` satisfies `y^Δ(t) = p(t) * y(t)` at every `t ∈ T`. -/
theorem hasDeltaDerivAt_deltaExp (hp : T.IsRegressive p) {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ T.deltaExp p s t₀) (p t * T.deltaExp p t t₀) t := by
  let F : ℝ → ℂ := fun s ↦ T.deltaIntegral (fun u ↦ cylinder (T.μ u) (p u)) t₀ s
  have hcyl : T.IsRdContinuous (fun u ↦ cylinder (T.μ u) (p u)) :=
    T.isRdContinuous_cylinder hp.rdContinuous
  have hF : T.HasDeltaDerivAt F (cylinder (T.μ t) (p t)) t :=
    T.hasDeltaDerivAt_deltaIntegral hcyl ht₀ ht
  rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
  · rw [T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ] at hF ⊢
    have hμ0 : T.μ t = 0 := (T.mu_eq_zero_iff t).mpr hσ
    rw [hμ0, cylinder_zero] at hF
    have hcomp := (Complex.hasDerivAt_exp (F t)).comp_hasDerivWithinAt t hF
    simpa only [Function.comp_def, deltaExp, F, mul_comm (Complex.exp _)] using hcomp
  · rw [T.hasDeltaDerivAt_iff_of_isRightScattered hrs]
    refine ⟨Complex.continuous_exp.continuousAt.comp_continuousWithinAt
      (hF.continuousWithinAt ht), ?_⟩
    rw [T.deltaExp_sigma hp ht ht₀]
    have hμne : (T.μ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrs.mu_pos.ne'
    simp only [Complex.real_smul, Complex.ofReal_inv]
    field_simp [hμne]
    ring

/-- Continuity of `t ↦ e_p(t, t₀)` on `T`. -/
theorem continuousOn_deltaExp (hp : T.IsRegressive p) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ContinuousOn (fun t ↦ T.deltaExp p t t₀) (T : Set ℝ) :=
  fun _ ht ↦ (T.hasDeltaDerivAt_deltaExp hp ht₀ ht).continuousWithinAt ht

/-- **Theorem 2.33 (Uniqueness)**: If `p : ℝ → ℂ` is regressive and `y : ℝ → ℂ` satisfies
`y^Δ(t) = p(t) * y(t)` for all `t ∈ T^κ`, then `y(t) = y(t₀) * e_p(t, t₀)` for all `t, t₀ ∈ T`. -/
theorem eq_mul_deltaExp_of_hasDeltaDerivAt (hp : T.IsRegressive p) {y : ℝ → ℂ}
    (hy : ∀ t ∈ T.kappa, T.HasDeltaDerivAt y (p t * y t) t)
    {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    y t = y t₀ * T.deltaExp p t t₀ := by
  have hzero : ∀ s ∈ T.kappa,
      T.HasDeltaDerivAt (fun u ↦ y u / T.deltaExp p u t₀) 0 s := by
    intro s hs
    have hq := (hy s hs).div (T.hasDeltaDerivAt_deltaExp hp ht₀ hs.1) hs.1
      (T.deltaExp_ne_zero p s t₀) (T.deltaExp_ne_zero p (T.σ s) t₀)
    have hnum : (p s * y s * T.deltaExp p s t₀ - y s * (p s * T.deltaExp p s t₀)) /
        (T.deltaExp p s t₀ * T.deltaExp p (T.σ s) t₀) = 0 := by
      ring
    rwa [hnum] at hq
  have heq := T.eq_of_hasDeltaDerivAt_zero ht ht₀ hzero
  rw [T.deltaExp_self, div_one] at heq
  exact (div_eq_iff (T.deltaExp_ne_zero p t t₀)).mp heq

/-- **Theorem 2.36(vi)**: `e_{p ⊕ q}(t, t₀) = e_p(t, t₀) * e_q(t, t₀)`. -/
theorem deltaExp_circlePlus (hp : T.IsRegressive p) (hq : T.IsRegressive q)
    {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    T.deltaExp (T.circlePlus p q) t t₀ = T.deltaExp p t t₀ * T.deltaExp q t t₀ := by
  have hprod : ∀ s ∈ T.kappa,
      T.HasDeltaDerivAt (fun u ↦ T.deltaExp p u t₀ * T.deltaExp q u t₀)
        (T.circlePlus p q s * (T.deltaExp p s t₀ * T.deltaExp q s t₀)) s := by
    intro s hs
    have hmul := (T.hasDeltaDerivAt_deltaExp hp ht₀ hs.1).mul
      (T.hasDeltaDerivAt_deltaExp hq ht₀ hs.1) hs.1
    rw [T.deltaExp_sigma hp hs.1 ht₀] at hmul
    convert hmul using 1
    unfold circlePlus
    simp only [Complex.real_smul]
    ring
  have heq := T.eq_mul_deltaExp_of_hasDeltaDerivAt (hp.circlePlus hq) hprod ht ht₀
  simpa only [deltaExp_self, mul_one, one_mul] using heq.symm

/-- **Theorem 2.36(vii)**: `e_{⊖ p}(t, t₀) = e_p(t, t₀)⁻¹`. -/
theorem deltaExp_circleMinus (hp : T.IsRegressive p) {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    T.deltaExp (T.circleMinus p) t t₀ = (T.deltaExp p t t₀)⁻¹ := by
  have h1 := T.deltaExp_circlePlus hp hp.circleMinus ht ht₀
  have hzero : T.deltaExp (T.circlePlus p (T.circleMinus p)) t t₀ = 1 := by
    have hcongr : ∀ s ∈ T, T.circlePlus p (T.circleMinus p) s = 0 := fun s hs ↦
      T.circlePlus_circleMinus_apply p (hp.one_add_mu_smul_ne_zero hs)
    have hcyl : ∀ s ∈ T, cylinder (T.μ s) (T.circlePlus p (T.circleMinus p) s) = 0 := fun s hs ↦ by
      rw [hcongr s hs, cylinder_apply_zero]
    have h0 : T.deltaIntegral (fun _ ↦ (0 : ℂ)) t₀ t = 0 := by
      unfold deltaIntegral
      split_ifs <;> simp
    unfold deltaExp
    rw [T.deltaIntegral_congr_on hcyl t₀ t, h0, Complex.exp_zero]
  rw [hzero] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

/-- **Theorem 2.36(vii) (alternative form)**: `e_{⊖ p}(t, t₀) = e_p(t₀, t)`. -/
theorem deltaExp_circleMinus_eq_swap (hp : T.IsRegressive p) {t t₀ : ℝ}
    (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    T.deltaExp (T.circleMinus p) t t₀ = T.deltaExp p t₀ t := by
  rw [T.deltaExp_circleMinus hp ht ht₀, T.deltaExp_inv]

/-- **Theorem 2.36(viii)**: `e_{p ⊖ q}(t, t₀) = e_p(t, t₀) / e_q(t, t₀)`. -/
theorem deltaExp_circleSub (hp : T.IsRegressive p) (hq : T.IsRegressive q)
    {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    T.deltaExp (T.circleSub p q) t t₀ = T.deltaExp p t t₀ / T.deltaExp q t t₀ := by
  unfold circleSub
  rw [T.deltaExp_circlePlus hp hq.circleMinus ht ht₀,
    T.deltaExp_circleMinus hq ht ht₀, div_eq_mul_inv]

/-- **Theorem 2.38**: the generalized exponential of the circle difference
`p ⊖ q` satisfies its defining dynamic equation. -/
theorem hasDeltaDerivAt_deltaExp_circleSub (hp : T.IsRegressive p) (hq : T.IsRegressive q)
    {t t₀ : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ T.deltaExp (T.circleSub p q) s t₀)
      ((p t - q t) * T.deltaExp p t t₀ / T.deltaExp q (T.σ t) t₀) t := by
  have hd := T.hasDeltaDerivAt_deltaExp (hp.circleSub hq) ht₀ ht
  have hval :
      T.circleSub p q t * T.deltaExp (T.circleSub p q) t t₀ =
        (p t - q t) * T.deltaExp p t t₀ / T.deltaExp q (T.σ t) t₀ := by
    rw [T.deltaExp_circleSub hp hq ht ht₀, T.circleSub_apply
      (hne := hq.one_add_mu_smul_ne_zero ht), T.deltaExp_sigma hq ht ht₀]
    simp only [Complex.real_smul]
    field_simp [hq.one_add_mu_smul_ne_zero ht, T.deltaExp_ne_zero q t t₀]
  simpa only [hval] using hd

/-- **Theorem 2.36(ix)**: Differentiation with respect to the second argument:
`(t ↦ e_p(s, t))^Δ(t) = -p(t) * e_p(s, σ(t))`. -/
theorem hasDeltaDerivAt_deltaExp_second (hp : T.IsRegressive p) {s t : ℝ}
    (hs : s ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun u ↦ T.deltaExp p s u) (-p t * T.deltaExp p s (T.σ t)) t := by
  have h1 := T.hasDeltaDerivAt_deltaExp hp.circleMinus hs ht
  have hcongr : ∀ u ∈ T, T.deltaExp (T.circleMinus p) u s = T.deltaExp p s u := fun u hu ↦
    T.deltaExp_circleMinus_eq_swap hp hu hs
  have h2 := h1.congr ht hcongr
  rw [T.deltaExp_circleMinus_eq_swap hp ht hs] at h2
  have hval : T.circleMinus p t * T.deltaExp p s t = -p t * T.deltaExp p s (T.σ t) := by
    have hσ := T.deltaExp_sigma hp ht hs
    have hne : 1 + T.μ t • p t ≠ 0 := hp.one_add_mu_smul_ne_zero ht
    have hinv : T.deltaExp p s (T.σ t) = (1 + T.μ t • p t)⁻¹ * T.deltaExp p s t := by
      rw [← T.deltaExp_inv p (T.σ t) s, hσ, mul_inv, T.deltaExp_inv]
    rw [hinv, circleMinus]
    simp only [Complex.real_smul] at hne ⊢
    field_simp [hne]
  rwa [hval] at h2

/-- Continuity of `u ↦ e_p(s, u)` on `T`. -/
theorem continuousOn_deltaExp_second (hp : T.IsRegressive p) {s : ℝ} (hs : s ∈ T) :
    ContinuousOn (fun u ↦ T.deltaExp p s u) (T : Set ℝ) :=
  fun _ ht ↦ (T.hasDeltaDerivAt_deltaExp_second hp hs ht).continuousWithinAt ht

/-- **Theorem 2.39**: integrating `p(t) e_p(c, σ(t))` gives the difference
`e_p(c, a) - e_p(c, b)`. -/
theorem deltaIntegral_mul_deltaExp_second (hp : T.IsRegressive p) {a b c : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :
    T.deltaIntegral (fun t ↦ p t * T.deltaExp p c (T.σ t)) a b =
      T.deltaExp p c a - T.deltaExp p c b := by
  let g : ℝ → ℂ := fun t ↦ p t * T.deltaExp p c (T.σ t)
  have hg : T.IsRdContinuous g :=
    hp.rdContinuous.mul
      ((IsRdContinuous.of_continuousOn (T.continuousOn_deltaExp_second hp hc)).sigmaComp)
  have hderiv : ∀ t ∈ T.kappa, T.HasDeltaDerivAt
      (fun s ↦ T.deltaExp p c s) (-g t) t := by
    intro t ht
    simpa only [g, neg_mul] using T.hasDeltaDerivAt_deltaExp_second hp hc ht.1
  have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hg.neg hderiv ha hb
  calc
    T.deltaIntegral g a b = -T.deltaIntegral (fun t ↦ -g t) a b := by
      rw [T.deltaIntegral_neg, neg_neg]
    _ = -(T.deltaExp p c b - T.deltaExp p c a) := by rw [hftc]
    _ = T.deltaExp p c a - T.deltaExp p c b := by abel

/-- Complex conjugation commutes with `HasDeltaDerivAt`. -/
theorem HasDeltaDerivAt.conj {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : T.HasDeltaDerivAt f f' t) :
    T.HasDeltaDerivAt (fun s ↦ starRingEnd ℂ (f s)) (starRingEnd ℂ f') t := by
  intro ε hε
  filter_upwards [hf ε hε] with s hs
  have hid : (starRingEnd ℂ (f (T.σ t)) - starRingEnd ℂ (f s)) - (T.σ t - s) • starRingEnd ℂ f' =
      starRingEnd ℂ ((f (T.σ t) - f s) - (T.σ t - s) • f') := by
    simp only [map_sub, Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [hid, RCLike.norm_conj]
  exact hs

end ComplexExponential

/-! ### Real-Valued Generalized Exponential and Positivity (Theorem 2.48) -/

section RealExponential

variable (T : TimeScale)

/-- Real-valued generalized exponential function `e_p(t, t₀)` for `p : ℝ → ℝ`. -/
noncomputable def deltaExpReal (p : ℝ → ℝ) (t t₀ : ℝ) : ℝ :=
  (T.deltaExp (fun s ↦ (p s : ℂ)) t t₀).re

theorem isRegressive_ofReal {p : ℝ → ℝ} (hp : T.IsRegressive p) :
    T.IsRegressive (fun s ↦ (p s : ℂ)) where
  rdContinuous := hp.rdContinuous.comp_continuous Complex.continuous_ofReal
  regressive t ht := by
    have hne : 1 + T.μ t * p t ≠ 0 := hp.regressive t ht
    have heq : (1 : ℂ) + T.μ t • (p t : ℂ) = ((1 + T.μ t * p t : ℝ) : ℂ) := by
      simp [Complex.real_smul]
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr hne

/-- For any real-valued regressive `p : ℝ → ℝ`, `e_p(t, t₀)` is purely real (`im = 0`),
proved via complex conjugation and IVP uniqueness! -/
theorem deltaExp_ofReal_im_eq_zero {p : ℝ → ℝ} (hp : T.IsRegressive p)
    {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    (T.deltaExp (fun s ↦ (p s : ℂ)) t t₀).im = 0 := by
  have hpC := T.isRegressive_ofReal hp
  have hconj_ivp : ∀ s ∈ T.kappa,
      T.HasDeltaDerivAt (fun u ↦ starRingEnd ℂ (T.deltaExp (fun v ↦ (p v : ℂ)) u t₀))
        ((p s : ℂ) * starRingEnd ℂ (T.deltaExp (fun v ↦ (p v : ℂ)) s t₀)) s := by
    intro s hs
    have hd := (T.hasDeltaDerivAt_deltaExp hpC ht₀ hs.1).conj
    simpa only [map_mul, Complex.conj_ofReal] using hd
  have heq := T.eq_mul_deltaExp_of_hasDeltaDerivAt hpC hconj_ivp ht ht₀
  rw [T.deltaExp_self, map_one, one_mul] at heq
  exact Complex.conj_eq_iff_im.mp heq

theorem ofReal_deltaExpReal {p : ℝ → ℝ} (hp : T.IsRegressive p)
    {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    (T.deltaExpReal p t t₀ : ℂ) = T.deltaExp (fun s ↦ (p s : ℂ)) t t₀ := by
  apply Complex.ext
  · simp [deltaExpReal]
  · simp [T.deltaExp_ofReal_im_eq_zero hp ht ht₀]

theorem deltaExpReal_ne_zero {p : ℝ → ℝ} (hp : T.IsRegressive p)
    {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    T.deltaExpReal p t t₀ ≠ 0 := by
  intro h
  have hC : (T.deltaExpReal p t t₀ : ℂ) = 0 := by simp [h]
  rw [T.ofReal_deltaExpReal hp ht ht₀] at hC
  exact T.deltaExp_ne_zero _ t t₀ hC

@[simp]
theorem deltaExpReal_self (p : ℝ → ℝ) (t : ℝ) : T.deltaExpReal p t t = 1 := by
  simp [deltaExpReal]

/-- The real-valued generalized exponential obeys the forward-jump recurrence. -/
theorem deltaExpReal_sigma {p : ℝ → ℝ} (hp : T.IsRegressive p) {t t₀ : ℝ}
    (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    T.deltaExpReal p (T.σ t) t₀ = (1 + T.μ t * p t) * T.deltaExpReal p t t₀ := by
  apply Complex.ofReal_injective
  rw [T.ofReal_deltaExpReal hp (T.sigma_mem ht) ht₀,
    T.deltaExp_sigma (T.isRegressive_ofReal hp) ht ht₀,
    ← T.ofReal_deltaExpReal hp ht ht₀]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one]

/-- **Theorem 2.33 (Real version)**: `t ↦ e_p(t, t₀)` solves `y^Δ(t) = p(t) * y(t)`, `y(t₀) = 1`
in `ℝ`. -/
theorem hasDeltaDerivAt_deltaExpReal {p : ℝ → ℝ} (hp : T.IsRegressive p)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ T.deltaExpReal p s t₀) (p t * T.deltaExpReal p t t₀) t := by
  have hd := T.hasDeltaDerivAt_deltaExp (T.isRegressive_ofReal hp) ht₀ ht
  intro ε hε
  filter_upwards [hd ε hε, self_mem_nhdsWithin] with s hs hsT
  have h1 : (T.deltaExpReal p (T.σ t) t₀ - T.deltaExpReal p s t₀) -
      (T.σ t - s) • (p t * T.deltaExpReal p t t₀) =
      ((T.deltaExp (fun u ↦ (p u : ℂ)) (T.σ t) t₀ - T.deltaExp (fun u ↦ (p u : ℂ)) s t₀) -
        (T.σ t - s) • ((p t : ℂ) * T.deltaExp (fun u ↦ (p u : ℂ)) t t₀)).re := by
    simp [deltaExpReal, Complex.real_smul, T.deltaExp_ofReal_im_eq_zero hp ht ht₀]
  rw [h1, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans hs

/-- Real cylinder transformation `ξ_h(x)` for real `x` with `1 + h * x > 0`. -/
noncomputable def realCylinder (h x : ℝ) : ℝ :=
  if h = 0 then x else Real.log (1 + h * x) / h

theorem ofReal_realCylinder {h x : ℝ} (hpos : 0 < 1 + h * x) :
    (realCylinder h x : ℂ) = cylinder h (x : ℂ) := by
  by_cases hh : h = 0
  · simp [realCylinder, cylinder, hh]
  · simp only [realCylinder, cylinder, hh, ↓reduceIte, Complex.ofReal_div]
    rw [Complex.ofReal_log hpos.le]
    simp

/-- **Theorem 2.48 (Positivity for `p ∈ ℛ^+`)**: If `p : ℝ → ℝ` is positively regressive
(`1 + μ(t) * p(t) > 0` for all `t ∈ T^κ`), then `e_p(t, t₀) > 0` for all `t, t₀ ∈ T`. -/
theorem deltaExpReal_pos {p : ℝ → ℝ} (hp : T.IsPosRegressive p)
    {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    0 < T.deltaExpReal p t t₀ := by
  have hcyl_eq : ∀ s ∈ T, cylinder (T.μ s) (p s : ℂ) = (realCylinder (T.μ s) (p s) : ℂ) :=
    fun s hs ↦ (ofReal_realCylinder (hp.one_add_mu_mul_pos hs)).symm
  have hrc_rd : T.IsRdContinuous (fun s ↦ realCylinder (T.μ s) (p s)) := by
    have hC := T.isRdContinuous_cylinder (T.isRegressive_ofReal hp.isRegressive).rdContinuous
    refine (hC.comp_continuous Complex.continuous_re).congr fun s hs ↦ ?_
    rw [hcyl_eq s hs, Complex.ofReal_re]
  have hint_eq :
      T.deltaIntegral (fun s ↦ cylinder (T.μ s) (p s : ℂ)) t₀ t =
        ((T.deltaIntegral (fun s ↦ realCylinder (T.μ s) (p s)) t₀ t : ℝ) : ℂ) := by
    rw [T.deltaIntegral_congr_on hcyl_eq t₀ t]
    -- Commute `Complex.ofRealCLM` with `deltaIntegral`.
    rcases le_total t₀ t with hle | hle
    · rw [T.deltaIntegral_of_le _ hle, T.deltaIntegral_of_le _ hle]
      exact Complex.ofRealCLM.integral_comp_comm (hrc_rd.integrableOn_Ico ht₀ ht)
    · rw [T.deltaIntegral_symm _ t t₀, T.deltaIntegral_symm _ t t₀,
        T.deltaIntegral_of_le _ hle, T.deltaIntegral_of_le _ hle, Complex.ofReal_neg]
      congr 1
      exact Complex.ofRealCLM.integral_comp_comm (hrc_rd.integrableOn_Ico ht ht₀)
  unfold deltaExpReal deltaExp
  rw [hint_eq, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact Real.exp_pos _

/-- **Theorem 2.48(ii)**: a negative regressive factor reverses the sign of the
real generalized exponential across the jump at `t`. -/
theorem deltaExpReal_mul_sigma_neg {p : ℝ → ℝ} (hp : T.IsRegressive p) {t t₀ : ℝ}
    (ht : t ∈ T.kappa) (ht₀ : t₀ ∈ T)
    (hneg : 1 + T.μ t * p t < 0) :
    T.deltaExpReal p t t₀ * T.deltaExpReal p (T.σ t) t₀ < 0 := by
  rw [T.deltaExpReal_sigma hp ht.1 ht₀]
  have hsq : 0 < (T.deltaExpReal p t t₀) ^ 2 :=
    sq_pos_of_ne_zero (T.deltaExpReal_ne_zero hp ht.1 ht₀)
  nlinarith

/-- **Theorem 2.48(iii)**: if every regressive factor is negative, the real
generalized exponential changes sign at every point of `T^κ`. -/
theorem deltaExpReal_changes_sign {p : ℝ → ℝ} (hp : T.IsRegressive p)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hneg : ∀ t ∈ T.kappa, 1 + T.μ t * p t < 0) :
    ∀ t ∈ T.kappa,
      T.deltaExpReal p t t₀ * T.deltaExpReal p (T.σ t) t₀ < 0 :=
  fun t ht ↦ T.deltaExpReal_mul_sigma_neg hp ht ht₀ (hneg t ht)

end RealExponential

/-! ### Concrete Specializations of `e_p(t, t₀)` -/

section Examples

/-- On `T = ℝ`, `e_a(t, t₀) = exp(a * (t - t₀))` (Bohner & Peterson, Example 2.34). -/
theorem reals_deltaExp_const (a : ℂ) (t t₀ : ℝ) :
    reals.deltaExp (fun _ ↦ a) t t₀ = Complex.exp (a * ((t - t₀ : ℝ) : ℂ)) := by
  unfold deltaExp
  have hcyl : (fun s ↦ cylinder (reals.μ s) a) = (fun _ ↦ a) := by
    ext s
    simp [mu_reals]
  rw [hcyl, reals.deltaIntegral_const (mem_reals t₀) (mem_reals t), Complex.real_smul, mul_comm]

/-- On `T = ℤ`, for `1 + a ≠ 0` and `m ≤ n`, `e_a(n, m) = (1 + a) ^ (n - m).toNat`
(Bohner & Peterson, Example 2.35). -/
theorem integers_deltaExp_const {a : ℂ} (ha : 1 + a ≠ 0) {m n : ℤ} (hmn : m ≤ n) :
    integers.deltaExp (fun _ ↦ a) (n : ℝ) (m : ℝ) = (1 + a) ^ (n - m).toNat := by
  have hreg : integers.IsRegressive (fun _ ↦ a) := by
    rw [isRegressive_const_iff]
    rintro t ⟨⟨k, rfl⟩, _⟩
    simpa [mu_integers] using ha
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n = m + d := ⟨(n - m).toNat, by omega⟩
  have hd_eq : (n - m).toNat = d := by omega
  rw [hd_eq]
  subst hd
  clear hmn hd_eq
  induction d with
  | zero =>
    simp
  | succ k ih =>
    have hσ : (((m + (k + 1 : ℕ) : ℤ) : ℝ)) = integers.σ (((m + (k : ℕ) : ℤ) : ℝ)) := by
      rw [sigma_integers]
      push_cast
      ring
    rw [hσ, integers.deltaExp_sigma hreg (intCast_mem_integers (m + k)) (intCast_mem_integers m),
      mu_integers, one_smul, ih, pow_succ']

/-- On `T = ℤ`, for `1 + a ≠ 0` and arbitrary `m, n : ℤ`, `e_a(n, m) = (1 + a) ^ (n - m)`
(Bohner & Peterson, Example 2.35). -/
theorem integers_deltaExp_const_zpow {a : ℂ} (ha : 1 + a ≠ 0) (m n : ℤ) :
    integers.deltaExp (fun _ ↦ a) (n : ℝ) (m : ℝ) = (1 + a) ^ (n - m) := by
  rcases le_total m n with hmn | hnm
  · rw [integers_deltaExp_const ha hmn, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hmn)]
  · rw [← integers.deltaExp_inv (fun _ ↦ a) (m : ℝ) (n : ℝ),
      integers_deltaExp_const ha hnm, ← zpow_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr hnm), ← zpow_neg, neg_sub]

end Examples

end TimeScale
