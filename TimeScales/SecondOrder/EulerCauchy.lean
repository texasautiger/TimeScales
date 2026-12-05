/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SecondOrder.HyperTrigII

/-!
# Euler–Cauchy equations (Bohner & Peterson, §3.7)

On a time scale `T ⊆ (0, ∞)` we consider (3.35) `t σ(t) y^ΔΔ + a t y^Δ + b y = 0`.
Dividing by `t σ(t) > 0`, this is `L₂ y = 0` with `p(t) = a / σ(t)` and
`q(t) = b / (t σ(t))`; we state the results in that form.

## Main statements

* `TimeScale.SecondOrder.eulerCauchy_fundamental` (Theorem 3.63).
* `TimeScale.SecondOrder.eulerCauchy_double_root` (Theorem 3.66).
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SecondOrder

open TimeScale

variable {T : TimeScale}

theorem hasDeltaDerivAt_ofReal (t : ℝ) : T.HasDeltaDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  intro ε hε
  refine Eventually.of_forall fun s ↦ ?_
  simp only [Complex.real_smul, mul_one, Complex.ofReal_sub, sub_self, norm_zero]
  positivity

/-- On `T ⊆ (0, ∞)`, `(c/t)^Δ = -c/(t σ(t))`. -/
theorem hasDeltaDerivAt_const_div (hT : ∀ t ∈ T, 0 < t) (c : ℂ) {t : ℝ} (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s : ℝ ↦ c / (s : ℂ)) (-c / ((t : ℂ) * T.σ t)) t := by
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hT t ht).ne'
  have h1 : (T.σ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hT _ (T.sigma_mem ht)).ne'
  have h := (T.hasDeltaDerivAt_const c t).div (hasDeltaDerivAt_ofReal t) ht h0 h1
  convert h using 1
  ring

theorem isRdContinuous_const_div (hT : ∀ t ∈ T, 0 < t) (c : ℂ) :
    T.IsRdContinuous (fun s : ℝ ↦ c / (s : ℂ)) :=
  IsRdContinuous.of_continuousOn (continuousOn_const.div Complex.continuous_ofReal.continuousOn
    fun s hs ↦ Complex.ofReal_ne_zero.mpr (hT s hs).ne')

theorem sigma_eq_add_mu (t : ℝ) : (T.σ t : ℂ) = t + T.μ t := by
  simp only [TimeScale.μ]
  push_cast
  ring

/-- **Theorem 3.63.** Let `T ⊆ (0, ∞)` and assume the regressivity condition (3.36)
`t σ(t) - a t μ(t) + b μ²(t) ≠ 0` on `T^κ`. If the characteristic equation (3.37)
`λ² + (a - 1)λ + b = 0` has distinct roots `λ₁ ≠ λ₂` with `λᵢ/t ∈ ℛ`, then
`e_{λ₁/t}(·, t₀)` and `e_{λ₂/t}(·, t₀)` form a fundamental system of (3.35). -/
theorem eulerCauchy_fundamental {a b l₁ l₂ : ℂ} (hT : ∀ t ∈ T, 0 < t)
    (_hreg : ∀ t ∈ T.kappa,
      (t : ℂ) * T.σ t - a * t * T.μ t + b * (T.μ t : ℂ) ^ 2 ≠ 0)
    (hsum : l₁ + l₂ = 1 - a) (hprod : l₁ * l₂ = b) (hne : l₁ ≠ l₂)
    (hl₁ : T.IsRegressive (fun t ↦ l₁ / t)) (hl₂ : T.IsRegressive (fun t ↦ l₂ / t)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) :
    IsFundamentalSystem T (fun t ↦ a / T.σ t) (fun t ↦ b / (t * T.σ t))
      (fun t ↦ T.deltaExp (fun s ↦ l₁ / s) t t₀) (fun t ↦ T.deltaExp (fun s ↦ l₂ / s) t t₀) := by
  have hsol : ∀ l : ℂ, T.IsRegressive (fun t ↦ l / t) → l ^ 2 + (a - 1) * l + b = 0 →
      IsSolution T (fun t ↦ a / T.σ t) (fun t ↦ b / (t * T.σ t)) 0
        (fun t ↦ T.deltaExp (fun s ↦ l / s) t t₀) := fun l hl hchar ↦ by
    refine isSolution_of_hasDeltaDerivAt
      (y' := fun t ↦ l / t * T.deltaExp (fun s ↦ l / s) t t₀)
      (y'' := fun t ↦ -l / ((t : ℂ) * T.σ t) * T.deltaExp (fun s ↦ l / s) t t₀ +
        l / T.σ t * (l / t * T.deltaExp (fun s ↦ l / s) t t₀))
      (fun t ht ↦ T.hasDeltaDerivAt_deltaExp hl ht₀ ht.1)
      (fun t ht ↦ (hasDeltaDerivAt_const_div hT l ht.1.1).mul
        (T.hasDeltaDerivAt_deltaExp hl ht₀ ht.1.1) ht.1.1) fun t _ ↦ ?_
    simp only [Pi.zero_apply]
    linear_combination (T.deltaExp (fun s ↦ l / s) t t₀ / ((t : ℂ) * T.σ t)) * hchar
  refine ⟨hsol l₁ hl₁ (by linear_combination l₁ * hsum - hprod),
    hsol l₂ hl₂ (by linear_combination l₂ * hsum - hprod), fun t ht ↦ ?_⟩
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hT t ht.1).ne'
  rw [wronskian, (T.hasDeltaDerivAt_deltaExp hl₁ ht₀ ht.1).deltaDeriv_eq ht,
    (T.hasDeltaDerivAt_deltaExp hl₂ ht₀ ht.1).deltaDeriv_eq ht]
  have : T.deltaExp (fun s ↦ l₁ / s) t t₀ * (l₂ / t * T.deltaExp (fun s ↦ l₂ / s) t t₀) -
      l₁ / t * T.deltaExp (fun s ↦ l₁ / s) t t₀ * T.deltaExp (fun s ↦ l₂ / s) t t₀ =
      (l₂ - l₁) * (t : ℂ)⁻¹ *
        (T.deltaExp (fun s ↦ l₁ / s) t t₀ * T.deltaExp (fun s ↦ l₂ / s) t t₀) := by
    ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne.symm) (inv_ne_zero h0))
    (mul_ne_zero (T.deltaExp_ne_zero _ _ _) (T.deltaExp_ne_zero _ _ _))

/-- **Theorem 3.66.** Let `T ⊆ (0, ∞)`, `α ∈ ℝ`, `t₀ ∈ T`, and assume (3.39)
`t σ(t) + (2α - 1) t μ(t) + α² μ²(t) ≠ 0` on `T^κ`. Then a general solution of (3.40)
`t σ(t) y^ΔΔ + (1 - 2α) t y^Δ + α² y = 0` is
`y(t) = c₁ e_{α/t}(t, t₀) + c₂ e_{α/t}(t, t₀) ∫_{t₀}^t 1/(τ + αμ(τ)) Δτ`. -/
theorem eulerCauchy_double_root {α : ℝ} (hT : ∀ t ∈ T, 0 < t)
    (hreg : ∀ t ∈ T.kappa,
      t * T.σ t + (2 * α - 1) * t * T.μ t + α ^ 2 * T.μ t ^ 2 ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsFundamentalSystem T (fun t ↦ ((1 - 2 * α) / T.σ t : ℝ)) (fun t ↦ (α ^ 2 / (t * T.σ t) : ℝ))
      (fun t ↦ T.deltaExp (fun s ↦ ((α / s : ℝ) : ℂ)) t t₀)
      (fun t ↦ T.deltaExp (fun s ↦ ((α / s : ℝ) : ℂ)) t t₀ *
        T.deltaIntegral (fun τ ↦ ((1 / (τ + α * T.μ τ) : ℝ) : ℂ)) t₀ t) := by
  have e1 : (fun s ↦ ((α / s : ℝ) : ℂ)) = fun s : ℝ ↦ (α : ℂ) / (s : ℂ) := by
    funext s; push_cast; ring
  have e2 : (fun τ ↦ ((1 / (τ + α * T.μ τ) : ℝ) : ℂ)) =
      fun τ : ℝ ↦ 1 / ((τ : ℂ) + α * T.μ τ) := by
    funext τ; push_cast; ring
  have e3 : (fun t ↦ (((1 - 2 * α) / T.σ t : ℝ) : ℂ)) = fun t : ℝ ↦ (1 - 2 * α) / (T.σ t : ℂ) := by
    funext t; push_cast; ring
  have e4 : (fun t ↦ ((α ^ 2 / (t * T.σ t) : ℝ) : ℂ)) =
      fun t : ℝ ↦ (α : ℂ) ^ 2 / ((t : ℂ) * T.σ t) := by
    funext t; push_cast; ring
  rw [e1, e2, e3, e4]
  -- `t + αμ(t) ≠ 0` on `T`
  have hK : ∀ t ∈ T, (t : ℂ) + α * T.μ t ≠ 0 := by
    intro t ht
    have hK' : t + α * T.μ t ≠ 0 := by
      by_cases hk : t ∈ T.kappa
      · intro h0
        apply hreg t hk
        have hσ : T.σ t = t + T.μ t := by simp only [TimeScale.μ]; ring
        rw [hσ]
        linear_combination (t + α * T.μ t) * h0
      · have hσ : T.σ t = t :=
          T.sigma_eq_self_of_isGreatest (by by_contra h; exact hk ⟨ht, fun h' ↦ h h'.1⟩)
        have hμ : T.μ t = 0 := (T.mu_eq_zero_iff t).mpr hσ
        rw [hμ, mul_zero, add_zero]
        exact (hT t ht).ne'
    exact_mod_cast hK'
  have h0 : ∀ t ∈ T, (t : ℂ) ≠ 0 := fun t ht ↦ Complex.ofReal_ne_zero.mpr (hT t ht).ne'
  have hrd := isRdContinuous_const_div hT (α : ℂ)
  have hreg' : T.IsRegressive (fun s ↦ (α : ℂ) / (s : ℂ)) := ⟨hrd, fun t ht h ↦ hK t ht.1 (by
    rw [Complex.real_smul] at h
    have := h0 t ht.1
    field_simp at h
    linear_combination h)⟩
  set E : ℝ → ℂ := fun t ↦ T.deltaExp (fun s ↦ (α : ℂ) / (s : ℂ)) t t₀ with hEdef
  set J : ℝ → ℂ := fun t ↦ T.deltaIntegral (fun τ ↦ 1 / ((τ : ℂ) + α * T.μ τ)) t₀ t with hJdef
  have hE : ∀ t ∈ T, T.HasDeltaDerivAt E ((α : ℂ) / t * E t) t := fun t ht ↦
    T.hasDeltaDerivAt_deltaExp hreg' ht₀ ht
  have hJrd : T.IsRdContinuous (fun τ ↦ 1 / ((τ : ℂ) + α * T.μ τ)) :=
    (isRdContinuous_div_one_add_mu (isRdContinuous_const_div hT 1) hrd).congr fun τ hτ ↦ by
      have := h0 τ hτ
      have := hK τ hτ
      field_simp
  have hJ : ∀ t ∈ T, T.HasDeltaDerivAt J (1 / ((t : ℂ) + α * T.μ t)) t := fun t ht ↦
    T.hasDeltaDerivAt_deltaIntegral hJrd ht₀ ht
  have hy₂ : ∀ t ∈ T, T.HasDeltaDerivAt (fun s ↦ E s * J s)
      ((α : ℂ) / t * (E t * J t) + 1 / t * E t) t := fun t ht ↦ by
    have h := (hE t ht).mul (hJ t ht) ht
    convert h using 1
    rw [show E (T.σ t) = (1 + (T.μ t : ℂ) * ((α : ℂ) / t)) * E t from by
      have := T.deltaExp_sigma hreg' ht ht₀
      rwa [Complex.real_smul] at this]
    have := h0 t ht
    have := hK t ht
    field_simp
  have hs₁ : IsSolution T (fun t ↦ (1 - 2 * (α : ℂ)) / T.σ t)
      (fun t ↦ (α : ℂ) ^ 2 / ((t : ℂ) * T.σ t)) 0 E := by
    refine isSolution_of_hasDeltaDerivAt (y' := fun t ↦ (α : ℂ) / t * E t)
      (y'' := fun t ↦ -(α : ℂ) / ((t : ℂ) * T.σ t) * E t + α / T.σ t * (α / t * E t))
      (fun t ht ↦ hE t ht.1)
      (fun t ht ↦ (hasDeltaDerivAt_const_div hT α ht.1.1).mul (hE t ht.1.1) ht.1.1)
      fun t _ ↦ ?_
    simp only [Pi.zero_apply]
    ring
  have hs₂ : IsSolution T (fun t ↦ (1 - 2 * (α : ℂ)) / T.σ t)
      (fun t ↦ (α : ℂ) ^ 2 / ((t : ℂ) * T.σ t)) 0 (fun s ↦ E s * J s) := by
    refine isSolution_of_hasDeltaDerivAt
      (y' := fun t ↦ (α : ℂ) / t * (E t * J t) + 1 / t * E t)
      (y'' := fun t ↦ (-(α : ℂ) / ((t : ℂ) * T.σ t) * (E t * J t) +
          α / T.σ t * ((α : ℂ) / t * (E t * J t) + 1 / t * E t)) +
        (-1 / ((t : ℂ) * T.σ t) * E t + 1 / T.σ t * ((α : ℂ) / t * E t)))
      (fun t ht ↦ hy₂ t ht.1)
      (fun t ht ↦ ((hasDeltaDerivAt_const_div hT α ht.1.1).mul (hy₂ t ht.1.1) ht.1.1).add
        ((hasDeltaDerivAt_const_div hT 1 ht.1.1).mul (hE t ht.1.1) ht.1.1)) fun t _ ↦ ?_
    simp only [Pi.zero_apply]
    ring
  refine ⟨hs₁, hs₂, fun t ht ↦ ?_⟩
  rw [wronskian, (hE t ht.1).deltaDeriv_eq ht, (hy₂ t ht.1).deltaDeriv_eq ht]
  have : E t * ((α : ℂ) / t * (E t * J t) + 1 / t * E t) - (α : ℂ) / t * E t * (E t * J t) =
      (t : ℂ)⁻¹ * (E t * E t) := by ring
  rw [this]
  exact mul_ne_zero (inv_ne_zero (h0 t ht.1))
    (mul_ne_zero (T.deltaExp_ne_zero _ _ _) (T.deltaExp_ne_zero _ _ _))

end TimeScale.SecondOrder
