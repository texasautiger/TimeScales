/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Exponential
public import TimeScales.Taylor

/-!
# First-Order Linear Dynamic Equations and Variation of Constants

This file formalizes Sections 2.3 and 2.4 (plus Gronwall's inequality on time scales) of
Martin Bohner and Allan Peterson, *Dynamic Equations on Time Scales: An Introduction with
Applications* (Birkhäuser, 2001).

## Main results

* **Theorem 2.77 (Variation of Constants for `y^Δ = p(t) y + f(t)`)**:
  - `TimeScale.hasDeltaDerivAt_variationOfConstants`: the function
    `y(t) = e_p(t, t₀) y₀ + ∫_{t₀}^t e_p(t, σ(τ)) f(τ) Δτ` satisfies `y^Δ = p y + f` on `T`
    and `y(t₀) = y₀`.
  - `TimeScale.eq_variationOfConstants_of_hasDeltaDerivAt`: uniqueness of the IVP solution.
* **Theorem 2.74 (Variation of Constants for the adjoint form `y^Δ = -p(t) y^σ + f(t)`)**:
  - `TimeScale.hasDeltaDerivAt_variationOfConstants_adjoint`: the function
    `y(t) = e_{⊖ p}(t, t₀) y₀ + ∫_{t₀}^t e_{⊖ p}(t, τ) f(τ) Δτ` satisfies `y^Δ = -p y^σ + f`
    on `T` and `y(t₀) = y₀`.
  - `TimeScale.eq_variationOfConstants_adjoint_of_hasDeltaDerivAt`: uniqueness of the IVP solution.
* **Real-valued versions** (`hasDeltaDerivAt_variationOfConstantsReal`,
  `eq_variationOfConstantsReal_of_hasDeltaDerivAt`).
* **Terminal-value formulas** `variationOfConstantsBackward` and
  `variationOfConstantsBackwardReal`, together with existence and uniqueness.
* **Exponential and Duhamel bounds**: a reciprocal-rate bound for the
  constant-coefficient exponential kernel, and compact-interval boundedness
  and nonnegativity of the Duhamel weight.
  The terminal-value `IsCrdDelta` results additionally require jumps at points of
  `T^{κ²}` to stay in `T^κ`. Without such a condition, truncation can turn a
  right-scattered point into a right-dense endpoint where an rd-continuous
  derivative has a jump.
* **Gronwall's Inequality on Time Scales** (Theorem 6.4):
  - `TimeScale.gronwall`: if `y, f, p ∈ C_rd(T, ℝ)` with `p ≥ 0` on `T` and
    `y(t) ≤ f(t) + ∫_{t₀}^t p(τ) y(τ) Δτ` for `t ≥ t₀`, then
    `y(t) ≤ f(t) + ∫_{t₀}^t e_p(t, σ(τ)) p(τ) f(τ) Δτ`.
  - `TimeScale.gronwall_const`: special case `f(t) = c`, giving `y(t) ≤ c * e_p(t, t₀)`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

/-! ### First-order operators and Lagrange's identity -/

/-- First-order linear dynamic operator (Definition 2.64). -/
noncomputable def L₁ (T : TimeScale) (p y : ℝ → ℂ) (t : ℝ) : ℂ :=
  T.deltaDeriv y t - p t * y t

/-- Adjoint first-order linear dynamic operator (Definition 2.65). -/
noncomputable def L₁Adjoint (T : TimeScale) (p x : ℝ → ℂ) (t : ℝ) : ℂ :=
  T.deltaDeriv x t + p t * x (T.σ t)

/-- **Theorem 2.68 (First-order Lagrange identity).** -/
theorem firstOrder_lagrange_identity (T : TimeScale) {p x y : ℝ → ℂ} {t : ℝ}
    (ht : t ∈ T.kappa)
    (hx : T.DeltaDifferentiableAt x t) (hy : T.DeltaDifferentiableAt y t) :
    x (T.σ t) * L₁ T p y t + y t * L₁Adjoint T p x t =
      T.deltaDeriv (fun s ↦ x s * y s) t := by
  have hprod := (hx.hasDeltaDerivAt).mul (hy.hasDeltaDerivAt) ht.1
  calc
    x (T.σ t) * L₁ T p y t + y t * L₁Adjoint T p x t =
        T.deltaDeriv x t * y t + x (T.σ t) * T.deltaDeriv y t := by
          dsimp [L₁, L₁Adjoint]
          ring
    _ = T.deltaDeriv (fun s ↦ x s * y s) t := (hprod.deltaDeriv_eq ht).symm

/-- **Corollary 2.69**: solutions of the first-order equation and its adjoint
have constant product on the time scale. -/
theorem firstOrder_lagrange_constant (T : TimeScale) {p x y : ℝ → ℂ}
    (hx : ∀ t ∈ T.kappa, T.DeltaDifferentiableAt x t)
    (hy : ∀ t ∈ T.kappa, T.DeltaDifferentiableAt y t)
    (hLx : ∀ t ∈ T.kappa, L₁Adjoint T p x t = 0)
    (hLy : ∀ t ∈ T.kappa, L₁ T p y t = 0)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    x a * y a = x b * y b := by
  apply T.eq_of_hasDeltaDerivAt_zero ha hb
  intro t ht
  have hlag := firstOrder_lagrange_identity T (p := p) ht (hx t ht) (hy t ht)
  have hvalue : T.deltaDeriv (fun s ↦ x s * y s) t = 0 := by
    rw [hLx t ht, hLy t ht] at hlag
    simpa [L₁, L₁Adjoint] using hlag.symm
  have hprod := ((hx t ht).hasDeltaDerivAt).mul ((hy t ht).hasDeltaDerivAt) ht.1
  have hcoeff : T.deltaDeriv x t * y t + x (T.σ t) * T.deltaDeriv y t = 0 := by
    rw [← hprod.deltaDeriv_eq ht, hvalue]
  rw [hcoeff] at hprod
  simpa using hprod

/-! ### Variation of Constants for `y^Δ = p(t) y + f(t)` (Theorem 2.77) -/

section ComplexLinear

variable (T : TimeScale) {p f : ℝ → ℂ}

/-- The variation-of-constants solution formula for `y^Δ = p(t) y + f(t)`, `y(t₀) = y₀`
(Bohner & Peterson, Theorem 2.77):
`y(t) = e_p(t, t₀) * y₀ + ∫_{t₀}^t e_p(t, σ(τ)) * f(τ) Δτ`. -/
noncomputable def variationOfConstants (p f : ℝ → ℂ) (t₀ : ℝ) (y₀ : ℂ) (t : ℝ) : ℂ :=
  T.deltaExp p t t₀ * y₀ +
    T.deltaIntegral (fun τ ↦ T.deltaExp p t (T.σ τ) * f τ) t₀ t

@[simp]
theorem variationOfConstants_self (p f : ℝ → ℂ) (t₀ : ℝ) (y₀ : ℂ) :
    T.variationOfConstants p f t₀ y₀ t₀ = y₀ := by
  simp [variationOfConstants]

/-- Factored form of the variation-of-constants formula:
`y(t) = e_p(t, t₀) * (y₀ + ∫_{t₀}^t e_p(t₀, σ(τ)) * f(τ) Δτ)`. -/
theorem variationOfConstants_eq_mul (hp : T.IsRdContinuous p) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ T) (ht : t ∈ T) (y₀ : ℂ) :
    T.variationOfConstants p f t₀ y₀ t =
      T.deltaExp p t t₀ *
        (y₀ + T.deltaIntegral (fun τ ↦ T.deltaExp p t₀ (T.σ τ) * f τ) t₀ t) := by
  unfold variationOfConstants
  rw [mul_add, ← T.deltaIntegral_const_mul]
  congr 1
  refine T.deltaIntegral_congr_on (fun τ hτ ↦ ?_) t₀ t
  rw [← mul_assoc, T.deltaExp_mul_deltaExp hp ht ht₀ (T.sigma_mem hτ)]

/-- **Theorem 2.77 (Existence)**: For `p ∈ ℛ(T, ℂ)` and `f ∈ C_rd(T, ℂ)`, the variation of
constants formula satisfies `y^Δ(t) = p(t) * y(t) + f(t)` at every `t ∈ T`. -/
theorem hasDeltaDerivAt_variationOfConstants (hp : T.IsRegressive p) (hf : T.IsRdContinuous f)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) (y₀ : ℂ) :
    T.HasDeltaDerivAt (T.variationOfConstants p f t₀ y₀)
      (p t * T.variationOfConstants p f t₀ y₀ t + f t) t := by
  let g : ℝ → ℂ := fun τ ↦ T.deltaExp p t₀ (T.σ τ) * f τ
  have hg_rd : T.IsRdContinuous g :=
    ((IsRdContinuous.of_continuousOn (T.continuousOn_deltaExp_second hp ht₀)).sigmaComp).mul hf
  let u : ℝ → ℂ := fun s ↦ y₀ + T.deltaIntegral g t₀ s
  have hu_deriv : T.HasDeltaDerivAt u (g t) t := by
    simpa only [zero_add] using
      (T.hasDeltaDerivAt_const y₀ t).add (T.hasDeltaDerivAt_deltaIntegral hg_rd ht₀ ht)
  have hprod := (T.hasDeltaDerivAt_deltaExp hp ht₀ ht).mul hu_deriv ht
  have hcongr : ∀ s ∈ T, T.deltaExp p s t₀ * u s = T.variationOfConstants p f t₀ y₀ s :=
    fun s hs ↦ (T.variationOfConstants_eq_mul hp.rdContinuous ht₀ hs y₀).symm
  have hd := hprod.congr ht hcongr
  have hval : p t * T.deltaExp p t t₀ * u t + T.deltaExp p (T.σ t) t₀ * g t =
      p t * T.variationOfConstants p f t₀ y₀ t + f t := by
    rw [T.variationOfConstants_eq_mul hp.rdContinuous ht₀ ht y₀]
    dsimp only [g]
    have hcancel : T.deltaExp p (T.σ t) t₀ * T.deltaExp p t₀ (T.σ t) = 1 := by
      rw [← T.deltaExp_inv p (T.σ t) t₀, mul_inv_cancel₀ (T.deltaExp_ne_zero p (T.σ t) t₀)]
    calc p t * T.deltaExp p t t₀ * u t + T.deltaExp p (T.σ t) t₀ * (T.deltaExp p t₀ (T.σ t) * f t)
        = p t * (T.deltaExp p t t₀ * u t) +
            (T.deltaExp p (T.σ t) t₀ * T.deltaExp p t₀ (T.σ t)) * f t := by ring
      _ = p t * (T.deltaExp p t t₀ * u t) + f t := by rw [hcancel, one_mul]
  rwa [hval] at hd

/-- **Theorem 2.77 (Uniqueness)**: Every solution `y : ℝ → ℂ` of `y^Δ(t) = p(t) y(t) + f(t)` on
`T^κ` is given on `T` by the variation-of-constants formula. -/
theorem eq_variationOfConstants_of_hasDeltaDerivAt (hp : T.IsRegressive p)
    (hf : T.IsRdContinuous f) {y : ℝ → ℂ}
    (hy : ∀ s ∈ T.kappa, T.HasDeltaDerivAt y (p s * y s + f s) s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    y t = T.variationOfConstants p f t₀ (y t₀) t := by
  let w : ℝ → ℂ := fun s ↦ y s - T.variationOfConstants p f t₀ (y t₀) s
  have hw : ∀ s ∈ T.kappa, T.HasDeltaDerivAt w (p s * w s) s := by
    intro s hs
    have hd := (hy s hs).sub (T.hasDeltaDerivAt_variationOfConstants hp hf ht₀ hs.1 (y t₀))
    convert hd using 1
    dsimp only [w]
    ring
  have hzero := T.eq_mul_deltaExp_of_hasDeltaDerivAt hp hw ht ht₀
  have hwt₀ : w t₀ = 0 := by simp [w]
  rw [hwt₀, zero_mul] at hzero
  exact sub_eq_zero.mp hzero

/-- Variation of constants with terminal data at `b`. -/
noncomputable def variationOfConstantsBackward (p f : ℝ → ℂ) (b : ℝ) (y_b : ℂ)
    (t : ℝ) : ℂ :=
  T.deltaExp p t b * y_b -
    T.deltaIntegral (fun s ↦ T.deltaExp p t (T.σ s) * f s) t b

theorem variationOfConstantsBackward_eq (p f : ℝ → ℂ) (b : ℝ) (y_b : ℂ) (t : ℝ) :
    T.variationOfConstantsBackward p f b y_b t = T.variationOfConstants p f b y_b t := by
  unfold variationOfConstantsBackward variationOfConstants
  rw [T.deltaIntegral_symm _ t b]
  rfl

@[simp]
theorem variationOfConstantsBackward_self (p f : ℝ → ℂ) (b : ℝ) (y_b : ℂ) :
    T.variationOfConstantsBackward p f b y_b b = y_b := by
  simp [variationOfConstantsBackward]

theorem hasDeltaDerivAt_variationOfConstantsBackward (hp : T.IsRegressive p)
    (hf : T.IsRdContinuous f) {b t : ℝ} (hb : b ∈ T) (ht : t ∈ T) (y_b : ℂ) :
    T.HasDeltaDerivAt (T.variationOfConstantsBackward p f b y_b)
      (p t * T.variationOfConstantsBackward p f b y_b t + f t) t := by
  have heq : T.variationOfConstantsBackward p f b y_b = T.variationOfConstants p f b y_b :=
    funext (T.variationOfConstantsBackward_eq p f b y_b)
  rw [heq]
  exact T.hasDeltaDerivAt_variationOfConstants hp hf hb ht y_b

theorem eq_variationOfConstantsBackward_of_hasDeltaDerivAt (hp : T.IsRegressive p)
    (hf : T.IsRdContinuous f) {y : ℝ → ℂ}
    (hy : ∀ s ∈ T.kappa, T.HasDeltaDerivAt y (p s * y s + f s) s)
    {b t : ℝ} (hb : b ∈ T) (ht : t ∈ T) :
    y t = T.variationOfConstantsBackward p f b (y b) t := by
  rw [variationOfConstantsBackward_eq]
  exact T.eq_variationOfConstants_of_hasDeltaDerivAt hp hf hy hb ht

/-- The terminal-value solution has an rd-continuous delta derivative on the
truncated time scale when jumps there remain in the original kappa set. -/
theorem isCrdDelta_variationOfConstantsBackward (hp : T.IsRegressive p)
    (hf : T.IsRdContinuous f) {b : ℝ} (hb : b ∈ T) (y_b : ℂ)
    (hσ : ∀ t ∈ kappaN T 2, T.σ t ∈ T.kappa) :
    T.IsCrdDelta (T.variationOfConstantsBackward p f b y_b) := by
  let y := T.variationOfConstantsBackward p f b y_b
  have hy : ∀ t ∈ T, T.HasDeltaDerivAt y (p t * y t + f t) t :=
    fun t ht ↦ T.hasDeltaDerivAt_variationOfConstantsBackward hp hf hb ht y_b
  have hy_rd : T.IsRdContinuous y :=
    IsRdContinuous.of_continuousOn (fun t ht ↦ (hy t ht).continuousWithinAt ht)
  refine ⟨fun t ht ↦ (hy t ht.1).deltaDifferentiableAt, fun hκ ↦ ?_⟩
  apply ((hp.rdContinuous.mul hy_rd).add hf).kappaScale hκ hσ |>.congr
  intro t ht
  have htk : t ∈ T.kappa := T.kappaN_one ▸ ht
  exact ((hy t htk.1).deltaDeriv_eq htk).symm

/-! ### Adjoint Form `y^Δ = -p(t) y^σ + f(t)` (Theorem 2.74) -/

/-- The variation-of-constants formula for the adjoint equation `y^Δ = -p(t) y^σ + f(t)`,
`y(t₀) = y₀` (Bohner & Peterson, Theorem 2.74):
`y(t) = e_{⊖ p}(t, t₀) * y₀ + ∫_{t₀}^t e_{⊖ p}(t, τ) * f(τ) Δτ`. -/
noncomputable def variationOfConstantsAdjoint (p f : ℝ → ℂ) (t₀ : ℝ) (y₀ : ℂ) (t : ℝ) : ℂ :=
  T.deltaExp (T.circleMinus p) t t₀ * y₀ +
    T.deltaIntegral (fun τ ↦ T.deltaExp (T.circleMinus p) t τ * f τ) t₀ t

@[simp]
theorem variationOfConstantsAdjoint_self (p f : ℝ → ℂ) (t₀ : ℝ) (y₀ : ℂ) :
    T.variationOfConstantsAdjoint p f t₀ y₀ t₀ = y₀ := by
  simp [variationOfConstantsAdjoint]

theorem variationOfConstantsAdjoint_eq_mul (hp : T.IsRegressive p) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ T) (ht : t ∈ T) (y₀ : ℂ) :
    T.variationOfConstantsAdjoint p f t₀ y₀ t =
      T.deltaExp p t₀ t *
        (y₀ + T.deltaIntegral (fun τ ↦ T.deltaExp p τ t₀ * f τ) t₀ t) := by
  unfold variationOfConstantsAdjoint
  rw [T.deltaExp_circleMinus_eq_swap hp ht ht₀, mul_add, ← T.deltaIntegral_const_mul]
  congr 1
  refine T.deltaIntegral_congr_on (fun τ hτ ↦ ?_) t₀ t
  rw [T.deltaExp_circleMinus_eq_swap hp ht hτ, ← mul_assoc,
    mul_comm (T.deltaExp p t₀ t), T.deltaExp_mul_deltaExp hp.rdContinuous hτ ht₀ ht]

/-- **Theorem 2.74 (Existence)**: For `p ∈ ℛ(T, ℂ)` and `f ∈ C_rd(T, ℂ)`, the adjoint variation
of constants formula satisfies `y^Δ(t) = -p(t) * y(σ(t)) + f(t)` at every `t ∈ T`. -/
theorem hasDeltaDerivAt_variationOfConstantsAdjoint (hp : T.IsRegressive p)
    (hf : T.IsRdContinuous f) {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) (y₀ : ℂ) :
    T.HasDeltaDerivAt (T.variationOfConstantsAdjoint p f t₀ y₀)
      (-p t * T.variationOfConstantsAdjoint p f t₀ y₀ (T.σ t) + f t) t := by
  let g : ℝ → ℂ := fun τ ↦ T.deltaExp p τ t₀ * f τ
  have hg_rd : T.IsRdContinuous g :=
    (IsRdContinuous.of_continuousOn (T.continuousOn_deltaExp hp ht₀)).mul hf
  let v : ℝ → ℂ := fun s ↦ y₀ + T.deltaIntegral g t₀ s
  have hv_deriv : T.HasDeltaDerivAt v (g t) t := by
    simpa only [zero_add] using
      (T.hasDeltaDerivAt_const y₀ t).add (T.hasDeltaDerivAt_deltaIntegral hg_rd ht₀ ht)
  have hprod := (T.hasDeltaDerivAt_deltaExp_second hp ht₀ ht).mul' hv_deriv ht
  have hcongr : ∀ s ∈ T, T.deltaExp p t₀ s * v s = T.variationOfConstantsAdjoint p f t₀ y₀ s :=
    fun s hs ↦ (T.variationOfConstantsAdjoint_eq_mul hp ht₀ hs y₀).symm
  have hd := hprod.congr ht hcongr
  have hval : T.deltaExp p t₀ t * g t + (-p t * T.deltaExp p t₀ (T.σ t)) * v (T.σ t) =
      -p t * T.variationOfConstantsAdjoint p f t₀ y₀ (T.σ t) + f t := by
    rw [T.variationOfConstantsAdjoint_eq_mul hp ht₀ (T.sigma_mem ht) y₀]
    dsimp only [g]
    have hcancel : T.deltaExp p t₀ t * T.deltaExp p t t₀ = 1 := by
      rw [← T.deltaExp_inv p t t₀, inv_mul_cancel₀ (T.deltaExp_ne_zero p t t₀)]
    calc T.deltaExp p t₀ t * (T.deltaExp p t t₀ * f t) +
          (-p t * T.deltaExp p t₀ (T.σ t)) * v (T.σ t)
        = -p t * (T.deltaExp p t₀ (T.σ t) * v (T.σ t)) +
            (T.deltaExp p t₀ t * T.deltaExp p t t₀) * f t := by ring
      _ = -p t * (T.deltaExp p t₀ (T.σ t) * v (T.σ t)) + f t := by rw [hcancel, one_mul]
  rwa [hval] at hd

/-- **Theorem 2.74 (Uniqueness)**: Every solution `y : ℝ → ℂ` of `y^Δ(t) = -p(t) y(σ(t)) + f(t)`
on `T^κ` is given on `T` by `variationOfConstantsAdjoint`. -/
theorem eq_variationOfConstantsAdjoint_of_hasDeltaDerivAt (hp : T.IsRegressive p)
    (hf : T.IsRdContinuous f) {y : ℝ → ℂ}
    (hy : ∀ s ∈ T.kappa, T.HasDeltaDerivAt y (-p s * y (T.σ s) + f s) s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    y t = T.variationOfConstantsAdjoint p f t₀ (y t₀) t := by
  let w : ℝ → ℂ := fun s ↦ y s - T.variationOfConstantsAdjoint p f t₀ (y t₀) s
  have hw : ∀ s ∈ T.kappa, T.HasDeltaDerivAt w (-p s * w (T.σ s)) s := by
    intro s hs
    have hd := (hy s hs).sub (T.hasDeltaDerivAt_variationOfConstantsAdjoint hp hf ht₀ hs.1 (y t₀))
    convert hd using 1
    dsimp only [w]
    ring
  -- By Product Rule II, `(e_p(·, t₀) * w)^Δ = 0`.
  have hzero : ∀ s ∈ T.kappa,
      T.HasDeltaDerivAt (fun u ↦ T.deltaExp p u t₀ * w u) 0 s := by
    intro s hs
    have hm := (T.hasDeltaDerivAt_deltaExp hp ht₀ hs.1).mul' (hw s hs) hs.1
    convert hm using 1
    ring
  have heq := T.eq_of_hasDeltaDerivAt_zero ht ht₀ hzero
  have hwt₀ : w t₀ = 0 := by simp [w]
  rw [T.deltaExp_self, hwt₀, mul_zero] at heq
  have hwt : w t = 0 := (mul_eq_zero.mp heq).resolve_left (T.deltaExp_ne_zero p t t₀)
  exact sub_eq_zero.mp hwt

end ComplexLinear

/-! ### Real-Valued Variation of Constants and Gronwall's Inequality -/

section RealLinearAndGronwall

variable (T : TimeScale)

/-- Real-valued semigroup property: `e_p(t, u) * e_p(u, s) = e_p(t, s)`. -/
theorem deltaExpReal_mul_deltaExpReal {p : ℝ → ℝ} (hp : T.IsRegressive p)
    {t u s : ℝ} (ht : t ∈ T) (hu : u ∈ T) (hs : s ∈ T) :
    T.deltaExpReal p t u * T.deltaExpReal p u s = T.deltaExpReal p t s := by
  have hC := T.deltaExp_mul_deltaExp (T.isRegressive_ofReal hp).rdContinuous ht hu hs
  rw [← T.ofReal_deltaExpReal hp ht hu, ← T.ofReal_deltaExpReal hp hu hs,
    ← T.ofReal_deltaExpReal hp ht hs, ← Complex.ofReal_mul] at hC
  exact Complex.ofReal_injective hC

/-- Real-valued inversion: `(e_p(t, t₀))⁻¹ = e_p(t₀, t)`. -/
theorem deltaExpReal_inv {p : ℝ → ℝ} (hp : T.IsRegressive p)
    {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    (T.deltaExpReal p t t₀)⁻¹ = T.deltaExpReal p t₀ t := by
  have hC := T.deltaExp_inv (fun s ↦ (p s : ℂ)) t t₀
  rw [← T.ofReal_deltaExpReal hp ht ht₀, ← T.ofReal_deltaExpReal hp ht₀ ht,
    ← Complex.ofReal_inv] at hC
  exact Complex.ofReal_injective hC

/-- Real-valued `Δ`-derivative in the second argument:
`(u ↦ e_p(s, u))^Δ(t) = -p(t) * e_p(s, σ(t))`. -/
theorem hasDeltaDerivAt_deltaExpReal_second {p : ℝ → ℝ} (hp : T.IsRegressive p)
    {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun u ↦ T.deltaExpReal p s u) (-p t * T.deltaExpReal p s (T.σ t)) t := by
  have hd := T.hasDeltaDerivAt_deltaExp_second (T.isRegressive_ofReal hp) hs ht
  intro ε hε
  filter_upwards [hd ε hε, self_mem_nhdsWithin] with u hu _
  have h1 : (T.deltaExpReal p s (T.σ t) - T.deltaExpReal p s u) -
      (T.σ t - u) • (-p t * T.deltaExpReal p s (T.σ t)) =
      ((T.deltaExp (fun v ↦ (p v : ℂ)) s (T.σ t) - T.deltaExp (fun v ↦ (p v : ℂ)) s u) -
        (T.σ t - u) • (-(p t : ℂ) * T.deltaExp (fun v ↦ (p v : ℂ)) s (T.σ t))).re := by
    simp [deltaExpReal, Complex.real_smul,
      T.deltaExp_ofReal_im_eq_zero hp hs (T.sigma_mem ht)]
  rw [h1, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans hu

theorem continuousOn_deltaExpReal {p : ℝ → ℝ} (hp : T.IsRegressive p) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ContinuousOn (fun t ↦ T.deltaExpReal p t t₀) (T : Set ℝ) :=
  fun _ ht ↦ (T.hasDeltaDerivAt_deltaExpReal hp ht₀ ht).continuousWithinAt ht

theorem continuousOn_deltaExpReal_second {p : ℝ → ℝ} (hp : T.IsRegressive p)
    {s : ℝ} (hs : s ∈ T) :
    ContinuousOn (fun u ↦ T.deltaExpReal p s u) (T : Set ℝ) :=
  fun _ ht ↦ (T.hasDeltaDerivAt_deltaExpReal_second hp hs ht).continuousWithinAt ht

/-- Real-valued uniqueness of `y^Δ = p(t) y`: `y(t) = y(t₀) * e_p(t, t₀)`. -/
theorem eq_mul_deltaExpReal_of_hasDeltaDerivAt {p y : ℝ → ℝ} (hp : T.IsRegressive p)
    (hy : ∀ t ∈ T.kappa, T.HasDeltaDerivAt y (p t * y t) t)
    {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    y t = y t₀ * T.deltaExpReal p t t₀ := by
  have hzero : ∀ s ∈ T.kappa,
      T.HasDeltaDerivAt (fun u ↦ y u / T.deltaExpReal p u t₀) 0 s := by
    intro s hs
    have hq := (hy s hs).div (T.hasDeltaDerivAt_deltaExpReal hp ht₀ hs.1) hs.1
      (T.deltaExpReal_ne_zero hp hs.1 ht₀)
      (T.deltaExpReal_ne_zero hp (T.sigma_mem hs.1) ht₀)
    have hnum : (p s * y s * T.deltaExpReal p s t₀ - y s * (p s * T.deltaExpReal p s t₀)) /
        (T.deltaExpReal p s t₀ * T.deltaExpReal p (T.σ s) t₀) = 0 := by ring
    rwa [hnum] at hq
  have heq := T.eq_of_hasDeltaDerivAt_zero ht ht₀ hzero
  rw [T.deltaExpReal_self, div_one] at heq
  exact (div_eq_iff (T.deltaExpReal_ne_zero hp ht ht₀)).mp heq

/-- Real-valued variation-of-constants formula for `y^Δ = p(t) y + f(t)`, `y(t₀) = y₀`. -/
noncomputable def variationOfConstantsReal (p f : ℝ → ℝ) (t₀ y₀ t : ℝ) : ℝ :=
  T.deltaExpReal p t t₀ * y₀ +
    T.deltaIntegral (fun τ ↦ T.deltaExpReal p t (T.σ τ) * f τ) t₀ t

@[simp]
theorem variationOfConstantsReal_self (p f : ℝ → ℝ) (t₀ y₀ : ℝ) :
    T.variationOfConstantsReal p f t₀ y₀ t₀ = y₀ := by
  simp [variationOfConstantsReal]

theorem variationOfConstantsReal_eq_mul {p f : ℝ → ℝ} (hp : T.IsRegressive p)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) (y₀ : ℝ) :
    T.variationOfConstantsReal p f t₀ y₀ t =
      T.deltaExpReal p t t₀ *
        (y₀ + T.deltaIntegral (fun τ ↦ T.deltaExpReal p t₀ (T.σ τ) * f τ) t₀ t) := by
  unfold variationOfConstantsReal
  rw [mul_add, ← T.deltaIntegral_const_mul]
  congr 1
  refine T.deltaIntegral_congr_on (fun τ hτ ↦ ?_) t₀ t
  rw [← mul_assoc, T.deltaExpReal_mul_deltaExpReal hp ht ht₀ (T.sigma_mem hτ)]

/-- **Theorem 2.77 (Real Existence)**: For real `p ∈ ℛ(T, ℝ)` and `f ∈ C_rd(T, ℝ)`,
`variationOfConstantsReal` solves `y^Δ(t) = p(t) y(t) + f(t)`, `y(t₀) = y₀`. -/
theorem hasDeltaDerivAt_variationOfConstantsReal {p f : ℝ → ℝ} (hp : T.IsRegressive p)
    (hf : T.IsRdContinuous f) {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) (y₀ : ℝ) :
    T.HasDeltaDerivAt (T.variationOfConstantsReal p f t₀ y₀)
      (p t * T.variationOfConstantsReal p f t₀ y₀ t + f t) t := by
  let g : ℝ → ℝ := fun τ ↦ T.deltaExpReal p t₀ (T.σ τ) * f τ
  have hg_rd : T.IsRdContinuous g :=
    ((IsRdContinuous.of_continuousOn (T.continuousOn_deltaExpReal_second hp ht₀)).sigmaComp).mul hf
  let u : ℝ → ℝ := fun s ↦ y₀ + T.deltaIntegral g t₀ s
  have hu_deriv : T.HasDeltaDerivAt u (g t) t := by
    simpa only [zero_add] using
      (T.hasDeltaDerivAt_const y₀ t).add (T.hasDeltaDerivAt_deltaIntegral hg_rd ht₀ ht)
  have hprod := (T.hasDeltaDerivAt_deltaExpReal hp ht₀ ht).mul hu_deriv ht
  have hcongr : ∀ s ∈ T, T.deltaExpReal p s t₀ * u s = T.variationOfConstantsReal p f t₀ y₀ s :=
    fun s hs ↦ (T.variationOfConstantsReal_eq_mul hp ht₀ hs y₀).symm
  have hd := hprod.congr ht hcongr
  have hval : p t * T.deltaExpReal p t t₀ * u t + T.deltaExpReal p (T.σ t) t₀ * g t =
      p t * T.variationOfConstantsReal p f t₀ y₀ t + f t := by
    rw [T.variationOfConstantsReal_eq_mul hp ht₀ ht y₀]
    dsimp only [g]
    have hcancel : T.deltaExpReal p (T.σ t) t₀ * T.deltaExpReal p t₀ (T.σ t) = 1 := by
      rw [← T.deltaExpReal_inv hp (T.sigma_mem ht) ht₀,
        mul_inv_cancel₀ (T.deltaExpReal_ne_zero hp (T.sigma_mem ht) ht₀)]
    calc p t * T.deltaExpReal p t t₀ * u t +
          T.deltaExpReal p (T.σ t) t₀ * (T.deltaExpReal p t₀ (T.σ t) * f t)
        = p t * (T.deltaExpReal p t t₀ * u t) +
            (T.deltaExpReal p (T.σ t) t₀ * T.deltaExpReal p t₀ (T.σ t)) * f t := by ring
      _ = p t * (T.deltaExpReal p t t₀ * u t) + f t := by rw [hcancel, one_mul]
  rwa [hval] at hd

/-- **Theorem 2.77 (Real Uniqueness)**: Every real solution of `y^Δ(t) = p(t) y(t) + f(t)` on `T^κ`
equals `variationOfConstantsReal`. -/
theorem eq_variationOfConstantsReal_of_hasDeltaDerivAt {p f y : ℝ → ℝ} (hp : T.IsRegressive p)
    (hf : T.IsRdContinuous f)
    (hy : ∀ s ∈ T.kappa, T.HasDeltaDerivAt y (p s * y s + f s) s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    y t = T.variationOfConstantsReal p f t₀ (y t₀) t := by
  let w : ℝ → ℝ := fun s ↦ y s - T.variationOfConstantsReal p f t₀ (y t₀) s
  have hw : ∀ s ∈ T.kappa, T.HasDeltaDerivAt w (p s * w s) s := by
    intro s hs
    have hd := (hy s hs).sub (T.hasDeltaDerivAt_variationOfConstantsReal hp hf ht₀ hs.1 (y t₀))
    convert hd using 1
    dsimp only [w]
    ring
  have hzero := T.eq_mul_deltaExpReal_of_hasDeltaDerivAt hp hw ht ht₀
  have hwt₀ : w t₀ = 0 := by simp [w]
  rw [hwt₀, zero_mul] at hzero
  exact sub_eq_zero.mp hzero

/-- Real variation of constants with terminal data at `b`. -/
noncomputable def variationOfConstantsBackwardReal (p f : ℝ → ℝ) (b y_b t : ℝ) : ℝ :=
  T.deltaExpReal p t b * y_b -
    T.deltaIntegral (fun s ↦ T.deltaExpReal p t (T.σ s) * f s) t b

theorem variationOfConstantsBackwardReal_eq (p f : ℝ → ℝ) (b y_b t : ℝ) :
    T.variationOfConstantsBackwardReal p f b y_b t =
      T.variationOfConstantsReal p f b y_b t := by
  unfold variationOfConstantsBackwardReal variationOfConstantsReal
  rw [T.deltaIntegral_symm _ t b]
  rfl

@[simp]
theorem variationOfConstantsBackwardReal_self (p f : ℝ → ℝ) (b y_b : ℝ) :
    T.variationOfConstantsBackwardReal p f b y_b b = y_b := by
  simp [variationOfConstantsBackwardReal]

theorem hasDeltaDerivAt_variationOfConstantsBackwardReal {p f : ℝ → ℝ}
    (hp : T.IsRegressive p) (hf : T.IsRdContinuous f) {b t : ℝ}
    (hb : b ∈ T) (ht : t ∈ T) (y_b : ℝ) :
    T.HasDeltaDerivAt (T.variationOfConstantsBackwardReal p f b y_b)
      (p t * T.variationOfConstantsBackwardReal p f b y_b t + f t) t := by
  have heq : T.variationOfConstantsBackwardReal p f b y_b =
      T.variationOfConstantsReal p f b y_b :=
    funext (T.variationOfConstantsBackwardReal_eq p f b y_b)
  rw [heq]
  exact T.hasDeltaDerivAt_variationOfConstantsReal hp hf hb ht y_b

theorem eq_variationOfConstantsBackwardReal_of_hasDeltaDerivAt {p f y : ℝ → ℝ}
    (hp : T.IsRegressive p) (hf : T.IsRdContinuous f)
    (hy : ∀ s ∈ T.kappa, T.HasDeltaDerivAt y (p s * y s + f s) s)
    {b t : ℝ} (hb : b ∈ T) (ht : t ∈ T) :
    y t = T.variationOfConstantsBackwardReal p f b (y b) t := by
  rw [variationOfConstantsBackwardReal_eq]
  exact T.eq_variationOfConstantsReal_of_hasDeltaDerivAt hp hf hy hb ht

/-- Real terminal-value regularity when the first truncation preserves the
forward jump at every point of its kappa set. -/
theorem isCrdDelta_variationOfConstantsBackwardReal {p f : ℝ → ℝ}
    (hp : T.IsRegressive p) (hf : T.IsRdContinuous f) {b : ℝ} (hb : b ∈ T) (y_b : ℝ)
    (hσ : ∀ t ∈ kappaN T 2, T.σ t ∈ T.kappa) :
    T.IsCrdDelta (T.variationOfConstantsBackwardReal p f b y_b) := by
  let y := T.variationOfConstantsBackwardReal p f b y_b
  have hy : ∀ t ∈ T, T.HasDeltaDerivAt y (p t * y t + f t) t :=
    fun t ht ↦ T.hasDeltaDerivAt_variationOfConstantsBackwardReal hp hf hb ht y_b
  have hy_rd : T.IsRdContinuous y :=
    IsRdContinuous.of_continuousOn (fun t ht ↦ (hy t ht).continuousWithinAt ht)
  refine ⟨fun t ht ↦ (hy t ht.1).deltaDifferentiableAt, fun hκ ↦ ?_⟩
  apply ((hp.rdContinuous.mul hy_rd).add hf).kappaScale hκ hσ |>.congr
  intro t ht
  have htk : t ∈ T.kappa := T.kappaN_one ▸ ht
  exact ((hy t htk.1).deltaDeriv_eq htk).symm

/-- The exponentially weighted backward integral is bounded by the reciprocal of its rate. -/
theorem deltaIntegral_deltaExpReal_const_sigma_le_one_div {c t b : ℝ}
    (hc : 0 < c) (ht : t ∈ T) (hb : b ∈ T) (htb : t ≤ b) :
    T.deltaIntegral (fun s ↦ T.deltaExpReal (fun _ ↦ c) t (T.σ s)) t b ≤ 1 / c := by
  let p : ℝ → ℝ := fun _ ↦ c
  have hp_pos : T.IsPosRegressive p := ⟨isRdContinuous_const T c, fun s hs ↦ by
    have := mul_nonneg (T.mu_nonneg s) hc.le
    dsimp [p] at *
    linarith⟩
  have hp := hp_pos.isRegressive
  have hrd : T.IsRdContinuous (fun s ↦ -p s * T.deltaExpReal p t (T.σ s)) :=
    (isRdContinuous_const T c).neg.mul
      ((IsRdContinuous.of_continuousOn (T.continuousOn_deltaExpReal_second hp ht)).sigmaComp)
  have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrd
    (fun s hs ↦ T.hasDeltaDerivAt_deltaExpReal_second hp ht hs.1) ht hb
  have heq : -c * T.deltaIntegral (fun s ↦ T.deltaExpReal p t (T.σ s)) t b =
      T.deltaExpReal p t b - 1 := by
    rw [← T.deltaIntegral_const_mul]
    simpa [p] using hftc
  have hpos := T.deltaExpReal_pos hp_pos ht hb
  apply (le_div_iff₀ hc).2
  dsimp [p] at heq
  nlinarith

/-- The Duhamel weight is nonnegative on a forward interval. -/
theorem IsRegressive.duhamel_nonneg {p : ℝ → ℝ} (hp : T.IsRegressive p)
    {a t : ℝ} (ha : a ∈ T) (ht : t ∈ T) (hat : a ≤ t) :
    0 ≤ |T.deltaExpReal p t a| *
      T.deltaIntegral (fun s ↦ |T.deltaExpReal p a (T.σ s)|) a t := by
  apply mul_nonneg (abs_nonneg _)
  have hrd : T.IsRdContinuous (fun s ↦ |T.deltaExpReal p a (T.σ s)|) := by
    simpa only [Real.norm_eq_abs, sigmaComp] using
      ((IsRdContinuous.of_continuousOn (T.continuousOn_deltaExpReal_second hp ha)).sigmaComp).norm
  have h := T.deltaIntegral_mono (isRdContinuous_const T (0 : ℝ)) hrd ha ht hat
    (fun s _ ↦ abs_nonneg (T.deltaExpReal p a (T.σ s)))
  simpa [T.deltaIntegral_const ha ht (0 : ℝ)] using h

/-- The Duhamel weight is bounded above on every compact time-scale interval. -/
theorem IsRegressive.bddAbove_duhamel {p : ℝ → ℝ} (hp : T.IsRegressive p)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) :
    BddAbove ((fun t ↦ |T.deltaExpReal p t a| *
      T.deltaIntegral (fun s ↦ |T.deltaExpReal p a (T.σ s)|) a t) ''
        ((T : Set ℝ) ∩ Icc a b)) := by
  have hrd : T.IsRdContinuous (fun s ↦ |T.deltaExpReal p a (T.σ s)|) := by
    simpa only [Real.norm_eq_abs, sigmaComp] using
      ((IsRdContinuous.of_continuousOn (T.continuousOn_deltaExpReal_second hp ha)).sigmaComp).norm
  have hint : ContinuousOn
      (fun t ↦ T.deltaIntegral (fun s ↦ |T.deltaExpReal p a (T.σ s)|) a t) (T : Set ℝ) :=
    fun t ht ↦ (T.hasDeltaDerivAt_deltaIntegral hrd ha ht).continuousWithinAt ht
  have hcont := ((T.continuousOn_deltaExpReal hp ha).abs).mul hint
  exact (isCompact_Icc.inter_left T.isClosed).bddAbove_image (hcont.mono inter_subset_left)

/-- **Gronwall's Inequality on Time Scales** (Bohner & Peterson, Theorem 6.4):
If `y, f, p ∈ C_rd(T, ℝ)` with `p(s) ≥ 0` on `T`, and
`y(t) ≤ f(t) + ∫_{t₀}^t p(τ) * y(τ) Δτ` for all `t ∈ T` with `t₀ ≤ t`, then
`y(t) ≤ f(t) + ∫_{t₀}^t e_p(t, σ(τ)) * p(τ) * f(τ) Δτ` for all `t ∈ T` with `t₀ ≤ t`. -/
theorem gronwall {y f p : ℝ → ℝ} (hy : T.IsRdContinuous y) (hf : T.IsRdContinuous f)
    (hp_rd : T.IsRdContinuous p) (hp_nonneg : ∀ s ∈ T, 0 ≤ p s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hineq : ∀ t ∈ T, t₀ ≤ t → y t ≤ f t + T.deltaIntegral (fun τ ↦ p τ * y τ) t₀ t) :
    ∀ t ∈ T, t₀ ≤ t →
      y t ≤ f t + T.deltaIntegral (fun τ ↦ T.deltaExpReal p t (T.σ τ) * p τ * f τ) t₀ t := by
  have hp_pos : T.IsPosRegressive p := ⟨hp_rd, fun s hs ↦ by
    have h1 : 0 ≤ T.μ s * p s := mul_nonneg (T.mu_nonneg s) (hp_nonneg s hs.1)
    linarith⟩
  have hp : T.IsRegressive p := hp_pos.isRegressive
  let z : ℝ → ℝ := fun s ↦ T.deltaIntegral (fun τ ↦ p τ * y τ) t₀ s
  have hz_deriv : ∀ s ∈ T, T.HasDeltaDerivAt z (p s * y s) s :=
    fun s hs ↦ T.hasDeltaDerivAt_deltaIntegral (hp_rd.mul hy) ht₀ hs
  have hz_cont : ContinuousOn z (T : Set ℝ) :=
    fun s hs ↦ (hz_deriv s hs).continuousWithinAt hs
  let prodDeriv : ℝ → ℝ := fun τ ↦
    T.deltaExpReal p t₀ (T.σ τ) * (p τ * y τ - p τ * z τ)
  have hprod_deriv : ∀ s ∈ T.kappa,
      T.HasDeltaDerivAt (fun u ↦ T.deltaExpReal p t₀ u * z u) (prodDeriv s) s := by
    intro s hs
    have hm := (T.hasDeltaDerivAt_deltaExpReal_second hp ht₀ hs.1).mul (hz_deriv s hs.1) hs.1
    convert hm using 1
    dsimp only [prodDeriv]
    ring
  have hprod_rd : T.IsRdContinuous prodDeriv :=
    ((IsRdContinuous.of_continuousOn (T.continuousOn_deltaExpReal_second hp ht₀)).sigmaComp).mul
      ((hp_rd.mul hy).sub (hp_rd.mul (IsRdContinuous.of_continuousOn hz_cont)))
  have hrhs_rd : T.IsRdContinuous (fun τ ↦ T.deltaExpReal p t₀ (T.σ τ) * (p τ * f τ)) :=
    ((IsRdContinuous.of_continuousOn (T.continuousOn_deltaExpReal_second hp ht₀)).sigmaComp).mul
      (hp_rd.mul hf)
  intro t ht ht₀t
  -- Integrate `(e_p(t₀, ·) * z)^Δ` from `t₀` to `t` using FTC Part II and monotonicity.
  have hftc : T.deltaIntegral prodDeriv t₀ t = T.deltaExpReal p t₀ t * z t := by
    rw [T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hprod_rd hprod_deriv ht₀ ht]
    simp [z]
  have hle_int : T.deltaIntegral prodDeriv t₀ t ≤
      T.deltaIntegral (fun τ ↦ T.deltaExpReal p t₀ (T.σ τ) * (p τ * f τ)) t₀ t := by
    refine T.deltaIntegral_mono hprod_rd hrhs_rd ht₀ ht ht₀t fun τ ⟨hτT, ht₀τ, _⟩ ↦ ?_
    dsimp only [prodDeriv]
    have hexp_pos : 0 ≤ T.deltaExpReal p t₀ (T.σ τ) :=
      (T.deltaExpReal_pos hp_pos ht₀ (T.sigma_mem hτT)).le
    have hpy_le : p τ * y τ - p τ * z τ ≤ p τ * f τ := by
      have h1 := hineq τ hτT ht₀τ
      have h2 : p τ * y τ ≤ p τ * (f τ + z τ) := mul_le_mul_of_nonneg_left h1 (hp_nonneg τ hτT)
      linarith
    exact mul_le_mul_of_nonneg_left hpy_le hexp_pos
  rw [hftc] at hle_int
  have het_pos : 0 < T.deltaExpReal p t t₀ := T.deltaExpReal_pos hp_pos ht ht₀
  have hz_bound : z t ≤
      T.deltaIntegral (fun τ ↦ T.deltaExpReal p t (T.σ τ) * p τ * f τ) t₀ t := by
    have hmul := mul_le_mul_of_nonneg_left hle_int het_pos.le
    have hcancel : T.deltaExpReal p t t₀ * (T.deltaExpReal p t₀ t * z t) = z t := by
      rw [← mul_assoc, ← T.deltaExpReal_inv hp ht ht₀,
        mul_inv_cancel₀ (T.deltaExpReal_ne_zero hp ht ht₀), one_mul]
    rw [hcancel, ← T.deltaIntegral_const_mul] at hmul
    refine hmul.trans_eq (T.deltaIntegral_congr_on (fun τ hτ ↦ ?_) t₀ t)
    have hsemi := T.deltaExpReal_mul_deltaExpReal hp ht ht₀ (T.sigma_mem hτ)
    calc T.deltaExpReal p t t₀ * (T.deltaExpReal p t₀ (T.σ τ) * (p τ * f τ))
        = (T.deltaExpReal p t t₀ * T.deltaExpReal p t₀ (T.σ τ)) * p τ * f τ := by ring
      _ = T.deltaExpReal p t (T.σ τ) * p τ * f τ := by rw [hsemi]
  linarith [hineq t ht ht₀t, hz_bound]

/-- **Gronwall's Inequality (constant bound, Bohner & Peterson, Corollary 6.7)**:
If `y, p ∈ C_rd(T, ℝ)` with `p ≥ 0` on `T` and
`y(t) ≤ c + ∫_{t₀}^t p(τ) * y(τ) Δτ` for all `t ∈ T` with `t₀ ≤ t`, then
`y(t) ≤ c * e_p(t, t₀)` for all `t ∈ T` with `t₀ ≤ t`. -/
theorem gronwall_const {y p : ℝ → ℝ} (hy : T.IsRdContinuous y) (hp_rd : T.IsRdContinuous p)
    (hp_nonneg : ∀ s ∈ T, 0 ≤ p s) {t₀ : ℝ} (ht₀ : t₀ ∈ T) (c : ℝ)
    (hineq : ∀ t ∈ T, t₀ ≤ t → y t ≤ c + T.deltaIntegral (fun τ ↦ p τ * y τ) t₀ t) :
    ∀ t ∈ T, t₀ ≤ t → y t ≤ c * T.deltaExpReal p t t₀ := by
  have hp_pos : T.IsPosRegressive p := ⟨hp_rd, fun s hs ↦ by
    have h1 : 0 ≤ T.μ s * p s := mul_nonneg (T.mu_nonneg s) (hp_nonneg s hs.1)
    linarith⟩
  have hp : T.IsRegressive p := hp_pos.isRegressive
  intro t ht ht₀t
  have hg := T.gronwall hy (isRdContinuous_const T c) hp_rd hp_nonneg ht₀ hineq t ht ht₀t
  -- Evaluate `∫_{t₀}^t e_p(t, σ(τ)) * p(τ) * c Δτ = c * (e_p(t, t₀) - 1)` by FTC Part II!
  have hint_eval :
      T.deltaIntegral (fun τ ↦ T.deltaExpReal p t (T.σ τ) * p τ * c) t₀ t =
        c * (T.deltaExpReal p t t₀ - 1) := by
    have hneg_rd : T.IsRdContinuous (fun τ ↦ -p τ * T.deltaExpReal p t (T.σ τ)) :=
      hp_rd.neg.mul
        ((IsRdContinuous.of_continuousOn (T.continuousOn_deltaExpReal_second hp ht)).sigmaComp)
    have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hneg_rd
      (fun s hs ↦ T.hasDeltaDerivAt_deltaExpReal_second hp ht hs.1) ht₀ ht
    rw [T.deltaExpReal_self] at hftc
    have h1 : T.deltaIntegral (fun τ ↦ T.deltaExpReal p t (T.σ τ) * p τ * c) t₀ t =
        (-c) * T.deltaIntegral (fun τ ↦ -p τ * T.deltaExpReal p t (T.σ τ)) t₀ t := by
      rw [← T.deltaIntegral_const_mul]
      refine T.deltaIntegral_congr_on (fun τ _ ↦ by ring) t₀ t
    rw [h1, hftc]
    ring
  linarith [hg, hint_eval]

end RealLinearAndGronwall

end TimeScale
