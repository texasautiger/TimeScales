/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.Basic

/-!
# Writing second order equations in self-adjoint form (Bohner & Peterson, §4.1)

## Main definitions

* `TimeScale.SelfAdjoint.selfAdjointCoeff T a b`: the coefficient `α = (a - μb) / (1 - aμ + bμ²)`
  of (4.6).

## Main statements

* `TimeScale.SelfAdjoint.selfAdjoint_form` (Theorem 4.12): with `p = e_α(·, t₀)` and
  `q = e_α^σ(·, t₀) b`,
  `Lx = e_α^σ(·, t₀) (x^ΔΔ + a x^Δ + b x)` on `T^{κ²}`.
* `TimeScale.SelfAdjoint.selfAdjoint_form_sigma` (Theorem 4.17): with `p = e_α(·, t₀)` and
  `q = b p`,
  `Lx = e_α(·, t₀) (x^ΔΔ + α x^{Δσ} + b x^σ)` on `T^{κ²}`.

Both are stated as identities for `x` twice `Δ`-differentiable, which is what "can be written
in self-adjoint form" means; in particular the two equations have the same solutions.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

variable (T : TimeScale)

/-- The coefficient `α(t) = (a(t) - μ(t) b(t)) / (1 - a(t) μ(t) + b(t) μ²(t))` of (4.6). -/
noncomputable def selfAdjointCoeff (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  (a t - T.μ t * b t) / (1 - a t * T.μ t + b t * T.μ t ^ 2)

variable {T}

/-- Under (4.3), `1 + μα = 1 / (1 - aμ + bμ²)`; in particular `α ∈ ℛ`. -/
theorem one_add_mu_mul_selfAdjointCoeff {a b : ℝ → ℝ} {t : ℝ}
    (h : 1 - a t * T.μ t + b t * T.μ t ^ 2 ≠ 0) :
    1 + T.μ t * selfAdjointCoeff T a b t = 1 / (1 - a t * T.μ t + b t * T.μ t ^ 2) := by
  unfold selfAdjointCoeff
  rw [eq_div_iff h, add_mul, one_mul, mul_div_assoc', div_mul_cancel₀ _ h]
  ring

theorem isRegressive_selfAdjointCoeff {a b : ℝ → ℝ} (ha : T.IsRdContinuous a)
    (hb : T.IsRdContinuous b) (h : ∀ t ∈ T, 1 - a t * T.μ t + b t * T.μ t ^ 2 ≠ 0) :
    T.IsRegressive (selfAdjointCoeff T a b) := by
  have hD : T.IsRdContinuous (fun t ↦ 1 - a t * T.μ t + b t * T.μ t ^ 2) :=
    ((isRdContinuous_const T 1).sub (ha.mul T.isRdContinuous_mu)).add
      (hb.mul (T.isRdContinuous_mu.mul T.isRdContinuous_mu) |>.congr fun t _ ↦ by ring)
  refine ⟨(ha.sub (T.isRdContinuous_mu.mul hb)).div hD (fun t ht _ ↦ h t ht) ?_, fun t ht ↦ ?_⟩
  · intro t hld l hl
    obtain ⟨la, hla⟩ := ha.exists_left_limit t hld
    obtain ⟨lb, hlb⟩ := hb.exists_left_limit t hld
    have hμ := T.tendsto_mu_left_zero hld
    have h1 : Tendsto (fun t ↦ 1 - a t * T.μ t + b t * T.μ t ^ 2)
        (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 (1 - la * 0 + lb * 0 ^ 2)) :=
      (tendsto_const_nhds.sub (hla.mul hμ)).add (hlb.mul (hμ.pow 2))
    have hne := (T.isLeftDense_iff_nhdsWithin_Iio_neBot hld.mem).mp hld
    rw [tendsto_nhds_unique hl h1]
    norm_num
  · rw [smul_eq_mul, one_add_mu_mul_selfAdjointCoeff (h t (T.kappa_subset ht))]
    exact one_div_ne_zero (h t (T.kappa_subset ht))

/-- **Theorem 4.12.** Let `a, b ∈ C_rd` satisfy (4.3), `1 - aμ + bμ² ≠ 0`, let `α` be given by
(4.6) and `t₀ ∈ T`. With `p = e_α(·, t₀)` (4.5) and `q = e_α^σ(·, t₀) b = (1 + μα) p b` (4.7),
`Lx = e_α^σ(·, t₀) (x^ΔΔ + a x^Δ + b x)` on `T^{κ²}`, so (4.4) `x^ΔΔ + a x^Δ + b x = 0` is
equivalent to the self-adjoint equation `Lx = 0`. -/
theorem selfAdjoint_form {a b x : ℝ → ℝ} (ha : T.IsRdContinuous a) (hb : T.IsRdContinuous b)
    (h : ∀ t ∈ T, 1 - a t * T.μ t + b t * T.μ t ^ 2 ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hx : ∀ s ∈ T.kappa, T.DeltaDifferentiableAt x s)
    {t : ℝ} (ht : t ∈ kappa2 T) (hxt : T.DeltaDifferentiableAt (T.deltaDeriv x) t) :
    L T (fun s ↦ T.deltaExpReal (selfAdjointCoeff T a b) s t₀)
        (fun s ↦ T.deltaExpReal (selfAdjointCoeff T a b) (T.σ s) t₀ * b s) x t =
      T.deltaExpReal (selfAdjointCoeff T a b) (T.σ t) t₀ *
        (T.deltaDeriv (T.deltaDeriv x) t + a t * T.deltaDeriv x t + b t * x t) := by
  have hreg := isRegressive_selfAdjointCoeff ha hb h
  have htT : t ∈ T := T.kappa_subset ht.1
  have hD := h t htT
  set α := selfAdjointCoeff T a b
  have he := T.hasDeltaDerivAt_deltaExpReal hreg ht₀ htT
  have hσe : T.deltaExpReal α (T.σ t) t₀ = (1 + T.μ t * α t) * T.deltaExpReal α t t₀ := by
    rw [he.apply_sigma htT, smul_eq_mul]; ring
  have hprod := he.mul hxt.hasDeltaDerivAt htT
  have hq : T.deltaDeriv (quasiDeriv T (fun s ↦ T.deltaExpReal α s t₀) x) t =
      α t * T.deltaExpReal α t t₀ * T.deltaDeriv x t +
        T.deltaExpReal α (T.σ t) t₀ * T.deltaDeriv (T.deltaDeriv x) t :=
    hprod.deltaDeriv_eq ht.1
  have hxσ := (hx t ht.1).hasDeltaDerivAt.apply_sigma htT
  rw [smul_eq_mul] at hxσ
  have hα : α t * (1 - a t * T.μ t + b t * T.μ t ^ 2) = a t - T.μ t * b t := by
    simp only [α, selfAdjointCoeff]; rw [div_mul_cancel₀ _ hD]
  unfold L
  rw [hq, hxσ, hσe]
  linear_combination (T.deltaExpReal α t t₀ * T.deltaDeriv x t) * hα +
    b t * (x t + T.μ t * T.deltaDeriv x t) * hσe

/-- **Theorem 4.12**, (4.7): `e_α^σ(·, t₀) = (1 + μα) e_α(·, t₀)`. -/
theorem deltaExpReal_sigma_selfAdjointCoeff {a b : ℝ → ℝ} (ha : T.IsRdContinuous a)
    (hb : T.IsRdContinuous b) (h : ∀ t ∈ T, 1 - a t * T.μ t + b t * T.μ t ^ 2 ≠ 0) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ T) (ht : t ∈ T.kappa) :
    T.deltaExpReal (selfAdjointCoeff T a b) (T.σ t) t₀ =
      (1 + T.μ t * selfAdjointCoeff T a b t) * T.deltaExpReal (selfAdjointCoeff T a b) t t₀ := by
  have he := T.hasDeltaDerivAt_deltaExpReal (isRegressive_selfAdjointCoeff ha hb h) ht₀
    (T.kappa_subset ht)
  rw [he.apply_sigma (T.kappa_subset ht), smul_eq_mul]
  ring

/-- **Theorem 4.17.** If `α ∈ ℛ` and `t₀ ∈ T`, then with `p = e_α(·, t₀)` and `q = b p` (4.8),
`Lx = e_α(·, t₀) (x^ΔΔ + α x^{Δσ} + b x^σ)` on `T^{κ²}`, so the equation
`x^ΔΔ + α x^{Δσ} + b x^σ = 0` is equivalent to the self-adjoint equation `Lx = 0`. -/
theorem selfAdjoint_form_sigma {α b x : ℝ → ℝ} (hα : T.IsRegressive α) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (_hx : ∀ s ∈ T.kappa, T.DeltaDifferentiableAt x s)
    {t : ℝ} (ht : t ∈ kappa2 T) (hxt : T.DeltaDifferentiableAt (T.deltaDeriv x) t) :
    L T (fun s ↦ T.deltaExpReal α s t₀) (fun s ↦ b s * T.deltaExpReal α s t₀) x t =
      T.deltaExpReal α t t₀ * (T.deltaDeriv (T.deltaDeriv x) t +
        α t * T.deltaDeriv x (T.σ t) + b t * x (T.σ t)) := by
  have htT : t ∈ T := T.kappa_subset ht.1
  have he := T.hasDeltaDerivAt_deltaExpReal hα ht₀ htT
  have hσe : T.deltaExpReal α (T.σ t) t₀ = (1 + T.μ t * α t) * T.deltaExpReal α t t₀ := by
    rw [he.apply_sigma htT, smul_eq_mul]; ring
  have hq : T.deltaDeriv (quasiDeriv T (fun s ↦ T.deltaExpReal α s t₀) x) t =
      α t * T.deltaExpReal α t t₀ * T.deltaDeriv x t +
        T.deltaExpReal α (T.σ t) t₀ * T.deltaDeriv (T.deltaDeriv x) t :=
    (he.mul hxt.hasDeltaDerivAt htT).deltaDeriv_eq ht.1
  have hdσ := hxt.hasDeltaDerivAt.apply_sigma htT
  rw [smul_eq_mul] at hdσ
  unfold L
  rw [hq, hσe, hdσ]
  ring

end TimeScale.SelfAdjoint
