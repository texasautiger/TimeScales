/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SecondOrder.Factoring

/-!
# Nonconstant coefficients (Bohner & Peterson, §3.5)

For equation (3.6) `x^ΔΔ + p(t) x^{Δσ} + q(t) x^σ = 0` with `p ∈ ℛ`, a regressive solution `z`
of the Riccati-type equation (3.29) `z^Δ + z^⟨2⟩ + p(t) z^σ + q(t) = 0` produces the solution
`e_z(·, t₀)`, and reduction of order gives a second one.

## Main statements

* `TimeScale.SecondOrder.isSolutionSigma_deltaExp_of_riccati` (Theorem 3.49).
* `TimeScale.SecondOrder.ivp_solution_of_riccati` (Theorem 3.50).
* `TimeScale.SecondOrder.general_solution_angleSq` (Theorem 3.45, stated here because its proof uses
  Theorems 3.49 and 3.50).
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SecondOrder

open TimeScale

variable {T : TimeScale}

/-- Criterion for (3.6) in terms of given first and second derivatives. -/
theorem isSolutionSigma_of_hasDeltaDerivAt {p q x x' x'' : ℝ → ℂ}
    (h1 : ∀ t ∈ T.kappa, T.HasDeltaDerivAt x (x' t) t)
    (h2 : ∀ t ∈ kappa2 T, T.HasDeltaDerivAt x' (x'' t) t)
    (hL : ∀ t ∈ kappa2 T, x'' t + p t * x' (T.σ t) + q t * x (T.σ t) = 0) :
    IsSolutionSigma T p q x := by
  have hDD : ∀ t ∈ T.kappa, T.deltaDeriv x t = x' t := fun t ht ↦ (h1 t ht).deltaDeriv_eq ht
  have h2' : ∀ t ∈ kappa2 T, T.HasDeltaDerivAt (T.deltaDeriv x) (x'' t) t := fun t ht ↦
    (h2 t ht).congr_kappa ht fun s hs ↦ (hDD s hs).symm
  refine ⟨⟨fun t ht ↦ (h1 t ht).deltaDifferentiableAt,
    fun t ht ↦ (h2' t ht).deltaDifferentiableAt⟩, fun t ht ↦ ?_⟩
  rw [(h2' t ht).deltaDeriv_eq ht.1, hDD _ ht.2]
  exact hL t ht

/-- Linear combinations of solutions of (3.6) are solutions. -/
theorem IsSolutionSigma.linear_comb {p q x₁ x₂ : ℝ → ℂ} (h₁ : IsSolutionSigma T p q x₁)
    (h₂ : IsSolutionSigma T p q x₂) (a b : ℂ) :
    IsSolutionSigma T p q (fun s ↦ a * x₁ s + b * x₂ s) := by
  refine ⟨h₁.1.linear_comb h₂.1 a b, fun t ht ↦ ?_⟩
  rw [(hasDeltaDerivAt_deltaDeriv_linear_comb h₁.1 h₂.1 a b ht).deltaDeriv_eq ht.1,
    deltaDeriv_linear_comb h₁.1 h₂.1 a b ht.2]
  linear_combination a * h₁.2 t ht + b * h₂.2 t ht

/-- Being a solution of (3.6) only depends on values on `T`. -/
theorem IsSolutionSigma.congr {p q x y : ℝ → ℂ} (hx : IsSolutionSigma T p q x)
    (h : ∀ u ∈ T, x u = y u) : IsSolutionSigma T p q y := by
  have hD : ∀ t ∈ T.kappa, T.HasDeltaDerivAt y (T.deltaDeriv x t) t := fun t ht ↦
    (hx.1.1 t ht).hasDeltaDerivAt.congr ht.1 h
  have hDD : ∀ t ∈ T.kappa, T.deltaDeriv y t = T.deltaDeriv x t := fun t ht ↦
    (hD t ht).deltaDeriv_eq ht
  have h2 : ∀ t ∈ kappa2 T,
      T.HasDeltaDerivAt (T.deltaDeriv y) (T.deltaDeriv (T.deltaDeriv x) t) t := fun t ht ↦
    (hx.1.2 t ht).hasDeltaDerivAt.congr_kappa ht fun s hs ↦ (hDD s hs).symm
  refine ⟨⟨fun t ht ↦ (hD t ht).deltaDifferentiableAt,
    fun t ht ↦ (h2 t ht).deltaDifferentiableAt⟩, fun t ht ↦ ?_⟩
  rw [(h2 t ht).deltaDeriv_eq ht.1, hDD _ ht.2, ← h _ (T.sigma_mem ht.1.1)]
  exact hx.2 t ht

theorem one_add_mu_mul_ne_zero {z : ℝ → ℂ} (hz : T.IsRegressive z) {t : ℝ} (ht : t ∈ T) :
    1 + (T.μ t : ℂ) * z t ≠ 0 := by
  simpa only [Complex.real_smul] using hz.one_add_mu_smul_ne_zero ht

theorem one_add_mul_mu_ne_zero {z : ℝ → ℂ} (hz : T.IsRegressive z) {t : ℝ} (ht : t ∈ T) :
    1 + z t * (T.μ t : ℂ) ≠ 0 := by
  rw [mul_comm]
  exact one_add_mu_mul_ne_zero hz ht

theorem deltaExp_sigma' {z : ℝ → ℂ} (hz : T.IsRegressive z) {t t₀ : ℝ} (ht : t ∈ T)
    (ht₀ : t₀ ∈ T) : T.deltaExp z (T.σ t) t₀ = (1 + (T.μ t : ℂ) * z t) * T.deltaExp z t t₀ := by
  rw [T.deltaExp_sigma hz ht ht₀, Complex.real_smul]


/-- **Theorem 3.49.** If `z ∈ ℛ` is `Δ`-differentiable and solves (3.29)
`z^Δ + z^⟨2⟩ + p z^σ + q = 0` on `T^κ`, then `e_z(·, t₀)` solves (3.6). -/
theorem isSolutionSigma_deltaExp_of_riccati {p q z z' : ℝ → ℂ} (hz : T.IsRegressive z)
    (hz' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt z (z' t) t)
    (hric : ∀ t ∈ T.kappa, z' t + angleSq T z t + p t * z (T.σ t) + q t = 0) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) :
    IsSolutionSigma T p q (fun t ↦ T.deltaExp z t t₀) := by
  have hE : ∀ t ∈ T, T.HasDeltaDerivAt (fun t ↦ T.deltaExp z t t₀) (z t * T.deltaExp z t t₀) t :=
    fun t ht ↦ T.hasDeltaDerivAt_deltaExp hz ht₀ ht
  refine isSolutionSigma_of_hasDeltaDerivAt (x' := fun t ↦ z t * T.deltaExp z t t₀)
    (x'' := fun t ↦ z' t * T.deltaExp z t t₀ + z (T.σ t) * (z t * T.deltaExp z t t₀))
    (fun t ht ↦ hE t ht.1) (fun t ht ↦ (hz' t ht.1).mul (hE t ht.1.1) ht.1.1) fun t ht ↦ ?_
  have hzσ : z (T.σ t) = z t + (T.μ t : ℂ) * z' t := by
    have := (hz' t ht.1).apply_sigma ht.1.1
    rwa [Complex.real_smul] at this
  have hq : q t = -(z' t + angleSq T z t + p t * z (T.σ t)) := by
    linear_combination hric t ht.1
  have h1 := one_add_mu_mul_ne_zero hz ht.1.1
  have h1' := one_add_mul_mu_ne_zero hz ht.1.1
  rw [deltaExp_sigma' hz ht.1.1 ht₀, hq, hzσ, angleSq, hilgerSquare]
  field_simp
  ring

/-- The second solution of (3.6) produced by reduction of order from a solution `z` of the
Riccati equation (3.29): `x₂ = e_z(·, t₀) ∫_{t₀}^· e_{z⊕z⊕p}(t₀, τ) / (1 + μ(τ) z(τ)) Δτ`
solves (3.6), vanishes at `t₀`, and `x₂^Δ = z x₂ + e_z(·, t₀) e_{z⊕z⊕p}(t₀, ·)`. -/
theorem riccati_second {p q z z' : ℝ → ℂ} (hp : T.IsRegressive p) (hz : T.IsRegressive z)
    (hz' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt z (z' t) t)
    (hric : ∀ t ∈ T.kappa, z' t + angleSq T z t + p t * z (T.σ t) + q t = 0) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) :
    let x₂ : ℝ → ℂ := fun t ↦ T.deltaExp z t t₀ * T.deltaIntegral (fun τ ↦
      T.deltaExp (T.circlePlus (T.circlePlus z z) p) t₀ τ / (1 + (T.μ τ : ℂ) * z τ)) t₀ t
    IsSolutionSigma T p q x₂ ∧ x₂ t₀ = 0 ∧
      ∀ t ∈ T, T.HasDeltaDerivAt x₂ (z t * x₂ t + T.deltaExp z t t₀ *
        T.deltaExp (T.circlePlus (T.circlePlus z z) p) t₀ t) t := by
  intro x₂
  set w := T.circlePlus (T.circlePlus z z) p with hwdef
  set E : ℝ → ℂ := fun t ↦ T.deltaExp z t t₀ with hEdef
  set u : ℝ → ℂ := fun t ↦ T.deltaExp w t₀ t with hudef
  set J : ℝ → ℂ := fun t ↦ T.deltaIntegral (fun τ ↦ u τ / (1 + (T.μ τ : ℂ) * z τ)) t₀ t
    with hJdef
  have hx₂ : ∀ t, x₂ t = E t * J t := fun t ↦ rfl
  have hw : T.IsRegressive w := (hz.circlePlus hz).circlePlus hp
  have hE : ∀ t ∈ T, T.HasDeltaDerivAt E (z t * E t) t := fun t ht ↦
    T.hasDeltaDerivAt_deltaExp hz ht₀ ht
  have hEσ : ∀ t ∈ T, E (T.σ t) = (1 + (T.μ t : ℂ) * z t) * E t := fun t ht ↦
    deltaExp_sigma' hz ht ht₀
  have hu : ∀ t ∈ T, T.HasDeltaDerivAt u (-w t * u (T.σ t)) t := fun t ht ↦
    T.hasDeltaDerivAt_deltaExp_second hw ht₀ ht
  have huσ : ∀ t ∈ T, u (T.σ t) =
      u t / ((1 + (T.μ t : ℂ) * z t) ^ 2 * (1 + (T.μ t : ℂ) * p t)) := fun t ht ↦ by
    have hw1 : 1 + (T.μ t : ℂ) * w t = (1 + (T.μ t : ℂ) * z t) ^ 2 * (1 + (T.μ t : ℂ) * p t) := by
      simp only [hwdef, circlePlus, Complex.real_smul]
      ring
    simp only [hudef]
    rw [← T.deltaExp_inv w (T.σ t) t₀, ← T.deltaExp_inv w t t₀, deltaExp_sigma' hw ht ht₀, hw1,
      mul_inv, div_eq_mul_inv]
    ring
  have hvrd : T.IsRdContinuous (fun τ ↦ u τ / (1 + (T.μ τ : ℂ) * z τ)) :=
    isRdContinuous_div_one_add_mu
      (IsRdContinuous.of_continuousOn (T.continuousOn_deltaExp_second hw ht₀)) hz.rdContinuous
  have hJ : ∀ t ∈ T, T.HasDeltaDerivAt J (u t / (1 + (T.μ t : ℂ) * z t)) t := fun t ht ↦
    T.hasDeltaDerivAt_deltaIntegral hvrd ht₀ ht
  have hx : ∀ t ∈ T, T.HasDeltaDerivAt x₂ (z t * x₂ t + E t * u t) t := fun t ht ↦ by
    have h := (hE t ht).mul (hJ t ht) ht
    have hinv := mul_inv_cancel₀ (one_add_mu_mul_ne_zero hz ht)
    convert h using 1
    rw [hEσ t ht, hx₂, div_eq_mul_inv]
    linear_combination (-(E t * u t)) * hinv
  have hg : ∀ t ∈ T, T.HasDeltaDerivAt (fun s ↦ E s * u s)
      (z t * E t * u t + E (T.σ t) * (-w t * u (T.σ t))) t := fun t ht ↦
    (hE t ht).mul (hu t ht) ht
  refine ⟨isSolutionSigma_of_hasDeltaDerivAt (x' := fun t ↦ z t * x₂ t + E t * u t)
    (x'' := fun t ↦ z' t * x₂ t + z (T.σ t) * (z t * x₂ t + E t * u t) +
      (z t * E t * u t + E (T.σ t) * (-w t * u (T.σ t))))
    (fun t ht ↦ hx t ht.1) (fun t ht ↦ ((hz' t ht.1).mul (hx t ht.1.1) ht.1.1).add
      (hg t ht.1.1)) fun t ht ↦ ?_, by simp [hx₂, hJdef], hx⟩
  have htT := ht.1.1
  have hzσ : z (T.σ t) = z t + (T.μ t : ℂ) * z' t := by
    have := (hz' t ht.1).apply_sigma htT
    rwa [Complex.real_smul] at this
  have hxσ : x₂ (T.σ t) = x₂ t + (T.μ t : ℂ) * (z t * x₂ t + E t * u t) := by
    have := (hx t htT).apply_sigma htT
    rwa [Complex.real_smul] at this
  have hq : q t = -(z' t + angleSq T z t + p t * z (T.σ t)) := by
    linear_combination hric t ht.1
  have h1 := one_add_mu_mul_ne_zero hz htT
  have h1' := one_add_mul_mu_ne_zero hz htT
  have h2 := one_add_mu_mul_ne_zero hp htT
  have h2' := one_add_mul_mu_ne_zero hp htT
  rw [hq, hxσ, hEσ t htT, huσ t htT, hzσ, angleSq, hilgerSquare]
  simp only [hwdef, circlePlus, Complex.real_smul]
  field_simp
  ring

/-- **Theorem 3.50.** Under the hypotheses of Theorem 3.49, with (3.6) regressive, the solution
of the IVP `x^ΔΔ + p x^{Δσ} + q x^σ = 0`, `x(t₀) = x₀`, `x^Δ(t₀) = x₀'` is
`e_z(t, t₀) [x₀ + (x₀' - x₀ z(t₀)) ∫_{t₀}^t e_{z⊕z⊕p}(t₀, τ) / (1 + μ(τ) z(τ)) Δτ]`. -/
theorem ivp_solution_of_riccati {p q z z' : ℝ → ℂ} (hreg : IsRegressiveSigmaEq T p q)
    (hz : T.IsRegressive z) (hz' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt z (z' t) t)
    (hric : ∀ t ∈ T.kappa, z' t + angleSq T z t + p t * z (T.σ t) + q t = 0) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T.kappa) (x₀ x₀' : ℂ) :
    let x : ℝ → ℂ := fun t ↦ T.deltaExp z t t₀ *
      (x₀ + (x₀' - x₀ * z t₀) * T.deltaIntegral (fun τ ↦
        T.deltaExp (T.circlePlus (T.circlePlus z z) p) t₀ τ / (1 + (T.μ τ : ℂ) * z τ)) t₀ t)
    IsSolutionSigma T p q x ∧ x t₀ = x₀ ∧ T.deltaDeriv x t₀ = x₀' := by
  intro x
  obtain ⟨h₂, -, hd₂⟩ := riccati_second hreg.regressive_p hz hz' hric ht₀.1
  have h₁ := isSolutionSigma_deltaExp_of_riccati hz hz' hric ht₀.1
  set c := x₀' - x₀ * z t₀ with hc
  have hx : ∀ s ∈ T, x₀ * T.deltaExp z s t₀ + c * (T.deltaExp z s t₀ * T.deltaIntegral (fun τ ↦
      T.deltaExp (T.circlePlus (T.circlePlus z z) p) t₀ τ / (1 + (T.μ τ : ℂ) * z τ)) t₀ s) =
      x s := fun s _ ↦ by
    simp only [x]
    ring
  refine ⟨(h₁.linear_comb h₂ x₀ c).congr hx, ?_, ?_⟩
  · simp [x]
  · have h := (((T.hasDeltaDerivAt_deltaExp hz ht₀.1 ht₀.1).const_mul x₀).add
      ((hd₂ t₀ ht₀.1).const_mul c)).congr ht₀.1 hx
    rw [h.deltaDeriv_eq ht₀]
    simp only [deltaExp_self, deltaIntegral_self]
    rw [hc]
    ring

/-- **Theorem 3.45.** Let `q` be a regressive constant and `t₀ ∈ T`. The general solution of
(3.27) `x^ΔΔ - q^⟨2⟩(t) x^σ = 0` is
`x(t) = α e_q(t, t₀) + β e_q(t, t₀) ∫_{t₀}^t e_q²(t₀, τ) / (1 + qμ(τ)) Δτ`. -/
theorem general_solution_angleSq {q : ℂ} (hq : T.IsRegressive (fun _ ↦ q)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) :
    let x₁ : ℝ → ℂ := fun t ↦ T.deltaExp (fun _ ↦ q) t t₀
    let x₂ : ℝ → ℂ := fun t ↦ T.deltaExp (fun _ ↦ q) t t₀ *
      T.deltaIntegral (fun τ ↦ T.deltaExp (fun _ ↦ q) t₀ τ ^ 2 / (1 + q * (T.μ τ : ℂ))) t₀ t
    (∀ a b : ℂ, IsSolutionSigma T 0 (fun t ↦ -angleSq T (fun _ ↦ q) t)
        (fun t ↦ a * x₁ t + b * x₂ t)) ∧
      ∀ x, IsSolutionSigma T 0 (fun t ↦ -angleSq T (fun _ ↦ q) t) x →
        ∃ a b : ℂ, ∀ t ∈ T.kappa, x t = a * x₁ t + b * x₂ t := by
  intro x₁ x₂
  have hz' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (fun _ ↦ q) 0 t := fun t _ ↦
    T.hasDeltaDerivAt_const q t
  have hric : ∀ t ∈ T.kappa, (fun _ ↦ (0 : ℂ)) t + angleSq T (fun _ ↦ q) t +
      (0 : ℝ → ℂ) t * (fun _ ↦ q) (T.σ t) + (fun t ↦ -angleSq T (fun _ ↦ q) t) t = 0 :=
    fun t _ ↦ by simp
  obtain ⟨h₂, -, hd₂⟩ := riccati_second (isRegressive_zero T) hq hz' hric ht₀
  have h₁ := isSolutionSigma_deltaExp_of_riccati hq hz' hric ht₀
  have hfun : (fun t ↦ T.deltaExp (fun _ ↦ q) t t₀ * T.deltaIntegral (fun τ ↦
      T.deltaExp (T.circlePlus (T.circlePlus (fun _ ↦ q) (fun _ ↦ q)) 0) t₀ τ /
        (1 + (T.μ τ : ℂ) * (fun _ ↦ q) τ)) t₀ t) = x₂ := by
    funext t
    simp only [x₂]
    congr 1
    refine T.deltaIntegral_congr_on (fun τ hτ ↦ ?_) t₀ t
    have h0 : T.circlePlus (T.circlePlus (fun _ ↦ q) (fun _ ↦ q)) 0 =
        T.circlePlus (fun _ ↦ q) (fun _ ↦ q) := by
      funext s
      simp [circlePlus]
    simp only [h0]
    rw [T.deltaExp_circlePlus hq hq ht₀ hτ]
    ring
  rw [hfun] at h₂ hd₂
  refine ⟨fun a b ↦ h₁.linear_comb h₂ a b, fun x hx ↦ ?_⟩
  have hreg : IsRegressiveSigmaEq T 0 (fun t ↦ -angleSq T (fun _ ↦ q) t) :=
    ⟨isRegressive_zero T, by
      simpa only [angleSq, hilgerSquare, mul_comm q] using
        (isRdContinuous_div_one_add_mu (isRdContinuous_const T (q ^ 2))
          (isRdContinuous_const T q)).neg⟩
  obtain ⟨hreq, hiff⟩ := isSolutionSigma_iff (x := x) hreg
  obtain ⟨-, hiff₁⟩ := isSolutionSigma_iff (x := x₁) hreg
  obtain ⟨-, hiff₂⟩ := isSolutionSigma_iff (x := x₂) hreg
  refine IsFundamentalSystem.general_solution hreq
    ⟨hiff₁.mp h₁, hiff₂.mp h₂, fun t ht ↦ ?_⟩ (hiff.mp hx)
  have d₁ := T.hasDeltaDerivAt_deltaExp hq ht₀ ht.1
  rw [wronskian, d₁.deltaDeriv_eq ht, (hd₂ t ht.1).deltaDeriv_eq ht]
  have : x₁ t * ((fun _ ↦ q) t * x₂ t + T.deltaExp (fun _ ↦ q) t t₀ *
      T.deltaExp (T.circlePlus (T.circlePlus (fun _ ↦ q) (fun _ ↦ q)) 0) t₀ t) -
      (fun _ ↦ q) t * T.deltaExp (fun _ ↦ q) t t₀ * x₂ t =
      T.deltaExp (fun _ ↦ q) t t₀ * T.deltaExp (fun _ ↦ q) t t₀ *
        T.deltaExp (T.circlePlus (T.circlePlus (fun _ ↦ q) (fun _ ↦ q)) 0) t₀ t := by
    simp only [x₁]
    ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero (T.deltaExp_ne_zero _ _ _) (T.deltaExp_ne_zero _ _ _))
    (T.deltaExp_ne_zero _ _ _)

end TimeScale.SecondOrder
