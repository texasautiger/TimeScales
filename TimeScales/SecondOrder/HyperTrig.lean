/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SecondOrder.Wronskian

/-!
# Hyperbolic and trigonometric functions (Bohner & Peterson, §3.2)

We study the constant coefficient equation (3.8) `y^ΔΔ + α y^Δ + β y = 0` and introduce the
time scale hyperbolic and trigonometric functions.

## Main definitions

* `TimeScale.SecondOrder.coshΔ T p t s`, `TimeScale.SecondOrder.sinhΔ T p t s` (Definition 3.17).
* `TimeScale.SecondOrder.cosΔ T p t s`, `TimeScale.SecondOrder.sinΔ T p t s` (Definition 3.25).

## Main statements

* `TimeScale.SecondOrder.isRegressiveEq_const_iff` (Exercise 3.15),
  `TimeScale.SecondOrder.fundamental_deltaExp`
  (Theorem 3.16), `TimeScale.SecondOrder.hasDeltaDerivAt_coshΔ`,
  `TimeScale.SecondOrder.coshΔ_sq_sub_sinhΔ_sq` (Lemma 3.18),
  `TimeScale.SecondOrder.isSolution_coshΔ` (Exercise 3.20),
  `TimeScale.SecondOrder.fundamental_coshΔ_sinhΔ` (Theorem 3.21),
  `TimeScale.SecondOrder.fundamental_coshΔ_mul_deltaExp` (Theorem 3.24),
  `TimeScale.SecondOrder.hasDeltaDerivAt_cosΔ`,
  `TimeScale.SecondOrder.cosΔ_sq_add_sinΔ_sq` (Lemma 3.26),
  `TimeScale.SecondOrder.fundamental_cosΔ_sinΔ` (Theorem 3.31),
  `TimeScale.SecondOrder.fundamental_cosΔ_mul_deltaExp` (Theorem 3.32, Exercise 3.33).

## Implementation notes

Functions of two variables are written `f t s` and `Δ` acts on the first variable `t`.
The coefficients `α, β` and the roots `λ₁, λ₂` are complex; the book's real hypotheses
appear where the book needs them (Theorems 3.24, 3.31, 3.32).
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SecondOrder

open TimeScale

variable (T : TimeScale)

/-- **Definition 3.17.** `cosh_p(t, s) = (e_p(t, s) + e_{-p}(t, s)) / 2`. -/
noncomputable def coshΔ (p : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp p t s + T.deltaExp (-p) t s) / 2

/-- **Definition 3.17.** `sinh_p(t, s) = (e_p(t, s) - e_{-p}(t, s)) / 2`. -/
noncomputable def sinhΔ (p : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp p t s - T.deltaExp (-p) t s) / 2

/-- **Definition 3.25.** `cos_p(t, s) = (e_{ip}(t, s) + e_{-ip}(t, s)) / 2`. -/
noncomputable def cosΔ (p : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp (fun u ↦ Complex.I * p u) t s + T.deltaExp (fun u ↦ -Complex.I * p u) t s) / 2

/-- **Definition 3.25.** `sin_p(t, s) = (e_{ip}(t, s) - e_{-ip}(t, s)) / (2i)`. -/
noncomputable def sinΔ (p : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp (fun u ↦ Complex.I * p u) t s - T.deltaExp (fun u ↦ -Complex.I * p u) t s) /
    (2 * Complex.I)

variable {T}

/-! ### Auxiliary lemmas -/

/-- Functions that agree on `T` have the same `Δ`-derivative on `T^κ`. -/
theorem deltaDeriv_congr {y z : ℝ → ℂ} {t : ℝ} (hz : T.DeltaDifferentiableAt z t)
    (ht : t ∈ T.kappa) (h : ∀ u ∈ T, y u = z u) : T.deltaDeriv y t = T.deltaDeriv z t :=
  (hz.hasDeltaDerivAt.congr ht.1 fun u hu ↦ (h u hu).symm).deltaDeriv_eq ht

/-- Being a solution only depends on values on `T`. -/
theorem IsSolution.congr {p q f y z : ℝ → ℂ} (hy : IsSolution T p q f y)
    (h : ∀ u ∈ T, y u = z u) : IsSolution T p q f z := by
  have hD : ∀ t ∈ T.kappa, T.HasDeltaDerivAt z (T.deltaDeriv y t) t := fun t ht ↦
    (hy.1.1 t ht).hasDeltaDerivAt.congr ht.1 h
  have hDD : ∀ t ∈ T.kappa, T.deltaDeriv z t = T.deltaDeriv y t := fun t ht ↦
    (hD t ht).deltaDeriv_eq ht
  have h2 : ∀ t ∈ kappa2 T,
      T.HasDeltaDerivAt (T.deltaDeriv z) (T.deltaDeriv (T.deltaDeriv y) t) t := fun t ht ↦
    (hy.1.2 t ht).hasDeltaDerivAt.congr_kappa ht fun s hs ↦ (hDD s hs).symm
  refine ⟨⟨fun t ht ↦ (hD t ht).deltaDifferentiableAt,
    fun t ht ↦ (h2 t ht).deltaDifferentiableAt⟩, fun t ht ↦ ?_⟩
  rw [← hy.2 t ht, L2, L2, (h2 t ht).deltaDeriv_eq ht.1, hDD t ht.1, ← h t ht.1.1]

/-- The Wronskian on `T^κ` only depends on values on `T`. -/
theorem wronskian_congr {y₁ y₂ z₁ z₂ : ℝ → ℂ} {t : ℝ} (hz₁ : T.DeltaDifferentiableAt z₁ t)
    (hz₂ : T.DeltaDifferentiableAt z₂ t) (ht : t ∈ T.kappa) (h₁ : ∀ u ∈ T, y₁ u = z₁ u)
    (h₂ : ∀ u ∈ T, y₂ u = z₂ u) : wronskian T y₁ y₂ t = wronskian T z₁ z₂ t := by
  rw [wronskian, wronskian, deltaDeriv_congr hz₁ ht h₁, deltaDeriv_congr hz₂ ht h₂,
    h₁ t ht.1, h₂ t ht.1]

/-- `e_p(t, t₀)` only depends on the values of `p` on `T`. -/
theorem deltaExp_congr {p r : ℝ → ℂ} (h : ∀ s ∈ T, p s = r s) (t t₀ : ℝ) :
    T.deltaExp p t t₀ = T.deltaExp r t t₀ := by
  unfold deltaExp
  rw [T.deltaIntegral_congr_on (g := fun s ↦ cylinder (T.μ s) (r s))
    (fun s hs ↦ by simp only [h s hs])]

/-- A sufficient condition for `L₂ y = f` in terms of given first and second derivatives. -/
theorem isSolution_of_hasDeltaDerivAt {p q f y y' y'' : ℝ → ℂ}
    (h1 : ∀ t ∈ T.kappa, T.HasDeltaDerivAt y (y' t) t)
    (h2 : ∀ t ∈ kappa2 T, T.HasDeltaDerivAt y' (y'' t) t)
    (hL : ∀ t ∈ kappa2 T, y'' t + p t * y' t + q t * y t = f t) : IsSolution T p q f y := by
  have hDD : ∀ t ∈ T.kappa, T.deltaDeriv y t = y' t := fun t ht ↦ (h1 t ht).deltaDeriv_eq ht
  have h2' : ∀ t ∈ kappa2 T, T.HasDeltaDerivAt (T.deltaDeriv y) (y'' t) t := fun t ht ↦
    (h2 t ht).congr_kappa ht fun s hs ↦ (hDD s hs).symm
  refine ⟨⟨fun t ht ↦ (h1 t ht).deltaDifferentiableAt,
    fun t ht ↦ (h2' t ht).deltaDifferentiableAt⟩, fun t ht ↦ ?_⟩
  rw [L2, (h2' t ht).deltaDeriv_eq ht.1, hDD t ht.1]
  exact hL t ht

/-- `Δ`-derivative of `e_λ(·, t₀)` for a constant `λ`. -/
theorem deltaDeriv_deltaExp_const {l : ℂ} (hl : T.IsRegressive (fun _ ↦ l)) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ T) (ht : t ∈ T.kappa) :
    T.deltaDeriv (fun s ↦ T.deltaExp (fun _ ↦ l) s t₀) t = l * T.deltaExp (fun _ ↦ l) t t₀ :=
  (T.hasDeltaDerivAt_deltaExp hl ht₀ ht.1).deltaDeriv_eq ht

/-- `e_λ(·, t₀)` solves (3.8) when `λ` is a regressive root of (3.9). -/
theorem isSolution_deltaExp_const {α β l : ℂ} (hl : T.IsRegressive (fun _ ↦ l))
    (hchar : l ^ 2 + α * l + β = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsSolution T (fun _ ↦ α) (fun _ ↦ β) 0 (fun t ↦ T.deltaExp (fun _ ↦ l) t t₀) := by
  refine isSolution_of_hasDeltaDerivAt (y' := fun t ↦ l * T.deltaExp (fun _ ↦ l) t t₀)
    (y'' := fun t ↦ l * (l * T.deltaExp (fun _ ↦ l) t t₀))
    (fun t ht ↦ T.hasDeltaDerivAt_deltaExp hl ht₀ ht.1)
    (fun t ht ↦ (T.hasDeltaDerivAt_deltaExp hl ht₀ ht.1.1).const_mul l) fun t _ ↦ ?_
  simp only [Pi.zero_apply]
  linear_combination T.deltaExp (fun _ ↦ l) t t₀ * hchar

/-- `1 - μα + μ²β = (1 + μλ₁)(1 + μλ₂)` when `λ₁ + λ₂ = -α`, `λ₁λ₂ = β`. -/
theorem one_sub_mu_mul_add_eq {α β l₁ l₂ : ℂ} (hsum : l₁ + l₂ = -α) (hprod : l₁ * l₂ = β)
    (t : ℝ) : 1 - (T.μ t : ℂ) * α + (T.μ t : ℂ) ^ 2 * β =
      (1 + T.μ t • l₁) * (1 + T.μ t • l₂) := by
  simp only [Complex.real_smul]
  linear_combination (-(T.μ t : ℂ)) * hsum - (T.μ t : ℂ) ^ 2 * hprod

/-- If `μβ - α ∈ ℛ`, the roots `λ₁, λ₂` are regressive. -/
theorem isRegressive_roots {α β l₁ l₂ : ℂ} (hsum : l₁ + l₂ = -α) (hprod : l₁ * l₂ = β)
    (hreg : T.IsRegressive (fun t ↦ (T.μ t : ℂ) * β - α)) :
    T.IsRegressive (fun _ ↦ l₁) ∧ T.IsRegressive (fun _ ↦ l₂) := by
  have h : ∀ t ∈ T.kappa, (1 + T.μ t • l₁) * (1 + T.μ t • l₂) ≠ 0 := fun t ht ↦ by
    rw [← one_sub_mu_mul_add_eq hsum hprod t]
    convert hreg.regressive t ht using 1
    simp only [Complex.real_smul]
    ring
  exact ⟨⟨isRdContinuous_const T l₁, fun t ht ↦ left_ne_zero_of_mul (h t ht)⟩,
    ⟨isRdContinuous_const T l₂, fun t ht ↦ right_ne_zero_of_mul (h t ht)⟩⟩

/-- `λ₁ ⊕ λ₂ = μβ - α`. -/
theorem circlePlus_roots {α β l₁ l₂ : ℂ} (hsum : l₁ + l₂ = -α) (hprod : l₁ * l₂ = β) (t : ℝ) :
    T.circlePlus (fun _ ↦ l₁) (fun _ ↦ l₂) t = (T.μ t : ℂ) * β - α := by
  simp only [circlePlus, Complex.real_smul]
  linear_combination hsum + (T.μ t : ℂ) * hprod

/-- Wronskian of two linear combinations of `e_{λ₁}(·, t₀)` and `e_{λ₂}(·, t₀)`. -/
theorem wronskian_deltaExp_comb {l₁ l₂ : ℂ} (hl₁ : T.IsRegressive (fun _ ↦ l₁))
    (hl₂ : T.IsRegressive (fun _ ↦ l₂)) (a₁ b₁ a₂ b₂ : ℂ) {t₀ t : ℝ} (ht₀ : t₀ ∈ T)
    (ht : t ∈ T.kappa) :
    wronskian T (fun s ↦ a₁ * T.deltaExp (fun _ ↦ l₁) s t₀ + b₁ * T.deltaExp (fun _ ↦ l₂) s t₀)
        (fun s ↦ a₂ * T.deltaExp (fun _ ↦ l₁) s t₀ + b₂ * T.deltaExp (fun _ ↦ l₂) s t₀) t =
      (a₁ * b₂ - a₂ * b₁) * (l₂ - l₁) *
        T.deltaExp (T.circlePlus (fun _ ↦ l₁) (fun _ ↦ l₂)) t t₀ := by
  have d₁ := T.hasDeltaDerivAt_deltaExp hl₁ ht₀ ht.1
  have d₂ := T.hasDeltaDerivAt_deltaExp hl₂ ht₀ ht.1
  rw [wronskian, ((d₁.const_mul a₁).add (d₂.const_mul b₁)).deltaDeriv_eq ht,
    ((d₁.const_mul a₂).add (d₂.const_mul b₂)).deltaDeriv_eq ht,
    T.deltaExp_circlePlus hl₁ hl₂ ht.1 ht₀]
  ring

theorem deltaDifferentiableAt_deltaExp_comb {l₁ l₂ : ℂ} (hl₁ : T.IsRegressive (fun _ ↦ l₁))
    (hl₂ : T.IsRegressive (fun _ ↦ l₂)) (a b : ℂ) {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    T.DeltaDifferentiableAt
      (fun s ↦ a * T.deltaExp (fun _ ↦ l₁) s t₀ + b * T.deltaExp (fun _ ↦ l₂) s t₀) t :=
  (((T.hasDeltaDerivAt_deltaExp hl₁ ht₀ ht).const_mul a).add
    ((T.hasDeltaDerivAt_deltaExp hl₂ ht₀ ht).const_mul b)).deltaDifferentiableAt

/-- Solutions, Wronskian and initial values for linear combinations of `e_{λ₁}`, `e_{λ₂}`
(the common core of Theorems 3.16, 3.24 and 3.32). -/
theorem deltaExp_comb_facts {α β l₁ l₂ : ℂ} (hsum : l₁ + l₂ = -α) (hprod : l₁ * l₂ = β)
    (hl₁ : T.IsRegressive (fun _ ↦ l₁)) (hl₂ : T.IsRegressive (fun _ ↦ l₂)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T.kappa) {y : ℝ → ℂ} {a b : ℂ}
    (hy : ∀ s ∈ T, y s = a * T.deltaExp (fun _ ↦ l₁) s t₀ + b * T.deltaExp (fun _ ↦ l₂) s t₀) :
    IsSolution T (fun _ ↦ α) (fun _ ↦ β) 0 y ∧ y t₀ = a + b ∧
      T.deltaDeriv y t₀ = a * l₁ + b * l₂ := by
  have hs₁ := isSolution_deltaExp_const (α := α) (β := β) hl₁
    (by linear_combination l₁ * hsum - hprod) ht₀.1
  have hs₂ := isSolution_deltaExp_const (α := α) (β := β) hl₂
    (by linear_combination l₂ * hsum - hprod) ht₀.1
  have hc := hs₁.linear_comb hs₂ a b
  refine ⟨hc.congr fun s hs ↦ (hy s hs).symm, by rw [hy t₀ ht₀.1]; simp, ?_⟩
  rw [deltaDeriv_congr (hc.1.1 t₀ ht₀) ht₀ hy, deltaDeriv_linear_comb hs₁.1 hs₂.1 a b ht₀,
    deltaDeriv_deltaExp_const hl₁ ht₀.1 ht₀, deltaDeriv_deltaExp_const hl₂ ht₀.1 ht₀]
  simp only [deltaExp_self]
  ring

/-- If `ρ (1 + μ p) = k` on `T` and `p + k` is regressive, then
`ρ` is regressive and `ρ ⊕ p = p + k` on `T`. -/
theorem isRegressive_of_mul_one_add {ρ : ℝ → ℂ} {p k : ℂ} (hρ : T.IsRdContinuous ρ)
    (hk : T.IsRegressive (fun _ ↦ p + k))
    (h : ∀ u ∈ T, ρ u * (1 + (T.μ u : ℂ) * p) = k) :
    T.IsRegressive ρ ∧ ∀ u ∈ T, T.circlePlus ρ (fun _ ↦ p) u = p + k := by
  refine ⟨⟨hρ, fun t ht h0 ↦ hk.regressive t ht ?_⟩, fun u hu ↦ ?_⟩
  · have key : (1 + T.μ t • ρ t) * (1 + (T.μ t : ℂ) * p) = 1 + T.μ t • (p + k) := by
      simp only [Complex.real_smul]
      linear_combination (T.μ t : ℂ) * h t ht.1
    rw [← key, h0, zero_mul]
  · simp only [circlePlus, Complex.real_smul]
    linear_combination h u hu

/-- `e_ρ e_p = e_{p+k}` under the hypotheses of `isRegressive_of_mul_one_add`. -/
theorem deltaExp_mul_deltaExp_const {ρ : ℝ → ℂ} {p k : ℂ} (hρ : T.IsRdContinuous ρ)
    (hp : T.IsRegressive (fun _ ↦ p)) (hk : T.IsRegressive (fun _ ↦ p + k))
    (h : ∀ u ∈ T, ρ u * (1 + (T.μ u : ℂ) * p) = k) {s t₀ : ℝ} (hs : s ∈ T) (ht₀ : t₀ ∈ T) :
    T.deltaExp ρ s t₀ * T.deltaExp (fun _ ↦ p) s t₀ = T.deltaExp (fun _ ↦ p + k) s t₀ := by
  obtain ⟨hρr, hcp⟩ := isRegressive_of_mul_one_add hρ hk h
  rw [← T.deltaExp_circlePlus hρr hp hs ht₀, deltaExp_congr hcp]


/-- **Exercise 3.15.** If `λ₁ + λ₂ = -α` and `λ₁ λ₂ = β`, then (3.8) is regressive iff
`λ₁, λ₂` are regressive. -/
theorem isRegressiveEq_const_iff {α β l₁ l₂ : ℂ} (hsum : l₁ + l₂ = -α) (hprod : l₁ * l₂ = β) :
    IsRegressiveEq T (fun _ ↦ α) (fun _ ↦ β) 0 ↔
      T.IsRegressive (fun _ ↦ l₁) ∧ T.IsRegressive (fun _ ↦ l₂) := by
  constructor
  · intro h
    refine isRegressive_roots hsum hprod ⟨isRdContinuous_mu_complex.mul
      (isRdContinuous_const T β) |>.sub (isRdContinuous_const T α), fun t ht ↦ ?_⟩
    convert h.regressive t ht using 1
    simp only [Complex.real_smul]
    ring
  · rintro ⟨h₁, h₂⟩
    refine ⟨isRdContinuous_const T α, isRdContinuous_const T β, isRdContinuous_const T 0,
      fun t ht ↦ ?_⟩
    rw [one_sub_mu_mul_add_eq hsum hprod t]
    exact mul_ne_zero (h₁.regressive t ht) (h₂.regressive t ht)

/-- **Theorem 3.16.** If `α² - 4β ≠ 0`, i.e. the characteristic equation (3.9)
`λ² + αλ + β = 0` has distinct roots `λ₁ ≠ λ₂`, and `μβ - α ∈ ℛ`, then `e_{λ₁}(·, t₀)`,
`e_{λ₂}(·, t₀)` form a fundamental system of (3.8), and the IVP (3.11) is solved by
`y = (y₀ λ₂ - y₀')/(λ₂ - λ₁) e_{λ₁} + (y₀' - λ₁ y₀)/(λ₂ - λ₁) e_{λ₂}`. -/
theorem fundamental_deltaExp {α β l₁ l₂ : ℂ} (hsum : l₁ + l₂ = -α) (hprod : l₁ * l₂ = β)
    (hne : l₁ ≠ l₂) (hreg : T.IsRegressive (fun t ↦ (T.μ t : ℂ) * β - α)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T.kappa) (y₀ y₀' : ℂ) :
    IsFundamentalSystem T (fun _ ↦ α) (fun _ ↦ β)
        (fun t ↦ T.deltaExp (fun _ ↦ l₁) t t₀) (fun t ↦ T.deltaExp (fun _ ↦ l₂) t t₀) ∧
      (∀ t ∈ T.kappa, wronskian T (fun t ↦ T.deltaExp (fun _ ↦ l₁) t t₀)
          (fun t ↦ T.deltaExp (fun _ ↦ l₂) t t₀) t =
        (l₂ - l₁) * T.deltaExp (T.circlePlus (fun _ ↦ l₁) (fun _ ↦ l₂)) t t₀) ∧
      let y : ℝ → ℂ := fun t ↦
        (y₀ * l₂ - y₀') / (l₂ - l₁) * T.deltaExp (fun _ ↦ l₁) t t₀ +
          (y₀' - l₁ * y₀) / (l₂ - l₁) * T.deltaExp (fun _ ↦ l₂) t t₀
      IsSolution T (fun _ ↦ α) (fun _ ↦ β) 0 y ∧ y t₀ = y₀ ∧ T.deltaDeriv y t₀ = y₀' := by
  obtain ⟨hl₁, hl₂⟩ := isRegressive_roots hsum hprod hreg
  have hd : l₂ - l₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hW : ∀ t ∈ T.kappa, wronskian T (fun t ↦ T.deltaExp (fun _ ↦ l₁) t t₀)
      (fun t ↦ T.deltaExp (fun _ ↦ l₂) t t₀) t =
      (l₂ - l₁) * T.deltaExp (T.circlePlus (fun _ ↦ l₁) (fun _ ↦ l₂)) t t₀ := fun t ht ↦ by
    have h := wronskian_deltaExp_comb hl₁ hl₂ 1 0 0 1 ht₀.1 ht
    simp only [one_mul, zero_mul, add_zero, zero_add, mul_one, mul_zero, sub_zero] at h
    exact h
  have hs₁ := isSolution_deltaExp_const (α := α) (β := β) hl₁
    (by linear_combination l₁ * hsum - hprod) ht₀.1
  have hs₂ := isSolution_deltaExp_const (α := α) (β := β) hl₂
    (by linear_combination l₂ * hsum - hprod) ht₀.1
  refine ⟨⟨hs₁, hs₂, fun t ht ↦ ?_⟩, hW, ?_⟩
  · rw [hW t ht]
    exact mul_ne_zero hd (T.deltaExp_ne_zero _ _ _)
  intro y
  obtain ⟨h1, h2, h3⟩ := deltaExp_comb_facts (y := y) hsum hprod hl₁ hl₂ ht₀ (fun _ _ ↦ rfl)
  refine ⟨h1, ?_, ?_⟩
  · rw [h2]
    field_simp
    ring
  · rw [h3]
    field_simp
    ring

/-- If `p ∈ C_rd` and `-μp² ∈ ℛ`, then `p, -p ∈ ℛ`. -/
theorem isRegressive_pm {p : ℝ → ℂ} (hprd : T.IsRdContinuous p)
    (hp : T.IsRegressive (fun t ↦ -(T.μ t : ℂ) * p t ^ 2)) :
    T.IsRegressive p ∧ T.IsRegressive (-p) := by
  have key : ∀ t, 1 + T.μ t • (-(T.μ t : ℂ) * p t ^ 2) =
      (1 + T.μ t • p t) * (1 + T.μ t • (-p) t) := fun t ↦ by
    simp only [Pi.neg_apply, Complex.real_smul]
    ring
  refine ⟨⟨hprd, fun t ht h ↦ hp.regressive t ht ?_⟩,
    ⟨hprd.neg, fun t ht h ↦ hp.regressive t ht ?_⟩⟩
  · rw [key, h, zero_mul]
  · rw [key, h, mul_zero]

/-- **Lemma 3.18.** If `-μp² ∈ ℛ`, then `cosh_p^Δ = p sinh_p` and `sinh_p^Δ = p cosh_p`. -/
theorem hasDeltaDerivAt_coshΔ {p : ℝ → ℂ} (hprd : T.IsRdContinuous p)
    (hp : T.IsRegressive (fun t ↦ -(T.μ t : ℂ) * p t ^ 2)) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun u ↦ coshΔ T p u s) (p t * sinhΔ T p t s) t ∧
      T.HasDeltaDerivAt (fun u ↦ sinhΔ T p u s) (p t * coshΔ T p t s) t := by
  obtain ⟨h₁, h₂⟩ := isRegressive_pm hprd hp
  have d₁ := T.hasDeltaDerivAt_deltaExp h₁ hs ht
  have d₂ := T.hasDeltaDerivAt_deltaExp h₂ hs ht
  constructor
  · have h := (d₁.add d₂).const_mul (1 / 2 : ℂ)
    have hf : (fun u ↦ coshΔ T p u s) =
        fun u ↦ 1 / 2 * (T.deltaExp p u s + T.deltaExp (-p) u s) := by
      funext u; simp only [coshΔ]; ring
    rw [hf]
    convert h using 1
    simp only [sinhΔ, Pi.neg_apply]
    ring
  · have h := (d₁.sub d₂).const_mul (1 / 2 : ℂ)
    have hf : (fun u ↦ sinhΔ T p u s) =
        fun u ↦ 1 / 2 * (T.deltaExp p u s - T.deltaExp (-p) u s) := by
      funext u; simp only [sinhΔ]; ring
    rw [hf]
    convert h using 1
    simp only [coshΔ, Pi.neg_apply]
    ring

/-- **Lemma 3.18.** If `-μp² ∈ ℛ`, then `cosh_p² - sinh_p² = e_{-μp²}`. -/
theorem coshΔ_sq_sub_sinhΔ_sq {p : ℝ → ℂ} (hprd : T.IsRdContinuous p)
    (hp : T.IsRegressive (fun t ↦ -(T.μ t : ℂ) * p t ^ 2)) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    coshΔ T p t s ^ 2 - sinhΔ T p t s ^ 2 =
      T.deltaExp (fun u ↦ -(T.μ u : ℂ) * p u ^ 2) t s := by
  obtain ⟨h₁, h₂⟩ := isRegressive_pm hprd hp
  have hc : T.circlePlus p (-p) = fun u ↦ -(T.μ u : ℂ) * p u ^ 2 := by
    funext u
    simp only [circlePlus, Pi.neg_apply, Complex.real_smul]
    ring
  rw [← hc, T.deltaExp_circlePlus h₁ h₂ ht hs, coshΔ, sinhΔ]
  ring

/-- **Exercise 3.20.** If `-γ²μ ∈ ℛ`, then `cosh_γ(·, t₀)` and `sinh_γ(·, t₀)` solve (3.12)
`y^ΔΔ - γ² y = 0`. -/
theorem isSolution_coshΔ {γ : ℂ} (hγ : T.IsRegressive (fun t ↦ -γ ^ 2 * (T.μ t : ℂ)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsSolution T 0 (fun _ ↦ -γ ^ 2) 0 (fun t ↦ coshΔ T (fun _ ↦ γ) t t₀) ∧
      IsSolution T 0 (fun _ ↦ -γ ^ 2) 0 (fun t ↦ sinhΔ T (fun _ ↦ γ) t t₀) := by
  have hp : T.IsRegressive (fun t ↦ -(T.μ t : ℂ) * (fun _ ↦ γ) t ^ 2) := by
    convert hγ using 1
    funext t
    ring
  have d := fun t (ht : t ∈ T) ↦ hasDeltaDerivAt_coshΔ (isRdContinuous_const T γ) hp ht₀ ht
  constructor
  · refine isSolution_of_hasDeltaDerivAt (y' := fun t ↦ γ * sinhΔ T (fun _ ↦ γ) t t₀)
      (y'' := fun t ↦ γ * (γ * coshΔ T (fun _ ↦ γ) t t₀)) (fun t ht ↦ (d t ht.1).1)
      (fun t ht ↦ (d t ht.1.1).2.const_mul γ) fun t _ ↦ ?_
    simp only [Pi.zero_apply]
    ring
  · refine isSolution_of_hasDeltaDerivAt (y' := fun t ↦ γ * coshΔ T (fun _ ↦ γ) t t₀)
      (y'' := fun t ↦ γ * (γ * sinhΔ T (fun _ ↦ γ) t t₀)) (fun t ht ↦ (d t ht.1).2)
      (fun t ht ↦ (d t ht.1.1).1.const_mul γ) fun t _ ↦ ?_
    simp only [Pi.zero_apply]
    ring

/-- **Theorem 3.21.** If `γ ≠ 0` and `-γ²μ ∈ ℛ`, then `cosh_γ(·, t₀)`, `sinh_γ(·, t₀)` form a
fundamental system of (3.12) `y^ΔΔ - γ² y = 0`. -/
theorem fundamental_coshΔ_sinhΔ {γ : ℂ} (hγ0 : γ ≠ 0)
    (hγ : T.IsRegressive (fun t ↦ -γ ^ 2 * (T.μ t : ℂ))) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsFundamentalSystem T 0 (fun _ ↦ -γ ^ 2)
      (fun t ↦ coshΔ T (fun _ ↦ γ) t t₀) (fun t ↦ sinhΔ T (fun _ ↦ γ) t t₀) := by
  have hp : T.IsRegressive (fun t ↦ -(T.μ t : ℂ) * (fun _ ↦ γ) t ^ 2) := by
    convert hγ using 1
    funext t
    ring
  obtain ⟨h₁, h₂⟩ := isSolution_coshΔ hγ ht₀
  refine ⟨h₁, h₂, fun t ht ↦ ?_⟩
  have d := hasDeltaDerivAt_coshΔ (isRdContinuous_const T γ) hp ht₀ ht.1
  rw [wronskian, d.1.deltaDeriv_eq ht, d.2.deltaDeriv_eq ht]
  have h := coshΔ_sq_sub_sinhΔ_sq (isRdContinuous_const T γ) hp ht₀ ht.1
  have : coshΔ T (fun _ ↦ γ) t t₀ * (γ * coshΔ T (fun _ ↦ γ) t t₀) -
      γ * sinhΔ T (fun _ ↦ γ) t t₀ * sinhΔ T (fun _ ↦ γ) t t₀ =
      γ * T.deltaExp (fun u ↦ -(T.μ u : ℂ) * (fun _ ↦ γ) u ^ 2) t t₀ := by
    rw [← h]; ring
  rw [this]
  exact mul_ne_zero hγ0 (T.deltaExp_ne_zero _ _ _)

/-- **Theorem 3.24.** Suppose `α² - 4β > 0`, `p = -α/2`, `q = √(α² - 4β)/2`, and `p`, `μβ - α`
are regressive. Then `cosh_{q/(1+μp)}(·, t₀) e_p(·, t₀)` and `sinh_{q/(1+μp)}(·, t₀) e_p(·, t₀)`
form a fundamental system of (3.8) with Wronskian `q e_{μβ-α}(·, t₀)`, and the IVP (3.11) is
solved by `[y₀ cosh_{q/(1+μp)} + (y₀' - p y₀)/q sinh_{q/(1+μp)}] e_p`. -/
theorem fundamental_coshΔ_mul_deltaExp {α β : ℝ} (hd : 0 < α ^ 2 - 4 * β)
    (hp : T.IsRegressive (fun _ ↦ ((-α / 2 : ℝ) : ℂ)))
    (hreg : T.IsRegressive (fun t ↦ ((T.μ t * β - α : ℝ) : ℂ))) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa)
    (y₀ y₀' : ℂ) :
    let p : ℂ := ((-α / 2 : ℝ) : ℂ)
    let q : ℂ := ((Real.sqrt (α ^ 2 - 4 * β) / 2 : ℝ) : ℂ)
    let r : ℝ → ℂ := fun t ↦ q / (1 + (T.μ t : ℂ) * p)
    let y₁ : ℝ → ℂ := fun t ↦ coshΔ T r t t₀ * T.deltaExp (fun _ ↦ p) t t₀
    let y₂ : ℝ → ℂ := fun t ↦ sinhΔ T r t t₀ * T.deltaExp (fun _ ↦ p) t t₀
    let y : ℝ → ℂ := fun t ↦
      (y₀ * coshΔ T r t t₀ + (y₀' - p * y₀) / q * sinhΔ T r t t₀) * T.deltaExp (fun _ ↦ p) t t₀
    IsFundamentalSystem T (fun _ ↦ (α : ℂ)) (fun _ ↦ (β : ℂ)) y₁ y₂ ∧
      (∀ t ∈ T.kappa, wronskian T y₁ y₂ t =
        q * T.deltaExp (fun s ↦ ((T.μ s * β - α : ℝ) : ℂ)) t t₀) ∧
      IsSolution T (fun _ ↦ (α : ℂ)) (fun _ ↦ (β : ℂ)) 0 y ∧ y t₀ = y₀ ∧
        T.deltaDeriv y t₀ = y₀' := by
  intro p q r y₁ y₂ y
  have hreg' : T.IsRegressive (fun t ↦ (T.μ t : ℂ) * β - α) := by
    convert hreg using 1
    funext t
    push_cast
    ring
  have hD : ∀ u ∈ T, 1 + (T.μ u : ℂ) * p ≠ 0 := fun u hu ↦ by
    simpa only [Complex.real_smul] using hp.one_add_mu_smul_ne_zero hu
  have hr_rd : T.IsRdContinuous r :=
    isRdContinuous_div_one_add_mu (isRdContinuous_const T q) (isRdContinuous_const T p)
  have hrm : ∀ u ∈ T, r u * (1 + (T.μ u : ℂ) * p) = q := fun u hu ↦
    div_mul_cancel₀ _ (hD u hu)
  have hS : (Real.sqrt (α ^ 2 - 4 * β) : ℂ) ^ 2 = (α : ℂ) ^ 2 - 4 * β := by
    exact_mod_cast Real.sq_sqrt hd.le
  have hq0 : q ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsum : (p + q) + (p + -q) = -(α : ℂ) := by simp only [p]; push_cast; ring
  have hprod : (p + q) * (p + -q) = (β : ℂ) := by
    simp only [p, q]; push_cast; linear_combination (-1 / 4 : ℂ) * hS
  obtain ⟨hl₁, hl₂⟩ := isRegressive_roots hsum hprod hreg'
  have e₁ := fun s (hs : s ∈ T) ↦ deltaExp_mul_deltaExp_const hr_rd hp hl₁ hrm hs ht₀.1
  have e₂ := fun s (hs : s ∈ T) ↦ deltaExp_mul_deltaExp_const (ρ := -r) (k := -q) hr_rd.neg hp
    hl₂ (fun u hu ↦ by rw [Pi.neg_apply, neg_mul, hrm u hu]) hs ht₀.1
  have hy₁ : ∀ s ∈ T, y₁ s = 1 / 2 * T.deltaExp (fun _ ↦ p + q) s t₀ +
      1 / 2 * T.deltaExp (fun _ ↦ p + -q) s t₀ := fun s hs ↦ by
    simp only [y₁, coshΔ]
    linear_combination (1 / 2 : ℂ) * e₁ s hs + (1 / 2 : ℂ) * e₂ s hs
  have hy₂ : ∀ s ∈ T, y₂ s = 1 / 2 * T.deltaExp (fun _ ↦ p + q) s t₀ +
      (-1 / 2) * T.deltaExp (fun _ ↦ p + -q) s t₀ := fun s hs ↦ by
    simp only [y₂, sinhΔ]
    linear_combination (1 / 2 : ℂ) * e₁ s hs - (1 / 2 : ℂ) * e₂ s hs
  set c := (y₀' - p * y₀) / q with hc
  have hy : ∀ s ∈ T, y s = (y₀ / 2 + c / 2) * T.deltaExp (fun _ ↦ p + q) s t₀ +
      (y₀ / 2 - c / 2) * T.deltaExp (fun _ ↦ p + -q) s t₀ := fun s hs ↦ by
    simp only [y, coshΔ, sinhΔ]
    linear_combination (y₀ / 2 + c / 2) * e₁ s hs + (y₀ / 2 - c / 2) * e₂ s hs
  obtain ⟨f₁, -, -⟩ := deltaExp_comb_facts hsum hprod hl₁ hl₂ ht₀ hy₁
  obtain ⟨f₂, -, -⟩ := deltaExp_comb_facts hsum hprod hl₁ hl₂ ht₀ hy₂
  obtain ⟨f, f0, f1⟩ := deltaExp_comb_facts hsum hprod hl₁ hl₂ ht₀ hy
  have hW : ∀ t ∈ T.kappa, wronskian T y₁ y₂ t =
      q * T.deltaExp (fun s ↦ ((T.μ s * β - α : ℝ) : ℂ)) t t₀ := fun t ht ↦ by
    rw [wronskian_congr (deltaDifferentiableAt_deltaExp_comb hl₁ hl₂ _ _ ht₀.1 ht.1)
      (deltaDifferentiableAt_deltaExp_comb hl₁ hl₂ _ _ ht₀.1 ht.1) ht hy₁ hy₂,
      wronskian_deltaExp_comb hl₁ hl₂ _ _ _ _ ht₀.1 ht,
      deltaExp_congr (r := fun s ↦ ((T.μ s * β - α : ℝ) : ℂ))
        (fun s _ ↦ by rw [circlePlus_roots hsum hprod s]; push_cast; ring)]
    ring
  refine ⟨⟨f₁, f₂, fun t ht ↦ ?_⟩, hW, f, by rw [f0]; ring, ?_⟩
  · rw [hW t ht]
    exact mul_ne_zero hq0 (T.deltaExp_ne_zero _ _ _)
  · rw [f1, hc]
    field_simp
    ring

/-- If `p ∈ C_rd` and `μp² ∈ ℛ`, then `ip, -ip ∈ ℛ`. -/
theorem isRegressive_I_mul {p : ℝ → ℂ} (hprd : T.IsRdContinuous p)
    (hp : T.IsRegressive (fun t ↦ (T.μ t : ℂ) * p t ^ 2)) :
    T.IsRegressive (fun u ↦ Complex.I * p u) ∧ T.IsRegressive (fun u ↦ -Complex.I * p u) := by
  have key : ∀ t, 1 + T.μ t • ((T.μ t : ℂ) * p t ^ 2) =
      (1 + T.μ t • (Complex.I * p t)) * (1 + T.μ t • (-Complex.I * p t)) := fun t ↦ by
    simp only [Complex.real_smul]
    linear_combination ((T.μ t : ℂ) ^ 2 * p t ^ 2) * Complex.I_sq
  refine ⟨⟨hprd.const_mul _, fun t ht h ↦ hp.regressive t ht ?_⟩,
    ⟨hprd.const_mul _, fun t ht h ↦ hp.regressive t ht ?_⟩⟩
  · rw [key, h, zero_mul]
  · rw [key, h, mul_zero]

theorem sinΔ_eq (p : ℝ → ℂ) (t s : ℝ) :
    sinΔ T p t s = -Complex.I / 2 *
      (T.deltaExp (fun u ↦ Complex.I * p u) t s - T.deltaExp (fun u ↦ -Complex.I * p u) t s) := by
  rw [sinΔ, div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  linear_combination (T.deltaExp (fun u ↦ Complex.I * p u) t s -
    T.deltaExp (fun u ↦ -Complex.I * p u) t s) * Complex.I_sq

/-- **Lemma 3.26.** If `μp² ∈ ℛ`, then `cos_p^Δ = -p sin_p` and `sin_p^Δ = p cos_p`. -/
theorem hasDeltaDerivAt_cosΔ {p : ℝ → ℂ} (hprd : T.IsRdContinuous p)
    (hp : T.IsRegressive (fun t ↦ (T.μ t : ℂ) * p t ^ 2)) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun u ↦ cosΔ T p u s) (-p t * sinΔ T p t s) t ∧
      T.HasDeltaDerivAt (fun u ↦ sinΔ T p u s) (p t * cosΔ T p t s) t := by
  obtain ⟨h₁, h₂⟩ := isRegressive_I_mul hprd hp
  have d₁ := T.hasDeltaDerivAt_deltaExp h₁ hs ht
  have d₂ := T.hasDeltaDerivAt_deltaExp h₂ hs ht
  constructor
  · have h := (d₁.add d₂).const_mul (1 / 2 : ℂ)
    have hf : (fun u ↦ cosΔ T p u s) = fun u ↦ 1 / 2 *
        (T.deltaExp (fun u ↦ Complex.I * p u) u s + T.deltaExp (fun u ↦ -Complex.I * p u) u s) := by
      funext u; simp only [cosΔ]; ring
    rw [hf]
    convert h using 1
    rw [sinΔ_eq]
    ring
  · have h := (d₁.sub d₂).const_mul (-Complex.I / 2)
    have hf : (fun u ↦ sinΔ T p u s) = fun u ↦ -Complex.I / 2 *
        (T.deltaExp (fun u ↦ Complex.I * p u) u s - T.deltaExp (fun u ↦ -Complex.I * p u) u s) := by
      funext u; exact sinΔ_eq p u s
    rw [hf]
    convert h using 1
    simp only [cosΔ]
    linear_combination ((p t * (T.deltaExp (fun u ↦ Complex.I * p u) t s +
      T.deltaExp (fun u ↦ -Complex.I * p u) t s)) / 2) * Complex.I_sq

/-- **Lemma 3.26.** If `μp² ∈ ℛ`, then `cos_p² + sin_p² = e_{μp²}`. -/
theorem cosΔ_sq_add_sinΔ_sq {p : ℝ → ℂ} (hprd : T.IsRdContinuous p)
    (hp : T.IsRegressive (fun t ↦ (T.μ t : ℂ) * p t ^ 2)) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    cosΔ T p t s ^ 2 + sinΔ T p t s ^ 2 = T.deltaExp (fun u ↦ (T.μ u : ℂ) * p u ^ 2) t s := by
  obtain ⟨h₁, h₂⟩ := isRegressive_I_mul hprd hp
  have hc : ∀ u ∈ T, T.circlePlus (fun u ↦ Complex.I * p u) (fun u ↦ -Complex.I * p u) u =
      (T.μ u : ℂ) * p u ^ 2 := fun u _ ↦ by
    simp only [circlePlus, Complex.real_smul]
    linear_combination (-((T.μ u : ℂ) * p u ^ 2)) * Complex.I_sq
  rw [← deltaExp_congr hc, T.deltaExp_circlePlus h₁ h₂ ht hs, cosΔ, sinΔ_eq]
  linear_combination ((T.deltaExp (fun u ↦ Complex.I * p u) t s -
    T.deltaExp (fun u ↦ -Complex.I * p u) t s) ^ 2 / 4) * Complex.I_sq

/-- **Theorem 3.31.** If `γ > 0`, then `cos_γ(·, t₀)`, `sin_γ(·, t₀)` form a fundamental system
of (3.14) `y^ΔΔ + γ² y = 0`. -/
theorem fundamental_cosΔ_sinΔ {γ : ℝ} (hγ : 0 < γ) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) :
    IsFundamentalSystem T 0 (fun _ ↦ ((γ ^ 2 : ℝ) : ℂ))
      (fun t ↦ cosΔ T (fun _ ↦ (γ : ℂ)) t t₀) (fun t ↦ sinΔ T (fun _ ↦ (γ : ℂ)) t t₀) := by
  have hp : T.IsRegressive (fun t ↦ (T.μ t : ℂ) * (fun _ ↦ (γ : ℂ)) t ^ 2) :=
    ⟨isRdContinuous_mu_complex.mul (isRdContinuous_const T _), fun t _ ↦ by
      rw [Complex.real_smul]
      have h0 : (0 : ℝ) < 1 + T.μ t * (T.μ t * γ ^ 2) := by
        have := T.mu_nonneg t
        positivity
      change (1 : ℂ) + (T.μ t : ℂ) * ((T.μ t : ℂ) * (γ : ℂ) ^ 2) ≠ 0
      exact_mod_cast h0.ne'⟩
  have hrd := isRdContinuous_const T (γ : ℂ)
  have d := fun t (ht : t ∈ T) ↦ hasDeltaDerivAt_cosΔ hrd hp ht₀.1 ht
  have hc : IsSolution T 0 (fun _ ↦ ((γ ^ 2 : ℝ) : ℂ)) 0
      (fun t ↦ cosΔ T (fun _ ↦ (γ : ℂ)) t t₀) := by
    refine isSolution_of_hasDeltaDerivAt
      (y' := fun t ↦ -(γ : ℂ) * sinΔ T (fun _ ↦ (γ : ℂ)) t t₀)
      (y'' := fun t ↦ -(γ : ℂ) * ((γ : ℂ) * cosΔ T (fun _ ↦ (γ : ℂ)) t t₀))
      (fun t ht ↦ (d t ht.1).1) (fun t ht ↦ (d t ht.1.1).2.const_mul _) fun t _ ↦ ?_
    simp only [Pi.zero_apply]
    push_cast
    ring
  have hs : IsSolution T 0 (fun _ ↦ ((γ ^ 2 : ℝ) : ℂ)) 0
      (fun t ↦ sinΔ T (fun _ ↦ (γ : ℂ)) t t₀) := by
    refine isSolution_of_hasDeltaDerivAt
      (y' := fun t ↦ (γ : ℂ) * cosΔ T (fun _ ↦ (γ : ℂ)) t t₀)
      (y'' := fun t ↦ (γ : ℂ) * (-(γ : ℂ) * sinΔ T (fun _ ↦ (γ : ℂ)) t t₀))
      (fun t ht ↦ (d t ht.1).2) (fun t ht ↦ (d t ht.1.1).1.const_mul _) fun t _ ↦ ?_
    simp only [Pi.zero_apply]
    push_cast
    ring
  refine ⟨hc, hs, fun t ht ↦ ?_⟩
  rw [wronskian, (d t ht.1).1.deltaDeriv_eq ht, (d t ht.1).2.deltaDeriv_eq ht]
  have h := cosΔ_sq_add_sinΔ_sq hrd hp ht₀.1 ht.1
  have : cosΔ T (fun _ ↦ (γ : ℂ)) t t₀ * ((γ : ℂ) * cosΔ T (fun _ ↦ (γ : ℂ)) t t₀) -
      -(γ : ℂ) * sinΔ T (fun _ ↦ (γ : ℂ)) t t₀ * sinΔ T (fun _ ↦ (γ : ℂ)) t t₀ =
      (γ : ℂ) * T.deltaExp (fun u ↦ (T.μ u : ℂ) * (fun _ ↦ (γ : ℂ)) u ^ 2) t t₀ := by
    rw [← h]; ring
  rw [this]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hγ.ne') (T.deltaExp_ne_zero _ _ _)

/-- **Theorem 3.32** (Exercise 3.33). Suppose `α² - 4β < 0`, `p = -α/2`, `q = √(4β - α²)/2`,
and `p`, `μβ - α` are regressive. Then `cos_{q/(1+μp)}(·, t₀) e_p(·, t₀)` and
`sin_{q/(1+μp)}(·, t₀) e_p(·, t₀)` form a fundamental system of (3.8) with Wronskian
`q e_{μβ-α}(·, t₀)`, and the IVP (3.11) is solved by
`[y₀ cos_{q/(1+μp)} + (y₀' - p y₀)/q sin_{q/(1+μp)}] e_p`. -/
theorem fundamental_cosΔ_mul_deltaExp {α β : ℝ} (hd : α ^ 2 - 4 * β < 0)
    (hp : T.IsRegressive (fun _ ↦ ((-α / 2 : ℝ) : ℂ)))
    (hreg : T.IsRegressive (fun t ↦ ((T.μ t * β - α : ℝ) : ℂ))) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa)
    (y₀ y₀' : ℂ) :
    let p : ℂ := ((-α / 2 : ℝ) : ℂ)
    let q : ℂ := ((Real.sqrt (4 * β - α ^ 2) / 2 : ℝ) : ℂ)
    let r : ℝ → ℂ := fun t ↦ q / (1 + (T.μ t : ℂ) * p)
    let y₁ : ℝ → ℂ := fun t ↦ cosΔ T r t t₀ * T.deltaExp (fun _ ↦ p) t t₀
    let y₂ : ℝ → ℂ := fun t ↦ sinΔ T r t t₀ * T.deltaExp (fun _ ↦ p) t t₀
    let y : ℝ → ℂ := fun t ↦
      (y₀ * cosΔ T r t t₀ + (y₀' - p * y₀) / q * sinΔ T r t t₀) * T.deltaExp (fun _ ↦ p) t t₀
    IsFundamentalSystem T (fun _ ↦ (α : ℂ)) (fun _ ↦ (β : ℂ)) y₁ y₂ ∧
      (∀ t ∈ T.kappa, wronskian T y₁ y₂ t =
        q * T.deltaExp (fun s ↦ ((T.μ s * β - α : ℝ) : ℂ)) t t₀) ∧
      IsSolution T (fun _ ↦ (α : ℂ)) (fun _ ↦ (β : ℂ)) 0 y ∧ y t₀ = y₀ ∧
        T.deltaDeriv y t₀ = y₀' := by
  intro p q r y₁ y₂ y
  have hreg' : T.IsRegressive (fun t ↦ (T.μ t : ℂ) * β - α) := by
    convert hreg using 1
    funext t
    push_cast
    ring
  have hD : ∀ u ∈ T, 1 + (T.μ u : ℂ) * p ≠ 0 := fun u hu ↦ by
    simpa only [Complex.real_smul] using hp.one_add_mu_smul_ne_zero hu
  have hr_rd : T.IsRdContinuous r :=
    isRdContinuous_div_one_add_mu (isRdContinuous_const T q) (isRdContinuous_const T p)
  have hrm : ∀ u ∈ T, r u * (1 + (T.μ u : ℂ) * p) = q := fun u hu ↦
    div_mul_cancel₀ _ (hD u hu)
  have hS : (Real.sqrt (4 * β - α ^ 2) : ℂ) ^ 2 = 4 * (β : ℂ) - (α : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 4 * β - α ^ 2)
  have hq0 : q ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    have : 0 < Real.sqrt (4 * β - α ^ 2) := Real.sqrt_pos.mpr (by linarith)
    positivity)
  have hI := Complex.I_ne_zero
  have hsum : (p + Complex.I * q) + (p + -Complex.I * q) = -(α : ℂ) := by
    simp only [p]; push_cast; ring
  have hprod : (p + Complex.I * q) * (p + -Complex.I * q) = (β : ℂ) := by
    simp only [p, q]; push_cast
    linear_combination (1 / 4 : ℂ) * hS -
      ((Real.sqrt (4 * β - α ^ 2) : ℂ) ^ 2 / 4) * Complex.I_sq
  obtain ⟨hl₁, hl₂⟩ := isRegressive_roots hsum hprod hreg'
  have e₁ := fun s (hs : s ∈ T) ↦ deltaExp_mul_deltaExp_const (ρ := fun u ↦ Complex.I * r u)
    (k := Complex.I * q) (hr_rd.const_mul _) hp hl₁
    (fun u hu ↦ by rw [mul_assoc, hrm u hu]) hs ht₀.1
  have e₂ := fun s (hs : s ∈ T) ↦ deltaExp_mul_deltaExp_const (ρ := fun u ↦ -Complex.I * r u)
    (k := -Complex.I * q) (hr_rd.const_mul _) hp hl₂
    (fun u hu ↦ by rw [mul_assoc, hrm u hu]) hs ht₀.1
  have hy₁ : ∀ s ∈ T, y₁ s = 1 / 2 * T.deltaExp (fun _ ↦ p + Complex.I * q) s t₀ +
      1 / 2 * T.deltaExp (fun _ ↦ p + -Complex.I * q) s t₀ := fun s hs ↦ by
    simp only [y₁, cosΔ]
    linear_combination (1 / 2 : ℂ) * e₁ s hs + (1 / 2 : ℂ) * e₂ s hs
  have hy₂ : ∀ s ∈ T, y₂ s = 1 / (2 * Complex.I) * T.deltaExp (fun _ ↦ p + Complex.I * q) s t₀ +
      (-1 / (2 * Complex.I)) * T.deltaExp (fun _ ↦ p + -Complex.I * q) s t₀ := fun s hs ↦ by
    simp only [y₂, sinΔ]
    linear_combination (1 / (2 * Complex.I)) * e₁ s hs - (1 / (2 * Complex.I)) * e₂ s hs
  set c := (y₀' - p * y₀) / q with hc
  have hy : ∀ s ∈ T, y s =
      (y₀ / 2 + c / (2 * Complex.I)) * T.deltaExp (fun _ ↦ p + Complex.I * q) s t₀ +
      (y₀ / 2 - c / (2 * Complex.I)) * T.deltaExp (fun _ ↦ p + -Complex.I * q) s t₀ :=
    fun s hs ↦ by
    simp only [y, cosΔ, sinΔ]
    linear_combination (y₀ / 2 + c / (2 * Complex.I)) * e₁ s hs +
      (y₀ / 2 - c / (2 * Complex.I)) * e₂ s hs
  obtain ⟨f₁, -, -⟩ := deltaExp_comb_facts hsum hprod hl₁ hl₂ ht₀ hy₁
  obtain ⟨f₂, -, -⟩ := deltaExp_comb_facts hsum hprod hl₁ hl₂ ht₀ hy₂
  obtain ⟨f, f0, f1⟩ := deltaExp_comb_facts hsum hprod hl₁ hl₂ ht₀ hy
  have hW : ∀ t ∈ T.kappa, wronskian T y₁ y₂ t =
      q * T.deltaExp (fun s ↦ ((T.μ s * β - α : ℝ) : ℂ)) t t₀ := fun t ht ↦ by
    rw [wronskian_congr (deltaDifferentiableAt_deltaExp_comb hl₁ hl₂ _ _ ht₀.1 ht.1)
      (deltaDifferentiableAt_deltaExp_comb hl₁ hl₂ _ _ ht₀.1 ht.1) ht hy₁ hy₂,
      wronskian_deltaExp_comb hl₁ hl₂ _ _ _ _ ht₀.1 ht,
      deltaExp_congr (r := fun s ↦ ((T.μ s * β - α : ℝ) : ℂ))
        (fun s _ ↦ by rw [circlePlus_roots hsum hprod s]; push_cast; ring)]
    congr 1
    field_simp
    ring
  refine ⟨⟨f₁, f₂, fun t ht ↦ ?_⟩, hW, f, by rw [f0]; ring, ?_⟩
  · rw [hW t ht]
    exact mul_ne_zero hq0 (T.deltaExp_ne_zero _ _ _)
  · rw [f1, hc]
    field_simp
    ring

end TimeScale.SecondOrder
