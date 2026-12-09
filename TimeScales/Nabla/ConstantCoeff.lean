/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Nabla.SecondOrder

/-!
# Constant coefficients, nabla hyperbolic and trigonometric functions, reduction of order
(Anderson et al., §§7–8)

We consider `y^∇∇ + α y^∇ + β y = 0` (equation (32)) with constant `α, β`.

## Main results

* `TimeScale.Nabla.isSolution_of_hasNablaDerivAt`: a convenient criterion for solutions.
* `TimeScale.Nabla.isNuRegressive_roots`: **Exercise 58** (one direction).
* `TimeScale.Nabla.constCoeff_general_solution`, `TimeScale.Nabla.constCoeff_wronskian`,
  `TimeScale.Nabla.constCoeff_ivp`: **Theorem 59**.
* `TimeScale.Nabla.nablaCosh`, `TimeScale.Nabla.nablaSinh`: **Definition 60**, with
  **Lemma 61** (`hasNablaDerivAt_nablaCosh`, `hasNablaDerivAt_nablaSinh`,
  `nablaCosh_sq_sub_nablaSinh_sq`, `nablaCosh_add_nablaSinh`, `nablaCosh_sub_nablaSinh`,
  `wronskian_nablaCosh_nablaSinh`), **Exercise 62**, **Theorem 63** and **Exercise 64**.
* `TimeScale.Nabla.nablaCos`, `TimeScale.Nabla.nablaSin`: **Definition 66**, with
  **Lemma 67** and **Theorem 69**.
* `TimeScale.Nabla.nablaExp_mul_nablaExp_div`: the identity `ê_p ê_{q/(1-νp)} = ê_{p+q}`
  underlying **Theorems 65 and 70**, and `TimeScale.Nabla.wronskian_expCosh_expSinh`.
* `TimeScale.Nabla.reductionOfOrder_isSolution`, `TimeScale.Nabla.reductionOfOrder_wronskian`,
  `TimeScale.Nabla.reductionOfOrder_general_solution`: **Theorem 72** (method of reduction of
  order, §8).

## Implementation notes

Instead of `λ₁,₂ = (-α ∓ √(α² - 4β))/2` we work with any two distinct roots `λ₁ ≠ λ₂` of
the characteristic equation, i.e. `λ₁ + λ₂ = -α`, `λ₁ λ₂ = β`; then `√(α² - 4β)` in the
chapter's formulas is `λ₂ - λ₁`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

namespace Nabla

variable {T : TimeScale}

/-! ### A criterion for solutions -/

/-- If `y^∇ = y'` on `T_κ`, `y'^∇ = y''` on `T_κ` and `y'' + p y' + q y = f` on `T_{κ²}`,
then `y` solves `L₂ y = f`. -/
theorem isSolution_of_hasNablaDerivAt {p q f y y' y'' : ℝ → ℂ}
    (hy : ∀ t ∈ T.kappaSub, T.HasNablaDerivAt y (y' t) t)
    (hy' : ∀ t ∈ T.kappaSub, T.HasNablaDerivAt y' (y'' t) t)
    (hL : ∀ t ∈ kappaNabla2 T, y'' t + p t * y' t + q t * y t = f t) :
    IsSolutionL2 T p q f y := by
  have hd : ∀ s ∈ T.kappaSub, y' s = T.nablaDeriv y s := fun s hs ↦
    ((hy s hs).nablaDeriv_eq hs).symm
  have hdd : ∀ t ∈ kappaNabla2 T, T.HasNablaDerivAt (T.nablaDeriv y) (y'' t) t := fun t ht ↦
    (hy' t ht.1).congr_kappaNabla (neg_mem_kappa2_dual_iff.mpr ht) hd
  refine ⟨⟨fun t ht ↦ (hy t ht).nablaDifferentiableAt, fun t ht ↦ (hdd t ht).nablaDifferentiableAt⟩,
    fun t ht ↦ ?_⟩
  unfold L2
  rw [(hdd t ht).nablaDeriv_eq ht.1, ← hd t ht.1]
  exact hL t ht

theorem wronskian_eq_of_hasNablaDerivAt {y₁ y₂ y₁' y₂' : ℝ → ℂ} {t : ℝ} (ht : t ∈ T.kappaSub)
    (h₁ : T.HasNablaDerivAt y₁ (y₁' t) t) (h₂ : T.HasNablaDerivAt y₂ (y₂' t) t) :
    wronskian T y₁ y₂ t = y₁ t * y₂' t - y₁' t * y₂ t := by
  rw [wronskian, h₁.nablaDeriv_eq ht, h₂.nablaDeriv_eq ht]

theorem _root_.TimeScale.IsNuRegressive.const_nablaExp {c : ℂ}
    (hc : T.IsNuRegressive (fun _ ↦ c)) {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    T.HasNablaDerivAt (fun s ↦ T.nablaExp (fun _ ↦ c) s t₀)
      (c * T.nablaExp (fun _ ↦ c) t t₀) t :=
  T.hasNablaDerivAt_nablaExp hc ht₀ ht

/-- `ê_λ(·, t₀)` with constant `λ` solves `y^∇∇ + α y^∇ + β y = 0` when `λ² + α λ + β = 0`. -/
theorem nablaExp_isSolution {α β c : ℂ} (hc : T.IsNuRegressive (fun _ ↦ c))
    (hchar : c ^ 2 + α * c + β = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsSolutionL2 T (fun _ ↦ α) (fun _ ↦ β) 0 (fun s ↦ T.nablaExp (fun _ ↦ c) s t₀) := by
  refine isSolution_of_hasNablaDerivAt (y' := fun s ↦ c * T.nablaExp (fun _ ↦ c) s t₀)
    (y'' := fun s ↦ c * (c * T.nablaExp (fun _ ↦ c) s t₀))
    (fun t ht ↦ hc.const_nablaExp ht₀ ht.1)
    (fun t ht ↦ (hc.const_nablaExp ht₀ ht.1).const_mul c) fun t _ ↦ ?_
  simp only [Pi.zero_apply]
  linear_combination T.nablaExp (fun _ ↦ c) t t₀ * hchar

/-- **Exercise 58** (the direction used in Theorem 59): if `λ₁ + λ₂ = -α`, `λ₁ λ₂ = β`, then
`1 + α ν + β ν² = (1 - λ₁ ν)(1 - λ₂ ν)`; hence the regressivity of (32) is equivalent to
`λ₁, λ₂ ∈ ℛ_ν`. -/
theorem one_add_nu_mul_eq_mul {α β l₁ l₂ : ℂ} (hsum : l₁ + l₂ = -α) (hprod : l₁ * l₂ = β)
    (t : ℝ) : 1 + (T.ν t : ℂ) * α + (T.ν t : ℂ) ^ 2 * β =
      (1 - T.ν t • l₁) * (1 - T.ν t • l₂) := by
  simp only [Complex.real_smul]
  rw [← hprod, show α = -(l₁ + l₂) by rw [hsum, neg_neg]]
  ring

theorem isNuRegressive_roots {α β l₁ l₂ : ℂ} (hsum : l₁ + l₂ = -α) (hprod : l₁ * l₂ = β)
    (hreg : ∀ t ∈ T.kappaSub, 1 + (T.ν t : ℂ) * α + (T.ν t : ℂ) ^ 2 * β ≠ 0) :
    T.IsNuRegressive (fun _ ↦ l₁) ∧ T.IsNuRegressive (fun _ ↦ l₂) := by
  refine ⟨⟨isLdContinuous_const T l₁, fun t ht h ↦ hreg t ht ?_⟩,
    ⟨isLdContinuous_const T l₂, fun t ht h ↦ hreg t ht ?_⟩⟩
  · rw [one_add_nu_mul_eq_mul hsum hprod, h, zero_mul]
  · rw [one_add_nu_mul_eq_mul hsum hprod, h, mul_zero]

theorem isRegressiveEq_const {α β : ℂ}
    (hreg : ∀ t ∈ T.kappaSub, 1 + (T.ν t : ℂ) * α + (T.ν t : ℂ) ^ 2 * β ≠ 0) :
    IsRegressiveEq T (fun _ ↦ α) (fun _ ↦ β) 0 :=
  ⟨isLdContinuous_const T α, isLdContinuous_const T β, isLdContinuous_const T 0, hreg⟩

/-! ### Theorem 59 -/

section Theorem59

variable {α β l₁ l₂ : ℂ} (hsum : l₁ + l₂ = -α) (hprod : l₁ * l₂ = β)
  (hreg : ∀ t ∈ T.kappaSub, 1 + (T.ν t : ℂ) * α + (T.ν t : ℂ) ^ 2 * β ≠ 0)
include hsum hprod hreg

/-- **Theorem 59** (Wronskian): `W(ê_{λ₁}, ê_{λ₂}) = (λ₂ - λ₁) ê_{λ₁ ⊕_ν λ₂}`. -/
theorem constCoeff_wronskian {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T.kappaSub) :
    wronskian T (fun s ↦ T.nablaExp (fun _ ↦ l₁) s t₀) (fun s ↦ T.nablaExp (fun _ ↦ l₂) s t₀) t =
      (l₂ - l₁) * T.nablaExp (T.nuCirclePlus (fun _ ↦ l₁) (fun _ ↦ l₂)) t t₀ := by
  obtain ⟨h₁, h₂⟩ := isNuRegressive_roots hsum hprod hreg
  rw [wronskian_eq_of_hasNablaDerivAt (y₁' := fun s ↦ l₁ * T.nablaExp (fun _ ↦ l₁) s t₀)
    (y₂' := fun s ↦ l₂ * T.nablaExp (fun _ ↦ l₂) s t₀) ht (h₁.const_nablaExp ht₀ ht.1)
    (h₂.const_nablaExp ht₀ ht.1), T.nablaExp_nuCirclePlus h₁ h₂ ht.1 ht₀]
  ring

/-- **Theorem 59** (fundamental system): for distinct roots, `ê_{λ₁}(·, t₀)` and
`ê_{λ₂}(·, t₀)` form a fundamental system of (32). -/
theorem constCoeff_isFundamentalSystem (hne : l₁ ≠ l₂) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsFundamentalSystem T (fun _ ↦ α) (fun _ ↦ β) (fun s ↦ T.nablaExp (fun _ ↦ l₁) s t₀)
      (fun s ↦ T.nablaExp (fun _ ↦ l₂) s t₀) := by
  obtain ⟨h₁, h₂⟩ := isNuRegressive_roots hsum hprod hreg
  have key : ∀ l : ℂ, l ^ 2 + α * l + β = (l - l₁) * (l - l₂) := fun l ↦ by
    linear_combination l * hsum - hprod
  have hc : ∀ l : ℂ, l = l₁ ∨ l = l₂ → l ^ 2 + α * l + β = 0 := by
    rintro l (rfl | rfl) <;> rw [key] <;> ring
  refine ⟨nablaExp_isSolution h₁ (hc _ (Or.inl rfl)) ht₀,
    nablaExp_isSolution h₂ (hc _ (Or.inr rfl)) ht₀, fun t ht ↦ ?_⟩
  rw [constCoeff_wronskian hsum hprod hreg ht₀ ht]
  exact mul_ne_zero (sub_ne_zero.mpr hne.symm) (T.nablaExp_ne_zero _ _ _)

/-- **Theorem 59** (general solution): every solution of (32) is
`y = c₁ ê_{λ₁}(·, t₀) + c₂ ê_{λ₂}(·, t₀)` on `T_κ`. -/
theorem constCoeff_general_solution (hne : l₁ ≠ l₂) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {y : ℝ → ℂ}
    (hy : IsSolutionL2 T (fun _ ↦ α) (fun _ ↦ β) 0 y) :
    ∃ c₁ c₂ : ℂ, ∀ t ∈ T.kappaSub,
      y t = c₁ * T.nablaExp (fun _ ↦ l₁) t t₀ + c₂ * T.nablaExp (fun _ ↦ l₂) t t₀ :=
  (constCoeff_isFundamentalSystem hsum hprod hreg hne ht₀).general_solution
    (isRegressiveEq_const hreg) hy

/-- **Theorem 59** (initial value problem (35)): with `λ₂ - λ₁` in place of `√(α² - 4β)`,
`y = y₀ (ê_{λ₁} + ê_{λ₂})/2 + (α y₀ + 2 y₀^∇)/(λ₂ - λ₁) · (ê_{λ₂} - ê_{λ₁})/2` solves
(32) with `y(t₀) = y₀`, `y^∇(t₀) = y₀^∇`. -/
theorem constCoeff_ivp (hne : l₁ ≠ l₂) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappaSub) (y₀ y₀' : ℂ) :
    let y : ℝ → ℂ := fun t ↦
      y₀ * ((T.nablaExp (fun _ ↦ l₁) t t₀ + T.nablaExp (fun _ ↦ l₂) t t₀) / 2) +
        (α * y₀ + 2 * y₀') / (l₂ - l₁) *
          ((T.nablaExp (fun _ ↦ l₂) t t₀ - T.nablaExp (fun _ ↦ l₁) t t₀) / 2)
    IsSolutionL2 T (fun _ ↦ α) (fun _ ↦ β) 0 y ∧ y t₀ = y₀ ∧ T.nablaDeriv y t₀ = y₀' := by
  intro y
  obtain ⟨h₁, h₂, -⟩ := constCoeff_isFundamentalSystem hsum hprod hreg hne ht₀.1
  obtain ⟨r₁, r₂⟩ := isNuRegressive_roots hsum hprod hreg
  have hd : l₂ - l₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hy : y = fun s ↦ (y₀ / 2 - (α * y₀ + 2 * y₀') / (l₂ - l₁) / 2) *
      T.nablaExp (fun _ ↦ l₁) s t₀ + (y₀ / 2 + (α * y₀ + 2 * y₀') / (l₂ - l₁) / 2) *
      T.nablaExp (fun _ ↦ l₂) s t₀ := by
    funext s; simp only [y]; ring
  refine ⟨hy ▸ h₁.linear_comb h₂ _ _, by simp [y], ?_⟩
  rw [hy, (((r₁.const_nablaExp ht₀.1 ht₀.1).const_mul _).fun_add
    ((r₂.const_nablaExp ht₀.1 ht₀.1).const_mul _)).nablaDeriv_eq ht₀]
  simp only [nablaExp_self]
  have hK : (α * y₀ + 2 * y₀') / (l₂ - l₁) * (l₂ - l₁) = α * y₀ + 2 * y₀' :=
    div_mul_cancel₀ _ hd
  linear_combination (y₀ / 2) * hsum + (1 / 2) * hK

end Theorem59

/-! ### Nabla hyperbolic functions (Definition 60, Lemma 61) -/

section Hyperbolic

variable (T)

/-- **Definition 60.** `cosh_p(t, t₀) = (ê_p(t, t₀) + ê_{-p}(t, t₀)) / 2`. -/
noncomputable def nablaCosh (p : ℝ → ℂ) (t t₀ : ℝ) : ℂ :=
  (T.nablaExp p t t₀ + T.nablaExp (fun s ↦ -p s) t t₀) / 2

/-- **Definition 60.** `sinh_p(t, t₀) = (ê_p(t, t₀) - ê_{-p}(t, t₀)) / 2`. -/
noncomputable def nablaSinh (p : ℝ → ℂ) (t t₀ : ℝ) : ℂ :=
  (T.nablaExp p t t₀ - T.nablaExp (fun s ↦ -p s) t t₀) / 2

variable {T} {p : ℝ → ℂ}

/-- `ν p² ∈ ℛ_ν` iff `p, -p ∈ ℛ_ν` (remark after Definition 60):
`1 - ν (ν p²) = (1 - ν p)(1 + ν p)`. -/
theorem one_sub_nu_nu_sq (p : ℝ → ℂ) (t : ℝ) :
    1 - T.ν t • ((T.ν t : ℂ) * p t ^ 2) = (1 - T.ν t • p t) * (1 - T.ν t • -p t) := by
  simp only [Complex.real_smul]
  ring

theorem nuCirclePlus_neg (p : ℝ → ℂ) :
    T.nuCirclePlus p (fun s ↦ -p s) = fun s ↦ (T.ν s : ℂ) * p s ^ 2 := by
  funext s
  simp only [nuCirclePlus, Complex.real_smul]
  ring

/-- **Lemma 61 (i)**: `cosh_p^∇ = p sinh_p`. -/
theorem hasNablaDerivAt_nablaCosh (hp : T.IsNuRegressive p) (hm : T.IsNuRegressive (fun s ↦ -p s))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    T.HasNablaDerivAt (fun s ↦ nablaCosh T p s t₀) (p t * nablaSinh T p t t₀) t := by
  have h := ((T.hasNablaDerivAt_nablaExp hp ht₀ ht).fun_add
    (T.hasNablaDerivAt_nablaExp hm ht₀ ht)).const_mul (1 / 2 : ℂ)
  convert h using 1
  · funext s; simp [nablaCosh]; ring
  · simp [nablaSinh]; ring

/-- **Lemma 61 (ii)**: `sinh_p^∇ = p cosh_p`. -/
theorem hasNablaDerivAt_nablaSinh (hp : T.IsNuRegressive p) (hm : T.IsNuRegressive (fun s ↦ -p s))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    T.HasNablaDerivAt (fun s ↦ nablaSinh T p s t₀) (p t * nablaCosh T p t t₀) t := by
  have h := ((T.hasNablaDerivAt_nablaExp hp ht₀ ht).sub
    (T.hasNablaDerivAt_nablaExp hm ht₀ ht)).const_mul (1 / 2 : ℂ)
  convert h using 1
  · funext s; simp [nablaSinh]; ring
  · simp [nablaCosh]; ring

/-- **Lemma 61 (iii)**: `cosh_p² - sinh_p² = ê_{ν p²}`. -/
theorem nablaCosh_sq_sub_nablaSinh_sq (hp : T.IsNuRegressive p)
    (hm : T.IsNuRegressive (fun s ↦ -p s)) {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    nablaCosh T p t t₀ ^ 2 - nablaSinh T p t t₀ ^ 2 =
      T.nablaExp (fun s ↦ (T.ν s : ℂ) * p s ^ 2) t t₀ := by
  rw [← nuCirclePlus_neg, T.nablaExp_nuCirclePlus hp hm ht ht₀, nablaCosh, nablaSinh]
  ring

/-- **Lemma 61 (iv)**: `cosh_p + sinh_p = ê_p`. -/
theorem nablaCosh_add_nablaSinh (p : ℝ → ℂ) (t t₀ : ℝ) :
    nablaCosh T p t t₀ + nablaSinh T p t t₀ = T.nablaExp p t t₀ := by
  rw [nablaCosh, nablaSinh]; ring

/-- **Lemma 61 (v)**: `cosh_p - sinh_p = ê_{-p}`. -/
theorem nablaCosh_sub_nablaSinh (p : ℝ → ℂ) (t t₀ : ℝ) :
    nablaCosh T p t t₀ - nablaSinh T p t t₀ = T.nablaExp (fun s ↦ -p s) t t₀ := by
  rw [nablaCosh, nablaSinh]; ring

/-- **Lemma 61 (vi)**: `W(cosh_p, sinh_p) = p ê_{ν p²}`. -/
theorem wronskian_nablaCosh_nablaSinh (hp : T.IsNuRegressive p)
    (hm : T.IsNuRegressive (fun s ↦ -p s)) {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T.kappaSub) :
    wronskian T (fun s ↦ nablaCosh T p s t₀) (fun s ↦ nablaSinh T p s t₀) t =
      p t * T.nablaExp (fun s ↦ (T.ν s : ℂ) * p s ^ 2) t t₀ := by
  rw [wronskian_eq_of_hasNablaDerivAt (y₁' := fun t ↦ p t * nablaSinh T p t t₀)
    (y₂' := fun t ↦ p t * nablaCosh T p t t₀) ht (hasNablaDerivAt_nablaCosh hp hm ht₀ ht.1)
    (hasNablaDerivAt_nablaSinh hp hm ht₀ ht.1), ← nablaCosh_sq_sub_nablaSinh_sq hp hm ht₀ ht.1]
  ring

/-- **Exercise 62**: `cosh_γ` and `sinh_γ` solve `y^∇∇ - γ² y = 0`. -/
theorem nablaCosh_isSolution {γ : ℂ} (hp : T.IsNuRegressive (fun _ ↦ γ))
    (hm : T.IsNuRegressive (fun _ ↦ -γ)) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsSolutionL2 T (fun _ ↦ 0) (fun _ ↦ -γ ^ 2) 0 (fun s ↦ nablaCosh T (fun _ ↦ γ) s t₀) ∧
      IsSolutionL2 T (fun _ ↦ 0) (fun _ ↦ -γ ^ 2) 0 (fun s ↦ nablaSinh T (fun _ ↦ γ) s t₀) := by
  constructor
  · refine isSolution_of_hasNablaDerivAt
      (fun t ht ↦ hasNablaDerivAt_nablaCosh (p := fun _ ↦ γ) hp hm ht₀ ht.1)
      (fun t ht ↦ (hasNablaDerivAt_nablaSinh (p := fun _ ↦ γ) hp hm ht₀ ht.1).const_mul γ)
      fun t _ ↦ ?_
    simp only [Pi.zero_apply]; ring
  · refine isSolution_of_hasNablaDerivAt
      (fun t ht ↦ hasNablaDerivAt_nablaSinh (p := fun _ ↦ γ) hp hm ht₀ ht.1)
      (fun t ht ↦ (hasNablaDerivAt_nablaCosh (p := fun _ ↦ γ) hp hm ht₀ ht.1).const_mul γ)
      fun t _ ↦ ?_
    simp only [Pi.zero_apply]; ring

/-- **Theorem 63**: for `γ ≠ 0` with `γ, -γ ∈ ℛ_ν` (equivalently `γ² ν ∈ ℛ_ν`), every
solution of `y^∇∇ - γ² y = 0` is `c₁ cosh_γ(·, t₀) + c₂ sinh_γ(·, t₀)` on `T_κ`. -/
theorem nablaCosh_general_solution {γ : ℂ} (hγ : γ ≠ 0) (hp : T.IsNuRegressive (fun _ ↦ γ))
    (hm : T.IsNuRegressive (fun _ ↦ -γ)) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {y : ℝ → ℂ}
    (hy : IsSolutionL2 T (fun _ ↦ 0) (fun _ ↦ -γ ^ 2) 0 y) :
    ∃ c₁ c₂ : ℂ, ∀ t ∈ T.kappaSub,
      y t = c₁ * nablaCosh T (fun _ ↦ γ) t t₀ + c₂ * nablaSinh T (fun _ ↦ γ) t t₀ := by
  have hreg : IsRegressiveEq T (fun _ ↦ 0) (fun _ ↦ -γ ^ 2) 0 := by
    refine isRegressiveEq_const fun t ht ↦ ?_
    have h := mul_ne_zero (hp.regressive t ht) (hm.regressive t ht)
    simp only [Complex.real_smul] at h
    convert h using 1
    ring
  obtain ⟨h₁, h₂⟩ := nablaCosh_isSolution hp hm ht₀
  refine IsFundamentalSystem.general_solution hreg ⟨h₁, h₂, fun t ht ↦ ?_⟩ hy
  rw [wronskian_nablaCosh_nablaSinh (p := fun _ ↦ γ) hp hm ht₀ ht]
  exact mul_ne_zero hγ (T.nablaExp_ne_zero _ _ _)

/-- **Exercise 64**: `y = y₀ cosh_γ + (y₀^∇ / γ) sinh_γ` solves the IVP for
`y^∇∇ - γ² y = 0`. -/
theorem nablaCosh_ivp {γ : ℂ} (hγ : γ ≠ 0) (hp : T.IsNuRegressive (fun _ ↦ γ))
    (hm : T.IsNuRegressive (fun _ ↦ -γ)) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappaSub) (y₀ y₀' : ℂ) :
    let y : ℝ → ℂ := fun t ↦ y₀ * nablaCosh T (fun _ ↦ γ) t t₀ +
      y₀' / γ * nablaSinh T (fun _ ↦ γ) t t₀
    IsSolutionL2 T (fun _ ↦ 0) (fun _ ↦ -γ ^ 2) 0 y ∧ y t₀ = y₀ ∧ T.nablaDeriv y t₀ = y₀' := by
  intro y
  obtain ⟨h₁, h₂⟩ := nablaCosh_isSolution hp hm ht₀.1
  refine ⟨h₁.linear_comb h₂ _ _, by simp [y, nablaCosh, nablaSinh], ?_⟩
  rw [(((hasNablaDerivAt_nablaCosh (p := fun _ ↦ γ) hp hm ht₀.1 ht₀.1).const_mul y₀).fun_add
    ((hasNablaDerivAt_nablaSinh (p := fun _ ↦ γ) hp hm ht₀.1 ht₀.1).const_mul _)).nablaDeriv_eq
    ht₀]
  simp only [nablaCosh, nablaSinh, nablaExp_self]
  field_simp
  ring

end Hyperbolic

/-! ### Nabla trigonometric functions (Definition 66, Lemma 67, Theorem 69) -/

section Trigonometric

variable (T)

/-- **Definition 66.** `cos_p(t, t₀) = (ê_{ip}(t, t₀) + ê_{-ip}(t, t₀)) / 2`. -/
noncomputable def nablaCos (p : ℝ → ℂ) (t t₀ : ℝ) : ℂ :=
  (T.nablaExp (fun s ↦ Complex.I * p s) t t₀ + T.nablaExp (fun s ↦ -(Complex.I * p s)) t t₀) / 2

/-- **Definition 66.** `sin_p(t, t₀) = (ê_{ip}(t, t₀) - ê_{-ip}(t, t₀)) / (2i)`. -/
noncomputable def nablaSin (p : ℝ → ℂ) (t t₀ : ℝ) : ℂ :=
  (T.nablaExp (fun s ↦ Complex.I * p s) t t₀ - T.nablaExp (fun s ↦ -(Complex.I * p s)) t t₀) /
    (2 * Complex.I)

variable {T} {p : ℝ → ℂ}

/-- **Lemma 67 (iv)**: `ê_{ip} = cos_p + i sin_p`. -/
theorem nablaCos_add_I_mul_nablaSin (p : ℝ → ℂ) (t t₀ : ℝ) :
    nablaCos T p t t₀ + Complex.I * nablaSin T p t t₀ =
      T.nablaExp (fun s ↦ Complex.I * p s) t t₀ := by
  rw [nablaCos, nablaSin]; field_simp; ring

/-- **Lemma 67 (v)**: `ê_{-ip} = cos_p - i sin_p`. -/
theorem nablaCos_sub_I_mul_nablaSin (p : ℝ → ℂ) (t t₀ : ℝ) :
    nablaCos T p t t₀ - Complex.I * nablaSin T p t t₀ =
      T.nablaExp (fun s ↦ -(Complex.I * p s)) t t₀ := by
  rw [nablaCos, nablaSin]; field_simp; ring

variable (hp : T.IsNuRegressive (fun s ↦ Complex.I * p s))
  (hm : T.IsNuRegressive (fun s ↦ -(Complex.I * p s)))
include hp hm

/-- **Lemma 67 (i)**: `cos_p^∇ = -p sin_p`. -/
theorem hasNablaDerivAt_nablaCos {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    T.HasNablaDerivAt (fun s ↦ nablaCos T p s t₀) (-p t * nablaSin T p t t₀) t := by
  have h := ((T.hasNablaDerivAt_nablaExp hp ht₀ ht).fun_add
    (T.hasNablaDerivAt_nablaExp hm ht₀ ht)).const_mul (1 / 2 : ℂ)
  convert h using 1
  · funext s; simp [nablaCos]; ring
  · simp only [nablaSin]; field_simp; ring_nf; rw [Complex.I_sq]; ring

/-- **Lemma 67 (ii)**: `sin_p^∇ = p cos_p`. -/
theorem hasNablaDerivAt_nablaSin {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    T.HasNablaDerivAt (fun s ↦ nablaSin T p s t₀) (p t * nablaCos T p t t₀) t := by
  have h := ((T.hasNablaDerivAt_nablaExp hp ht₀ ht).fun_sub
    (T.hasNablaDerivAt_nablaExp hm ht₀ ht)).const_mul (1 / (2 * Complex.I))
  convert h using 1
  · funext s; simp only [nablaSin]; ring
  · simp only [nablaCos]; field_simp; ring

/-- **Lemma 67 (iii)**: `cos_p² + sin_p² = ê_{-ν p²}`. -/
theorem nablaCos_sq_add_nablaSin_sq {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    nablaCos T p t t₀ ^ 2 + nablaSin T p t t₀ ^ 2 =
      T.nablaExp (fun s ↦ -((T.ν s : ℂ) * p s ^ 2)) t t₀ := by
  have hfun : T.nuCirclePlus (fun s ↦ Complex.I * p s) (fun s ↦ -(Complex.I * p s)) =
      fun s ↦ -((T.ν s : ℂ) * p s ^ 2) := by
    funext s
    simp only [nuCirclePlus, Complex.real_smul]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [← hfun, T.nablaExp_nuCirclePlus hp hm ht ht₀, nablaCos, nablaSin]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Lemma 67 (vi)**: `W(cos_p, sin_p) = p ê_{-ν p²}`. -/
theorem wronskian_nablaCos_nablaSin {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T.kappaSub) :
    wronskian T (fun s ↦ nablaCos T p s t₀) (fun s ↦ nablaSin T p s t₀) t =
      p t * T.nablaExp (fun s ↦ -((T.ν s : ℂ) * p s ^ 2)) t t₀ := by
  rw [wronskian_eq_of_hasNablaDerivAt (y₁' := fun t ↦ -p t * nablaSin T p t t₀)
    (y₂' := fun t ↦ p t * nablaCos T p t t₀) ht (hasNablaDerivAt_nablaCos hp hm ht₀ ht.1)
    (hasNablaDerivAt_nablaSin hp hm ht₀ ht.1), ← nablaCos_sq_add_nablaSin_sq hp hm ht₀ ht.1]
  ring

end Trigonometric

/-- For real `γ`, the constants `± i γ` are ν-regressive (remark after Lemma 67). -/
theorem isNuRegressive_I_mul (γ : ℝ) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    T.IsNuRegressive (fun _ ↦ s * (Complex.I * γ)) := by
  refine ⟨isLdContinuous_const T _, fun t _ h ↦ ?_⟩
  have him := congrArg Complex.re h
  rcases hs with rfl | rfl <;> simp [Complex.real_smul] at him

/-- **Theorem 69**: for real `γ ≠ 0` and `t₀ ∈ T`, every solution of `y^∇∇ + γ² y = 0` is
`c₁ cos_γ(·, t₀) + c₂ sin_γ(·, t₀)` on `T_κ`. -/
theorem nablaCos_general_solution {γ : ℝ} (hγ : γ ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {y : ℝ → ℂ}
    (hy : IsSolutionL2 T (fun _ ↦ 0) (fun _ ↦ (γ : ℂ) ^ 2) 0 y) :
    ∃ c₁ c₂ : ℂ, ∀ t ∈ T.kappaSub,
      y t = c₁ * nablaCos T (fun _ ↦ (γ : ℂ)) t t₀ + c₂ * nablaSin T (fun _ ↦ (γ : ℂ)) t t₀ := by
  have hp : T.IsNuRegressive (fun _ ↦ Complex.I * (γ : ℂ)) := by
    simpa using isNuRegressive_I_mul (T := T) γ 1 (Or.inl rfl)
  have hm : T.IsNuRegressive (fun _ ↦ -(Complex.I * (γ : ℂ))) := by
    simpa using isNuRegressive_I_mul (T := T) γ (-1) (Or.inr rfl)
  have hreg : IsRegressiveEq T (fun _ ↦ 0) (fun _ ↦ (γ : ℂ) ^ 2) 0 := by
    refine isRegressiveEq_const fun t ht ↦ ?_
    have h := mul_ne_zero (hp.regressive t ht) (hm.regressive t ht)
    simp only [Complex.real_smul] at h
    convert h using 1
    ring_nf
    rw [Complex.I_sq]
    ring
  have h₁ : IsSolutionL2 T (fun _ ↦ 0) (fun _ ↦ (γ : ℂ) ^ 2) 0
      (fun s ↦ nablaCos T (fun _ ↦ (γ : ℂ)) s t₀) := by
    refine isSolution_of_hasNablaDerivAt
      (fun t ht ↦ hasNablaDerivAt_nablaCos (p := fun _ ↦ (γ : ℂ)) hp hm ht₀ ht.1)
      (fun t ht ↦ ((hasNablaDerivAt_nablaSin (p := fun _ ↦ (γ : ℂ)) hp hm ht₀ ht.1).const_mul
        (-(γ : ℂ)))) fun t _ ↦ ?_
    simp only [Pi.zero_apply]; ring
  have h₂ : IsSolutionL2 T (fun _ ↦ 0) (fun _ ↦ (γ : ℂ) ^ 2) 0
      (fun s ↦ nablaSin T (fun _ ↦ (γ : ℂ)) s t₀) := by
    refine isSolution_of_hasNablaDerivAt
      (fun t ht ↦ hasNablaDerivAt_nablaSin (p := fun _ ↦ (γ : ℂ)) hp hm ht₀ ht.1)
      (fun t ht ↦ ((hasNablaDerivAt_nablaCos (p := fun _ ↦ (γ : ℂ)) hp hm ht₀ ht.1).const_mul
        (γ : ℂ))) fun t _ ↦ ?_
    simp only [Pi.zero_apply]; ring
  refine IsFundamentalSystem.general_solution hreg ⟨h₁, h₂, fun t ht ↦ ?_⟩ hy
  rw [wronskian_nablaCos_nablaSin (p := fun _ ↦ (γ : ℂ)) hp hm ht₀ ht]
  exact mul_ne_zero (by exact_mod_cast hγ) (T.nablaExp_ne_zero _ _ _)

/-! ### The identity behind Theorems 65 and 70 -/

/-- `p ⊕_ν (q / (1 - ν p)) = p + q` (proof of Theorem 65). -/
theorem nuCirclePlus_div_one_sub (p q : ℝ → ℂ) {t : ℝ} (hne : 1 - T.ν t • p t ≠ 0) :
    T.nuCirclePlus p (fun s ↦ q s / (1 - T.ν s • p s)) t = p t + q t := by
  simp only [nuCirclePlus]
  simp only [Complex.real_smul] at hne ⊢
  have hne' : 1 - p t * (T.ν t : ℂ) ≠ 0 := by rwa [mul_comm] at hne
  field_simp
  ring

/-- `ê_p ê_{q/(1-νp)} = ê_{p+q}`, which reduces Theorems 65 and 70 to Theorem 59:
`ê_p cosh_{q/(1-νp)} = (ê_{p+q} + ê_{p-q})/2` and `ê_p cos_{q/(1-νp)} = (ê_{p+iq} + ê_{p-iq})/2`. -/
theorem nablaExp_mul_nablaExp_div {p q : ℝ → ℂ} (hp : T.IsNuRegressive p)
    (hq : T.IsNuRegressive (fun s ↦ q s / (1 - T.ν s • p s))) {t t₀ : ℝ} (ht : t ∈ T)
    (ht₀ : t₀ ∈ T) :
    T.nablaExp p t t₀ * T.nablaExp (fun s ↦ q s / (1 - T.ν s • p s)) t t₀ =
      T.nablaExp (fun s ↦ p s + q s) t t₀ := by
  rw [← T.nablaExp_nuCirclePlus hp hq ht ht₀]
  exact T.nablaExp_congr_on (fun s hs ↦ nuCirclePlus_div_one_sub p q
    (hp.one_sub_nu_smul_ne_zero hs)) t t₀

/-- **Theorem 65** (Wronskian): with `y₁ = ê_p cosh_{q/(1-νp)}` written as
`(ê_{p+q} + ê_{p-q})/2` and `y₂ = (ê_{p+q} - ê_{p-q})/2`, `W(y₁, y₂) = q ê_{(p+q) ⊕_ν (p-q)}`,
and `(p+q) ⊕_ν (p-q) = -α - ν β` when `p = -α/2`, `q² = (α² - 4β)/4`. -/
theorem wronskian_expCosh_expSinh {a b : ℂ} (ha : T.IsNuRegressive (fun _ ↦ a + b))
    (hb : T.IsNuRegressive (fun _ ↦ a - b)) {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T.kappaSub) :
    wronskian T (fun s ↦ (T.nablaExp (fun _ ↦ a + b) s t₀ + T.nablaExp (fun _ ↦ a - b) s t₀) / 2)
      (fun s ↦ (T.nablaExp (fun _ ↦ a + b) s t₀ - T.nablaExp (fun _ ↦ a - b) s t₀) / 2) t =
      b * T.nablaExp (fun s ↦ 2 * a - (T.ν s : ℂ) * (a ^ 2 - b ^ 2)) t t₀ := by
  have e₁ := ha.const_nablaExp ht₀ ht.1
  have e₂ := hb.const_nablaExp ht₀ ht.1
  have d₁ : T.HasNablaDerivAt
      (fun s ↦ (T.nablaExp (fun _ ↦ a + b) s t₀ + T.nablaExp (fun _ ↦ a - b) s t₀) / 2)
      (1 / 2 * ((a + b) * T.nablaExp (fun _ ↦ a + b) t t₀ +
        (a - b) * T.nablaExp (fun _ ↦ a - b) t t₀)) t :=
    ((e₁.fun_add e₂).const_mul (1 / 2 : ℂ)).congr ht.1 (fun _ _ ↦ by ring)
  have d₂ : T.HasNablaDerivAt
      (fun s ↦ (T.nablaExp (fun _ ↦ a + b) s t₀ - T.nablaExp (fun _ ↦ a - b) s t₀) / 2)
      (1 / 2 * ((a + b) * T.nablaExp (fun _ ↦ a + b) t t₀ -
        (a - b) * T.nablaExp (fun _ ↦ a - b) t t₀)) t :=
    ((e₁.fun_sub e₂).const_mul (1 / 2 : ℂ)).congr ht.1 (fun _ _ ↦ by ring)
  rw [wronskian, d₁.nablaDeriv_eq ht, d₂.nablaDeriv_eq ht]
  have hfun : T.nuCirclePlus (fun _ ↦ a + b) (fun _ ↦ a - b) =
      fun s ↦ 2 * a - (T.ν s : ℂ) * (a ^ 2 - b ^ 2) := by
    funext s; simp only [nuCirclePlus, Complex.real_smul]; ring
  rw [← hfun, T.nablaExp_nuCirclePlus ha hb ht.1 ht₀]
  ring

/-! ### Reduction of order (§8, Theorem 72) -/

section ReductionOfOrder

variable {c : ℂ} (hc : T.IsNuRegressive (fun _ ↦ c))
include hc

theorem isLdContinuous_inv_one_sub : T.IsLdContinuous (fun s ↦ 1 / (1 - T.ν s • c)) := by
  have h := (isLdContinuous_const T (1 : ℂ)).sub
    ((isLdContinuous_nu T).smul hc.nuCircleMinus.ldContinuous)
  refine h.congr fun s hs ↦ ?_
  rw [T.one_sub_nu_smul_nuCircleMinus _ (hc.one_sub_nu_smul_ne_zero hs), one_div]

/-- The second solution `y₂(t) = ê_c(t, t₀) ∫_{t₀}^t 1/(1 - c ν(τ)) ∇τ` (equation (42)). -/
noncomputable def reductionOfOrder (T : TimeScale) (c : ℂ) (t₀ t : ℝ) : ℂ :=
  T.nablaExp (fun _ ↦ c) t t₀ * T.nablaIntegral (fun s ↦ 1 / (1 - T.ν s • c)) t₀ t

theorem hasNablaDerivAt_reductionOfOrder {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    T.HasNablaDerivAt (reductionOfOrder T c t₀)
      (c * reductionOfOrder T c t₀ t + T.nablaExp (fun _ ↦ c) t t₀) t := by
  have h := (hc.const_nablaExp ht₀ ht).mul
    (T.hasNablaDerivAt_nablaIntegral (isLdContinuous_inv_one_sub hc) ht₀ ht) ht
  rw [T.nablaExp_rho hc ht ht₀] at h
  convert h using 1
  · rfl
  · change c * (T.nablaExp (fun _ ↦ c) t t₀ *
        T.nablaIntegral (fun s ↦ 1 / (1 - T.ν s • c)) t₀ t) + _ = _
    have hne := hc.one_sub_nu_smul_ne_zero ht
    field_simp

/-- **Theorem 72**: `y₂` solves `y^∇∇ - 2c y^∇ + c² y = 0`. -/
theorem reductionOfOrder_isSolution {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsSolutionL2 T (fun _ ↦ -2 * c) (fun _ ↦ c ^ 2) 0 (reductionOfOrder T c t₀) := by
  refine isSolution_of_hasNablaDerivAt
    (y' := fun s ↦ c * reductionOfOrder T c t₀ s + T.nablaExp (fun _ ↦ c) s t₀)
    (y'' := fun s ↦ c * (c * reductionOfOrder T c t₀ s + T.nablaExp (fun _ ↦ c) s t₀) +
      c * T.nablaExp (fun _ ↦ c) s t₀)
    (fun t ht ↦ hasNablaDerivAt_reductionOfOrder hc ht₀ ht.1)
    (fun t ht ↦ ((hasNablaDerivAt_reductionOfOrder hc ht₀ ht.1).const_mul c).add
      (hc.const_nablaExp ht₀ ht.1)) fun t _ ↦ ?_
  simp only [Pi.zero_apply]
  ring

/-- **Theorem 72** (Wronskian): `W(ê_c, y₂) = ê_{c ⊕_ν c} = ê_{2c - ν c²}`
(which is `ê_{-α-να²/4}` for `c = -α/2`). -/
theorem reductionOfOrder_wronskian {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T.kappaSub) :
    wronskian T (fun s ↦ T.nablaExp (fun _ ↦ c) s t₀) (reductionOfOrder T c t₀) t =
      T.nablaExp (fun s ↦ 2 * c - (T.ν s : ℂ) * c ^ 2) t t₀ := by
  rw [wronskian_eq_of_hasNablaDerivAt (y₁' := fun s ↦ c * T.nablaExp (fun _ ↦ c) s t₀)
    (y₂' := fun s ↦ c * reductionOfOrder T c t₀ s +
    T.nablaExp (fun _ ↦ c) s t₀) ht (hc.const_nablaExp ht₀ ht.1)
    (hasNablaDerivAt_reductionOfOrder hc ht₀ ht.1)]
  have hfun : T.nuCirclePlus (fun _ ↦ c) (fun _ ↦ c) = fun s ↦ 2 * c - (T.ν s : ℂ) * c ^ 2 := by
    funext s; simp only [nuCirclePlus, Complex.real_smul]; ring
  rw [← hfun, T.nablaExp_nuCirclePlus hc hc ht.1 ht₀]
  ring

/-- **Theorem 72** (general solution): every solution of `y^∇∇ - 2c y^∇ + c² y = 0` is
`c₁ ê_c(·, t₀) + c₂ y₂` on `T_κ`. -/
theorem reductionOfOrder_general_solution {t₀ : ℝ} (ht₀ : t₀ ∈ T) {y : ℝ → ℂ}
    (hy : IsSolutionL2 T (fun _ ↦ -2 * c) (fun _ ↦ c ^ 2) 0 y) :
    ∃ c₁ c₂ : ℂ, ∀ t ∈ T.kappaSub,
      y t = c₁ * T.nablaExp (fun _ ↦ c) t t₀ + c₂ * reductionOfOrder T c t₀ t := by
  have hreg : IsRegressiveEq T (fun _ ↦ -2 * c) (fun _ ↦ c ^ 2) 0 := by
    refine isRegressiveEq_const fun t ht ↦ ?_
    have h := mul_ne_zero (hc.regressive t ht) (hc.regressive t ht)
    simp only [Complex.real_smul] at h
    convert h using 1
    ring
  refine IsFundamentalSystem.general_solution hreg
    ⟨nablaExp_isSolution hc (by ring) ht₀, reductionOfOrder_isSolution hc ht₀,
      fun t ht ↦ ?_⟩ hy
  rw [reductionOfOrder_wronskian hc ht₀ ht]
  exact T.nablaExp_ne_zero _ _ _

end ReductionOfOrder

end Nabla

end TimeScale
