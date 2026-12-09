/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Nabla.Exponential

/-!
# Nonhomogeneous first order linear nabla equations (Anderson et al., §5)

We treat the first order linear nabla equation `y^∇ = p(t) y + f(t)` and its adjoint
`x^∇ = -p(t) x^ρ + f(t)` for `p ∈ ℛ_ν`.

## Main results

* `TimeScale.Nabla.ivp_homogeneous`: **Theorem 30**.
* `TimeScale.Nabla.lagrange_identity`: **Theorem 34** (Lagrange identity).
* `TimeScale.Nabla.abel_first_order`: **Corollary 35** (Abel's formula).
* `TimeScale.Nabla.ivp_adjoint_homogeneous`: **Theorem 37**.
* `TimeScale.Nabla.variationOfConstantsAdjoint_spec`: **Theorem 40** with **Remark 41**.
* `TimeScale.Nabla.variationOfConstants_spec`: **Theorem 43** with **Remark 44**.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

namespace Nabla

variable {T : TimeScale} {p f : ℝ → ℂ}

/-- The first order linear operator `L₁ y = y^∇ - p y` (Definition 31), with the nabla
derivative supplied as `y'`. -/
def L₁ (p y y' : ℝ → ℂ) (t : ℝ) : ℂ := y' t - p t * y t

/-- The adjoint operator `L₁* x = x^∇ + p x^ρ` (Definition 32). -/
noncomputable def L₁Adjoint (T : TimeScale) (p x x' : ℝ → ℂ) (t : ℝ) : ℂ :=
  x' t + p t * x (T.ρ t)

/-- **Theorem 34 (Lagrange identity)**: `x^ρ L₁ y + y L₁* x = (x y)^∇`. -/
theorem lagrange_identity {x y x' y' : ℝ → ℂ} {t : ℝ} (ht : t ∈ T)
    (hx : T.HasNablaDerivAt x (x' t) t) (hy : T.HasNablaDerivAt y (y' t) t) :
    T.HasNablaDerivAt (fun s ↦ x s * y s)
      (x (T.ρ t) * L₁ p y y' t + y t * L₁Adjoint T p x x' t) t := by
  have h := hx.mul hy ht
  convert h using 1
  unfold L₁ L₁Adjoint
  ring

/-- **Corollary 35 (Abel's formula)**: if `L₁ y = 0` and `L₁* x = 0` on `T_κ`, then
`x y` is constant on `T`. -/
theorem abel_first_order {x y x' y' : ℝ → ℂ}
    (hx : ∀ t ∈ T.kappaSub, T.HasNablaDerivAt x (x' t) t)
    (hy : ∀ t ∈ T.kappaSub, T.HasNablaDerivAt y (y' t) t)
    (hLy : ∀ t ∈ T.kappaSub, L₁ p y y' t = 0)
    (hLx : ∀ t ∈ T.kappaSub, L₁Adjoint T p x x' t = 0) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    x a * y a = x b * y b :=
  T.eq_of_hasNablaDerivAt_zero (f := fun s ↦ x s * y s) ha hb fun t ht ↦ by
    have := lagrange_identity (p := p) ht.1 (hx t ht) (hy t ht)
    rwa [hLy t ht, hLx t ht, mul_zero, mul_zero, add_zero] at this

/-- **Theorem 30**: for `p ∈ ℛ_ν`, `y(t) = ê_p(t, t₀) y₀` solves `y^∇ = p y`, `y(t₀) = y₀`,
and every solution has this form. -/
theorem ivp_homogeneous (hp : T.IsNuRegressive p) {t₀ : ℝ} (ht₀ : t₀ ∈ T) (y₀ : ℂ) :
    (∀ t ∈ T, T.HasNablaDerivAt (fun s ↦ T.nablaExp p s t₀ * y₀)
        (p t * (T.nablaExp p t t₀ * y₀)) t) ∧
      ∀ y : ℝ → ℂ, (∀ t ∈ T.kappaSub, T.HasNablaDerivAt y (p t * y t) t) → y t₀ = y₀ →
        ∀ t ∈ T, y t = T.nablaExp p t t₀ * y₀ := by
  refine ⟨fun t ht ↦ ?_, fun y hy hy₀ t ht ↦ ?_⟩
  · have h := (T.hasNablaDerivAt_nablaExp hp ht₀ ht).const_mul y₀
    simp only [mul_comm y₀] at h
    convert h using 1
    ring
  · rw [T.eq_mul_nablaExp_of_hasNablaDerivAt hp hy ht ht₀, hy₀, mul_comm]

/-- Rewriting `x^∇ = -p x^ρ + f` as `x^∇ = (⊖_ν p) x + f / (1 - ν p)` (proof of Theorem 37). -/
theorem adjoint_rewrite {x : ℝ → ℂ} {x' : ℂ} {t : ℝ} (ht : t ∈ T)
    (hx : T.HasNablaDerivAt x x' t) (hne : 1 - T.ν t • p t ≠ 0) (g : ℂ) :
    x' = -p t * x (T.ρ t) + g ↔ x' = T.nuCircleMinus p t * x t + g / (1 - T.ν t • p t) := by
  rw [hx.apply_rho ht]
  unfold nuCircleMinus
  simp only [Complex.real_smul] at hne ⊢
  rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hne]
  constructor <;> intro h <;> linear_combination h

/-- **Theorem 37**: for `p ∈ ℛ_ν` the unique solution of `x^∇ = -p x^ρ`, `x(t₀) = x₀` is
`x(t) = ê_{⊖_ν p}(t, t₀) x₀`. -/
theorem ivp_adjoint_homogeneous (hp : T.IsNuRegressive p) {t₀ : ℝ} (ht₀ : t₀ ∈ T) (x₀ : ℂ) :
    (∀ t ∈ T, T.HasNablaDerivAt (fun s ↦ T.nablaExp (T.nuCircleMinus p) s t₀ * x₀)
        (-p t * (T.nablaExp (T.nuCircleMinus p) (T.ρ t) t₀ * x₀)) t) ∧
      ∀ x : ℝ → ℂ, (∀ t ∈ T.kappaSub, ∃ x', T.HasNablaDerivAt x x' t ∧
          x' = -p t * x (T.ρ t)) → x t₀ = x₀ →
        ∀ t ∈ T, x t = T.nablaExp (T.nuCircleMinus p) t t₀ * x₀ := by
  have hm := hp.nuCircleMinus
  refine ⟨fun t ht ↦ ?_, fun x hx hx₀ t ht ↦ ?_⟩
  · have h := ((ivp_homogeneous hm ht₀ x₀).1 t ht)
    have key := (adjoint_rewrite (p := p) ht h (hp.one_sub_nu_smul_ne_zero ht) 0).mpr
      (by simp)
    rw [key, add_zero] at h
    exact h
  · refine (ivp_homogeneous hm ht₀ x₀).2 x (fun s hs ↦ ?_) hx₀ t ht
    obtain ⟨x', hx', heq⟩ := hx s hs
    have key := (adjoint_rewrite (p := p) hs.1 hx' (hp.one_sub_nu_smul_ne_zero hs.1) 0).mp
      (by simpa using heq)
    rw [key, zero_div, add_zero] at hx'
    exact hx'

/-! ### Variation of constants -/

/-- The candidate solution of the adjoint IVP (Remark 41 form):
`x(t) = ê_{⊖_ν p}(t, t₀) (x₀ + ∫_{t₀}^t ê_p(τ, t₀) f(τ) ∇τ)`. -/
noncomputable def variationOfConstantsAdjoint (T : TimeScale) (p f : ℝ → ℂ) (t₀ : ℝ) (x₀ : ℂ)
    (t : ℝ) : ℂ :=
  T.nablaExp (T.nuCircleMinus p) t t₀ *
    (x₀ + T.nablaIntegral (fun τ ↦ T.nablaExp p τ t₀ * f τ) t₀ t)

theorem isLdContinuous_nablaExp_mul (hp : T.IsNuRegressive p) (hf : T.IsLdContinuous f)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) : T.IsLdContinuous (fun τ ↦ T.nablaExp p τ t₀ * f τ) :=
  (IsLdContinuous.of_continuousOn (T.continuousOn_nablaExp hp ht₀)).mul hf

/-- **Theorem 40 (existence)**: the function of Remark 41 solves `x^∇ = -p x^ρ + f`. -/
theorem hasNablaDerivAt_variationOfConstantsAdjoint (hp : T.IsNuRegressive p)
    (hf : T.IsLdContinuous f) {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) (x₀ : ℂ) :
    T.HasNablaDerivAt (variationOfConstantsAdjoint T p f t₀ x₀)
      (-p t * variationOfConstantsAdjoint T p f t₀ x₀ (T.ρ t) + f t) t := by
  have hne := hp.one_sub_nu_smul_ne_zero ht
  have hm := hp.nuCircleMinus
  have he := T.hasNablaDerivAt_nablaExp hm ht₀ ht
  have hG : T.HasNablaDerivAt
      (fun s ↦ x₀ + T.nablaIntegral (fun τ ↦ T.nablaExp p τ t₀ * f τ) t₀ s)
      (T.nablaExp p t t₀ * f t) t := by
    simpa using (hasNablaDerivAt_const (T := T) (t := t) x₀).fun_add
      (T.hasNablaDerivAt_nablaIntegral (isLdContinuous_nablaExp_mul hp hf ht₀) ht₀ ht)
  have hx := he.mul hG ht
  have hval : T.nuCircleMinus p t * T.nablaExp (T.nuCircleMinus p) t t₀ *
        (x₀ + T.nablaIntegral (fun τ ↦ T.nablaExp p τ t₀ * f τ) t₀ t) +
      T.nablaExp (T.nuCircleMinus p) (T.ρ t) t₀ * (T.nablaExp p t t₀ * f t) =
      T.nuCircleMinus p t * variationOfConstantsAdjoint T p f t₀ x₀ t +
        f t / (1 - T.ν t • p t) := by
    rw [T.nablaExp_rho hm ht ht₀, T.one_sub_nu_smul_nuCircleMinus p hne,
      T.nablaExp_nuCircleMinus hp ht ht₀]
    unfold variationOfConstantsAdjoint
    rw [T.nablaExp_nuCircleMinus hp ht ht₀]
    have h1 := T.nablaExp_ne_zero p t t₀
    field_simp
  rw [hval] at hx
  exact (adjoint_rewrite ht hx hne (f t)).mpr rfl ▸ hx

/-- **Theorem 40 (uniqueness)**: every solution of `x^∇ = -p x^ρ + f`, `x(t₀) = x₀` is given
by the variation of constants formula. -/
theorem eq_variationOfConstantsAdjoint (hp : T.IsNuRegressive p) (hf : T.IsLdContinuous f)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {x : ℝ → ℂ} {x₀ : ℂ}
    (hx : ∀ t ∈ T.kappaSub, T.HasNablaDerivAt x (-p t * x (T.ρ t) + f t) t)
    (hx₀ : x t₀ = x₀) {t : ℝ} (ht : t ∈ T) :
    x t = variationOfConstantsAdjoint T p f t₀ x₀ t := by
  have hz := (ivp_adjoint_homogeneous hp ht₀ 0).2
    (fun s ↦ x s - variationOfConstantsAdjoint T p f t₀ x₀ s) (fun s hs ↦ ⟨_,
      (hx s hs).sub (hasNablaDerivAt_variationOfConstantsAdjoint hp hf ht₀ hs.1 x₀), by ring⟩)
    (by simp [hx₀, variationOfConstantsAdjoint]) t ht
  rw [mul_zero, sub_eq_zero] at hz
  exact hz

/-- **Theorem 40** in the printed form:
`x(t) = ê_{⊖_ν p}(t, t₀) x₀ + ∫_{t₀}^t ê_{⊖_ν p}(t, τ) f(τ) ∇τ`. -/
theorem variationOfConstantsAdjoint_eq (hp : T.IsNuRegressive p) {t₀ t : ℝ} (ht₀ : t₀ ∈ T)
    (ht : t ∈ T) (x₀ : ℂ) :
    variationOfConstantsAdjoint T p f t₀ x₀ t =
      T.nablaExp (T.nuCircleMinus p) t t₀ * x₀ +
        T.nablaIntegral (fun τ ↦ T.nablaExp (T.nuCircleMinus p) t τ * f τ) t₀ t := by
  have hcongr : ∀ τ ∈ T, T.nablaExp (T.nuCircleMinus p) t τ * f τ =
      T.nablaExp (T.nuCircleMinus p) t t₀ * (T.nablaExp p τ t₀ * f τ) := by
    intro τ hτ
    rw [← T.nablaExp_mul_nablaExp hp.nuCircleMinus.ldContinuous ht ht₀ hτ,
      (T.nablaExp_eq_nablaExp_nuCircleMinus_swap hp hτ ht₀).2]
    ring
  unfold variationOfConstantsAdjoint
  rw [T.nablaIntegral_congr_on hcongr, nablaIntegral_const_mul]
  ring

/-- The candidate solution of `y^∇ = p y + f`, `y(t₀) = y₀` (Remark 44 form):
`y(t) = ê_p(t, t₀) (y₀ + ∫_{t₀}^t ê_p(t₀, ρ(τ)) f(τ) ∇τ)`. -/
noncomputable def variationOfConstants (T : TimeScale) (p f : ℝ → ℂ) (t₀ : ℝ) (y₀ : ℂ)
    (t : ℝ) : ℂ :=
  T.nablaExp p t t₀ * (y₀ + T.nablaIntegral (fun τ ↦ T.nablaExp p t₀ (T.ρ τ) * f τ) t₀ t)

theorem continuousOn_nablaExp_second (hp : T.IsNuRegressive p) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ContinuousOn (fun r ↦ T.nablaExp p t₀ r) (T : Set ℝ) := by
  have h := (T.continuousOn_nablaExp hp ht₀).inv₀ fun r _ ↦ T.nablaExp_ne_zero p r t₀
  refine h.congr fun r _ ↦ ?_
  simp [nablaExp_inv]

theorem isLdContinuous_nablaExp_rho_mul (hp : T.IsNuRegressive p) (hf : T.IsLdContinuous f)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    T.IsLdContinuous (fun τ ↦ T.nablaExp p t₀ (T.ρ τ) * f τ) :=
  (IsLdContinuous.of_continuousOn (continuousOn_nablaExp_second hp ht₀)).rhoComp.mul hf

/-- **Theorem 43 (existence)**: the function of Remark 44 solves `y^∇ = p y + f`. -/
theorem hasNablaDerivAt_variationOfConstants (hp : T.IsNuRegressive p)
    (hf : T.IsLdContinuous f) {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) (y₀ : ℂ) :
    T.HasNablaDerivAt (variationOfConstants T p f t₀ y₀)
      (p t * variationOfConstants T p f t₀ y₀ t + f t) t := by
  have he := T.hasNablaDerivAt_nablaExp hp ht₀ ht
  have hG : T.HasNablaDerivAt
      (fun s ↦ y₀ + T.nablaIntegral (fun τ ↦ T.nablaExp p t₀ (T.ρ τ) * f τ) t₀ s)
      (T.nablaExp p t₀ (T.ρ t) * f t) t := by
    simpa using (hasNablaDerivAt_const (T := T) (t := t) y₀).fun_add
      (T.hasNablaDerivAt_nablaIntegral (isLdContinuous_nablaExp_rho_mul hp hf ht₀) ht₀ ht)
  have hx := he.mul hG ht
  have h1 : T.nablaExp p (T.ρ t) t₀ * T.nablaExp p t₀ (T.ρ t) = 1 := by
    rw [← T.nablaExp_inv p (T.ρ t) t₀, mul_inv_cancel₀ (T.nablaExp_ne_zero _ _ _)]
  have hval : p t * T.nablaExp p t t₀ *
        (y₀ + T.nablaIntegral (fun τ ↦ T.nablaExp p t₀ (T.ρ τ) * f τ) t₀ t) +
      T.nablaExp p (T.ρ t) t₀ * (T.nablaExp p t₀ (T.ρ t) * f t) =
      p t * variationOfConstants T p f t₀ y₀ t + f t := by
    unfold variationOfConstants
    linear_combination f t * h1
  rw [hval] at hx
  exact hx

/-- **Theorem 43 (uniqueness)**. -/
theorem eq_variationOfConstants (hp : T.IsNuRegressive p) (hf : T.IsLdContinuous f)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {y : ℝ → ℂ} {y₀ : ℂ}
    (hy : ∀ t ∈ T.kappaSub, T.HasNablaDerivAt y (p t * y t + f t) t)
    (hy₀ : y t₀ = y₀) {t : ℝ} (ht : t ∈ T) :
    y t = variationOfConstants T p f t₀ y₀ t := by
  have hz := (ivp_homogeneous hp ht₀ 0).2
    (fun s ↦ y s - variationOfConstants T p f t₀ y₀ s) (fun s hs ↦ by
      have := (hy s hs).sub (hasNablaDerivAt_variationOfConstants hp hf ht₀ hs.1 y₀)
      convert this using 1
      ring)
    (by simp [hy₀, variationOfConstants]) t ht
  rw [mul_zero, sub_eq_zero] at hz
  exact hz

/-- **Theorem 43** in the printed form:
`y(t) = ê_p(t, t₀) y₀ + ∫_{t₀}^t ê_p(t, ρ(τ)) f(τ) ∇τ`. -/
theorem variationOfConstants_eq (hp : T.IsNuRegressive p) {t₀ t : ℝ} (ht₀ : t₀ ∈ T)
    (ht : t ∈ T) (y₀ : ℂ) :
    variationOfConstants T p f t₀ y₀ t =
      T.nablaExp p t t₀ * y₀ + T.nablaIntegral (fun τ ↦ T.nablaExp p t (T.ρ τ) * f τ) t₀ t := by
  have hcongr : ∀ τ ∈ T, T.nablaExp p t (T.ρ τ) * f τ =
      T.nablaExp p t t₀ * (T.nablaExp p t₀ (T.ρ τ) * f τ) := by
    intro τ hτ
    rw [← T.nablaExp_mul_nablaExp hp.ldContinuous ht ht₀ (T.rho_mem hτ)]
    ring
  unfold variationOfConstants
  rw [T.nablaIntegral_congr_on hcongr, nablaIntegral_const_mul]
  ring

end Nabla

end TimeScale
