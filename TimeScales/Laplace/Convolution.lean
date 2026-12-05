/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Laplace.Basic

/-!
# Convolution (Bohner & Peterson, §3.10, second part)

## Main definitions

* `TimeScale.Laplace.Kernel`: the functions `e_α, cosh_α, sinh_α, cos_α, sin_α, h_k` of Definition
  3.104.
* `TimeScale.Laplace.conv T f g`: `(f * g)(t) = ∫₀^t f(t, σ(s)) g(s) Δs` (Definition 3.104).

## Main statements

* `TimeScale.Laplace.hasLaplace_conv` (Theorem 3.106, Exercise 3.107) and
  `TimeScale.Laplace.conv_comm`
  (Corollary 3.110), for all kernels `e_α, cosh_α, sinh_α, cos_α, sin_α, h_k`.
* `TimeScale.Laplace.hasDeltaDerivAt_conv_taylorMono_succ`: `(h_{k+1} * g)^Δ = h_k * g`, from
  Theorem 1.117.
* `TimeScale.Laplace.conv_taylorMono_taylorMono`: `h_m * h_n = h_{m+n+1}`.
* `TimeScale.Laplace.conv_deltaExp_deltaExp`, …, `TimeScale.Laplace.conv_cosΔ_taylorMono` (Theorem
  3.112 (i)–(xii),
  Exercise 3.113).

## Implementation notes

Every exponential-type kernel is `c₁ e_{λ₁}(t, s) + c₂ e_{λ₂}(t, s)`, and
`e_λ(t, σ(s)) = e_λ(t, 0) e_{⊖λ}(σ(s), 0)`, so all convolutions reduce to
`V(λ, ν)(t) = (e_λ * e_ν)(t)` (`TimeScale.Laplace.convV`), computed in Theorem 3.112 (i)–(ii).
For `f = h_k`, Theorem 1.117 (`TimeScale.hasDeltaDerivAt_deltaIntegral_param`) gives
`(h_{k+1} * g)^Δ = h_k * g` and `(h_0 * g)(t) = ∫₀^t g`, so `h_k * g` is a `(k+1)`-fold integral
of `g`. Theorem 3.106 then follows from Theorem 3.89, in place of the book's appeal to the
variation of constants formula of Theorem 5.119; Corollary 3.110 follows from
`h_m * h_n = h_{m+n+1}` and from Theorem 3.112 (iii), in place of the book's uniqueness argument.
Theorem 3.112 (ix)–(x) are stated in a corrected form (see `FORMALIZATION_NOTES.md`).
Parts (xi) and (xii) were transcribed from the printed page (p. 132) and follow from (iii)
for `e_{±iα} * h_k` by induction on `k`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.Laplace

open TimeScale TimeScale.SecondOrder

/-- The kernels allowed in Definition 3.104. -/
inductive Kernel
  | exp (α : ℂ)
  | cosh (α : ℂ)
  | sinh (α : ℂ)
  | cos (α : ℂ)
  | sin (α : ℂ)
  | taylor (k : ℕ)

namespace Kernel

variable (T : TimeScale)

/-- The two-variable function `f(t, s)` named by a kernel. -/
noncomputable def eval : Kernel → ℝ → ℝ → ℂ
  | exp α, t, s => T.deltaExp (fun _ ↦ α) t s
  | cosh α, t, s => coshΔ T (fun _ ↦ α) t s
  | sinh α, t, s => sinhΔ T (fun _ ↦ α) t s
  | cos α, t, s => cosΔ T (fun _ ↦ α) t s
  | sin α, t, s => sinΔ T (fun _ ↦ α) t s
  | taylor k, t, s => taylorMono T k t s

/-- The regressivity needed for a kernel to be defined (as in §3.2). -/
def Admissible : Kernel → Prop
  | exp α => T.IsRegressive (fun _ ↦ α)
  | cosh α => T.IsRegressive (fun t ↦ -(T.μ t : ℂ) * α ^ 2)
  | sinh α => T.IsRegressive (fun t ↦ -(T.μ t : ℂ) * α ^ 2)
  | cos α => T.IsRegressive (fun t ↦ (T.μ t : ℂ) * α ^ 2)
  | sin α => T.IsRegressive (fun t ↦ (T.μ t : ℂ) * α ^ 2)
  | taylor _ => True

/-- The kernels other than the Taylor monomials: those that are combinations of exponentials. -/
def IsExp : Kernel → Prop
  | taylor _ => False
  | _ => True

/-- The exponents `λ` with `f(t, s) = Σ cᵢ e_{λᵢ}(t, s)`, for the exponential-type kernels. -/
noncomputable def exponents : Kernel → List ℂ
  | exp α => [α]
  | cosh α => [α, -α]
  | sinh α => [α, -α]
  | cos α => [Complex.I * α, -Complex.I * α]
  | sin α => [Complex.I * α, -Complex.I * α]
  | taylor _ => []

end Kernel

variable (T : TimeScale)

/-- **Definition 3.104.** `(f * g)(t) = ∫₀^t f(t, σ(s)) g(s) Δs`. -/
noncomputable def conv (f : ℝ → ℝ → ℂ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  T.deltaIntegral (fun s ↦ f t (T.σ s) * g s) 0 t

variable {T}

/-! ### Exponential kernels -/

/-- `e_λ(t, σ(s)) = e_λ(t, 0) e_{⊖λ}(σ(s), 0)`. -/
theorem deltaExp_sigma_eq (h0 : (0 : ℝ) ∈ T) {l : ℂ} (hl : T.IsRegressive (fun _ ↦ l))
    {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    T.deltaExp (fun _ ↦ l) t (T.σ s) = T.deltaExp (fun _ ↦ l) t 0 * laplaceKernel T l s := by
  rw [laplaceKernel, T.deltaExp_circleMinus_eq_swap hl (T.sigma_mem hs) h0]
  exact (T.deltaExp_mul_deltaExp hl.rdContinuous ht h0 (T.sigma_mem hs)).symm

/-- `(e_λ(·, 0) * g)(t) = e_λ(t, 0) ∫₀^t g(s) e_{⊖λ}(σ(s), 0) Δs`. -/
theorem conv_deltaExp_eq (h0 : (0 : ℝ) ∈ T) {l : ℂ} (hl : T.IsRegressive (fun _ ↦ l))
    (g : ℝ → ℂ) {t : ℝ} (ht : t ∈ T) :
    conv T (fun t s ↦ T.deltaExp (fun _ ↦ l) t s) g t =
      T.deltaExp (fun _ ↦ l) t 0 * T.deltaIntegral (fun s ↦ g s * laplaceKernel T l s) 0 t := by
  rw [conv, ← T.deltaIntegral_const_mul]
  exact T.deltaIntegral_congr_on (fun s hs ↦ by rw [deltaExp_sigma_eq h0 hl ht hs]; ring) 0 t

/-- `e_λ(σ(t), 0) e_{⊖λ}(σ(t), 0) = 1`. -/
theorem deltaExp_sigma_mul_laplaceKernel (h0 : (0 : ℝ) ∈ T) {l : ℂ}
    (hl : T.IsRegressive (fun _ ↦ l)) {t : ℝ} (ht : t ∈ T) :
    T.deltaExp (fun _ ↦ l) (T.σ t) 0 * laplaceKernel T l t = 1 := by
  rw [laplaceKernel, T.deltaExp_circleMinus hl (T.sigma_mem ht) h0]
  exact mul_inv_cancel₀ (T.deltaExp_ne_zero _ _ _)

/-- `V(λ, ν)(t) = e_λ(t, 0) ∫₀^t e_ν(s, 0) e_{⊖λ}(σ(s), 0) Δs`, i.e. `(e_λ * e_ν)(t)`. -/
noncomputable def convV (T : TimeScale) (l n : ℂ) (t : ℝ) : ℂ :=
  T.deltaExp (fun _ ↦ l) t 0 *
    T.deltaIntegral (fun s ↦ T.deltaExp (fun _ ↦ n) s 0 * laplaceKernel T l s) 0 t

/-- **Theorem 3.112 (i)**, in the form used below: for `λ ≠ ν`,
`V(λ, ν)(t) = (e_ν(t, 0) - e_λ(t, 0)) / (ν - λ)`. -/
theorem convV_of_ne (h0 : (0 : ℝ) ∈ T) {l n : ℂ} (hl : T.IsRegressive (fun _ ↦ l))
    (hn : T.IsRegressive (fun _ ↦ n)) (hne : n - l ≠ 0) {t : ℝ} (ht : t ∈ T) :
    convV T l n t = (T.deltaExp (fun _ ↦ n) t 0 - T.deltaExp (fun _ ↦ l) t 0) / (n - l) := by
  have hrd := (isRdContinuous_deltaExp hn h0).mul (isRdContinuous_laplaceKernel h0 hl)
  rw [convV, T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrd
    (fun s hs ↦ hasDeltaDerivAt_deltaExp_circleSub h0 hn hl hne hs.1) h0 ht]
  have h3 : T.deltaExp (T.circleSub (fun _ ↦ n) (fun _ ↦ l)) t 0 =
      T.deltaExp (fun _ ↦ n) t 0 / T.deltaExp (fun _ ↦ l) t 0 :=
    T.deltaExp_circleSub hn hl ht h0
  have := T.deltaExp_ne_zero (fun _ ↦ l) t 0
  simp only [T.deltaExp_self, h3]
  field_simp

/-- **Theorem 3.112 (ii)**, in the form used below:
`V(λ, λ)(t) = e_λ(t, 0) ∫₀^t 1/(1 + λμ(s)) Δs`. -/
theorem convV_self (h0 : (0 : ℝ) ∈ T) {l : ℂ} (hl : T.IsRegressive (fun _ ↦ l)) (t : ℝ) :
    convV T l l t = T.deltaExp (fun _ ↦ l) t 0 *
      T.deltaIntegral (fun s ↦ 1 / (1 + l * (T.μ s : ℂ))) 0 t := by
  rw [convV]
  congr 1
  refine T.deltaIntegral_congr_on (fun s hs ↦ ?_) 0 t
  rw [(deltaExp_circleMinus_sigma hl h0 hs).1, T.deltaExp_circleMinus hl hs h0]
  have := T.deltaExp_ne_zero (fun _ ↦ l) s 0
  have := one_add_mu_mul_ne_zero_of_isRegressive hl hs
  have : (1 : ℂ) + l * (T.μ s : ℂ) ≠ 0 := by rwa [mul_comm]
  field_simp

theorem convV_comm (h0 : (0 : ℝ) ∈ T) {l n : ℂ} (hl : T.IsRegressive (fun _ ↦ l))
    (hn : T.IsRegressive (fun _ ↦ n)) {t : ℝ} (ht : t ∈ T) : convV T l n t = convV T n l t := by
  by_cases h : n - l = 0
  · rw [sub_eq_zero.mp h]
  · have h' : l - n ≠ 0 := fun h' ↦ h (by linear_combination -h')
    rw [convV_of_ne h0 hl hn h ht, convV_of_ne h0 hn hl h' ht]
    field_simp
    ring

/-- `(f * g)(t)` for `f = c₁ e_{λ₁} + c₂ e_{λ₂}` and `g = d₁ e_{ν₁}(·, 0) + d₂ e_{ν₂}(·, 0)`. -/
theorem conv_comb_comb (h0 : (0 : ℝ) ∈ T) {f : ℝ → ℝ → ℂ} {g : ℝ → ℂ}
    {c₁ c₂ l₁ l₂ d₁ d₂ n₁ n₂ : ℂ} (hl₁ : T.IsRegressive (fun _ ↦ l₁))
    (hl₂ : T.IsRegressive (fun _ ↦ l₂)) (hn₁ : T.IsRegressive (fun _ ↦ n₁))
    (hn₂ : T.IsRegressive (fun _ ↦ n₂))
    (hf : ∀ t s, f t s = c₁ * T.deltaExp (fun _ ↦ l₁) t s + c₂ * T.deltaExp (fun _ ↦ l₂) t s)
    (hg : ∀ s ∈ T, g s = d₁ * T.deltaExp (fun _ ↦ n₁) s 0 + d₂ * T.deltaExp (fun _ ↦ n₂) s 0)
    {t : ℝ} (ht : t ∈ T) :
    conv T f g t = c₁ * d₁ * convV T l₁ n₁ t + c₁ * d₂ * convV T l₁ n₂ t +
      c₂ * d₁ * convV T l₂ n₁ t + c₂ * d₂ * convV T l₂ n₂ t := by
  have e₁ := isRdContinuous_deltaExp hn₁ h0
  have e₂ := isRdContinuous_deltaExp hn₂ h0
  have k₁ := isRdContinuous_laplaceKernel h0 hl₁
  have k₂ := isRdContinuous_laplaceKernel h0 hl₂
  have hI : ∀ {l : ℂ}, T.IsRdContinuous (laplaceKernel T l) → T.deltaIntegral
      (fun s ↦ g s * laplaceKernel T l s) 0 t =
      d₁ * T.deltaIntegral (fun s ↦ T.deltaExp (fun _ ↦ n₁) s 0 * laplaceKernel T l s) 0 t +
      d₂ * T.deltaIntegral (fun s ↦ T.deltaExp (fun _ ↦ n₂) s 0 * laplaceKernel T l s) 0 t :=
    fun k ↦ by
      rw [T.deltaIntegral_congr_on (g := fun s ↦
          d₁ * (T.deltaExp (fun _ ↦ n₁) s 0 * laplaceKernel T _ s) +
          d₂ * (T.deltaExp (fun _ ↦ n₂) s 0 * laplaceKernel T _ s))
          (fun s hs ↦ by rw [hg s hs]; ring) 0 t,
        T.deltaIntegral_add ((e₁.mul k).const_mul _) ((e₂.mul k).const_mul _) h0 ht,
        T.deltaIntegral_const_mul, T.deltaIntegral_const_mul]
  have hgr : T.IsRdContinuous g :=
    ((e₁.const_mul d₁).add (e₂.const_mul d₂)).congr fun s hs ↦ (hg s hs).symm
  rw [conv, T.deltaIntegral_congr_on (g := fun s ↦
      (c₁ * T.deltaExp (fun _ ↦ l₁) t 0) * (g s * laplaceKernel T l₁ s) +
      (c₂ * T.deltaExp (fun _ ↦ l₂) t 0) * (g s * laplaceKernel T l₂ s))
      (fun s hs ↦ by rw [hf, deltaExp_sigma_eq h0 hl₁ ht hs, deltaExp_sigma_eq h0 hl₂ ht hs]; ring)
      0 t,
    T.deltaIntegral_add ((hgr.mul k₁).const_mul _) ((hgr.mul k₂).const_mul _) h0 ht,
    T.deltaIntegral_const_mul, T.deltaIntegral_const_mul, hI k₁, hI k₂]
  simp only [convV]
  ring

/-- The exponential kernels are combinations `c₁ e_{λ₁} + c₂ e_{λ₂}` of regressive
exponentials. -/
theorem Kernel.decomp {K : Kernel} (hK : K.IsExp) (hA : K.Admissible T) :
    ∃ c₁ l₁ c₂ l₂ : ℂ, l₁ ∈ K.exponents ∧ l₂ ∈ K.exponents ∧
      T.IsRegressive (fun _ ↦ l₁) ∧ T.IsRegressive (fun _ ↦ l₂) ∧
      ∀ t s, K.eval T t s = c₁ * T.deltaExp (fun _ ↦ l₁) t s +
        c₂ * T.deltaExp (fun _ ↦ l₂) t s := by
  cases K with
  | exp α => exact ⟨1, α, 0, α, by simp [Kernel.exponents], by simp [Kernel.exponents], hA, hA,
      fun t s ↦ by simp [Kernel.eval]⟩
  | cosh α =>
    obtain ⟨h₁, h₂⟩ := isRegressive_pm (isRdContinuous_const T α) hA
    exact ⟨1 / 2, α, 1 / 2, -α, by simp [Kernel.exponents], by simp [Kernel.exponents], h₁, h₂,
      fun t s ↦ by simp only [Kernel.eval, coshΔ, Pi.neg_def]; ring⟩
  | sinh α =>
    obtain ⟨h₁, h₂⟩ := isRegressive_pm (isRdContinuous_const T α) hA
    exact ⟨1 / 2, α, -(1 / 2), -α, by simp [Kernel.exponents], by simp [Kernel.exponents], h₁,
      h₂, fun t s ↦ by simp only [Kernel.eval, sinhΔ, Pi.neg_def]; ring⟩
  | cos α =>
    obtain ⟨h₁, h₂⟩ := isRegressive_I_mul (isRdContinuous_const T α) hA
    exact ⟨1 / 2, Complex.I * α, 1 / 2, -Complex.I * α, by simp [Kernel.exponents],
      by simp [Kernel.exponents], h₁, h₂, fun t s ↦ by simp only [Kernel.eval, cosΔ]; ring⟩
  | sin α =>
    obtain ⟨h₁, h₂⟩ := isRegressive_I_mul (isRdContinuous_const T α) hA
    exact ⟨1 / (2 * Complex.I), Complex.I * α, -(1 / (2 * Complex.I)), -Complex.I * α,
      by simp [Kernel.exponents], by simp [Kernel.exponents], h₁, h₂,
      fun t s ↦ by simp only [Kernel.eval, sinΔ]; ring⟩
  | taylor k => exact absurd hK id

/-- **Theorem 3.106 for `f = e_λ`** (the book's first case): if `e_λ e_{⊖z} → 0` and
`(e_λ * g) e_{⊖z} → 0`, then `z ≠ λ`, `ℒ{e_λ}(z) = 1/(z - λ)` and
`ℒ{e_λ * g}(z) = ℒ{g}(z)/(z - λ)`. -/
theorem hasLaplace_conv_deltaExp (hT : IsT0 T) {l z G : ℂ} (hl : T.IsRegressive (fun _ ↦ l))
    {g : ℝ → ℂ} (hg : T.IsRdContinuous g) (hG : HasLaplace T g z G)
    (hl₁ : Tendsto (fun t ↦ T.deltaExp (fun _ ↦ l) t 0 *
      T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) (atTopT T) (𝓝 0))
    (hl₂ : Tendsto (fun t ↦ conv T (fun t s ↦ T.deltaExp (fun _ ↦ l) t s) g t *
      T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) (atTopT T) (𝓝 0)) :
    z - l ≠ 0 ∧ HasLaplace T (fun t ↦ T.deltaExp (fun _ ↦ l) t 0) z (1 / (z - l)) ∧
      HasLaplace T (conv T (fun t s ↦ T.deltaExp (fun _ ↦ l) t s) g) z (G / (z - l)) := by
  have hz := hG.1
  have h0 := hT.zero_mem
  have := hT.neBot
  have hne : z - l ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hl₁
    have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℂ)) (atTopT T) (𝓝 0) := hl₁.congr' (by
      filter_upwards [eventually_mem_atTopT] with t ht
      rw [T.deltaExp_circleMinus hl ht h0]
      exact mul_inv_cancel₀ (T.deltaExp_ne_zero _ _ _))
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
  refine ⟨hne, hasLaplace_deltaExp hT hl hz (sub_ne_zero.mp hne) (hl₁.congr' ?_), ?_⟩
  · filter_upwards [eventually_mem_atTopT] with t ht
    rw [T.deltaExp_circleSub hl hz ht h0, T.deltaExp_circleMinus hz ht h0, div_eq_mul_inv]
  set A : ℝ → ℂ := fun t ↦ T.deltaIntegral (fun s ↦ g s * laplaceKernel T l s) 0 t with hA
  set y : ℝ → ℂ := fun t ↦ T.deltaExp (fun _ ↦ l) t 0 * A t with hy
  have hk := isRdContinuous_laplaceKernel h0 hl
  have hy' : ∀ t ∈ T, T.HasDeltaDerivAt y (l * y t + g t) t := fun t ht ↦ by
    have h := (T.hasDeltaDerivAt_deltaExp hl h0 ht).mul
      (T.hasDeltaDerivAt_deltaIntegral (hg.mul hk) h0 ht) ht
    convert h using 1
    have := deltaExp_sigma_mul_laplaceKernel h0 hl ht
    simp only [hy]
    linear_combination (-g t) * this
  have hyc : T.IsRdContinuous y :=
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt fun t ht ↦ hy' t ht.1)
  have hkz := isRdContinuous_laplaceKernel h0 hz
  have key : ∀ b ∈ T, T.deltaIntegral (fun t ↦ y t * laplaceKernel T z t) 0 b =
      (T.deltaIntegral (fun t ↦ g t * laplaceKernel T z t) 0 b -
        y b * T.deltaExp (T.circleMinus (fun _ ↦ z)) b 0) / (z - l) := by
    intro b hb
    have h := deltaIntegral_deriv_mul_laplaceKernel hT hz hy' ((hyc.const_mul l).add hg) hb
    rw [T.deltaIntegral_congr_on (g := fun t ↦ l * (y t * laplaceKernel T z t) +
        g t * laplaceKernel T z t) (fun t _ ↦ by ring) 0 b,
      T.deltaIntegral_add ((hyc.mul hkz).const_mul l) (hg.mul hkz) h0 hb,
      T.deltaIntegral_const_mul] at h
    have hy0 : y 0 = 0 := by simp [hy, hA]
    rw [hy0] at h
    rw [eq_div_iff hne]
    linear_combination -h
  have hY : HasLaplace T y z (G / (z - l)) := by
    refine ⟨hz, ?_⟩
    have hl₂' : Tendsto (fun t ↦ y t * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0)
        (atTopT T) (𝓝 0) := hl₂.congr' (by
      filter_upwards [eventually_mem_atTopT] with t ht
      rw [conv_deltaExp_eq h0 hl g ht])
    have hlim := (hG.2.sub hl₂').div_const (z - l)
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_mem_atTopT] with b hb
    rw [key b hb]
  exact hY.congr fun t ht ↦ (conv_deltaExp_eq h0 hl g ht).symm

/-- `t ↦ (e_λ * g)(t)` is rd-continuous. -/
theorem isRdContinuous_conv_deltaExp (h0 : (0 : ℝ) ∈ T) {l : ℂ}
    (hl : T.IsRegressive (fun _ ↦ l)) {g : ℝ → ℂ} (hg : T.IsRdContinuous g) :
    T.IsRdContinuous (conv T (fun t s ↦ T.deltaExp (fun _ ↦ l) t s) g) := by
  refine ((isRdContinuous_deltaExp hl h0).mul (IsRdContinuous.of_continuousOn
    (T.continuousOn_of_hasDeltaDerivAt fun t ht ↦ T.hasDeltaDerivAt_deltaIntegral
      (hg.mul (isRdContinuous_laplaceKernel h0 hl)) h0 ht.1))).congr fun t ht ↦ ?_
  exact (conv_deltaExp_eq h0 hl g ht).symm

/-- `(f * g)(t) = c₁ (e_{λ₁} * g)(t) + c₂ (e_{λ₂} * g)(t)` for `f = c₁ e_{λ₁} + c₂ e_{λ₂}`. -/
theorem conv_comb_eq (h0 : (0 : ℝ) ∈ T) {f : ℝ → ℝ → ℂ} {g : ℝ → ℂ} {c₁ c₂ l₁ l₂ : ℂ}
    (hl₁ : T.IsRegressive (fun _ ↦ l₁)) (hl₂ : T.IsRegressive (fun _ ↦ l₂))
    (hf : ∀ t s, f t s = c₁ * T.deltaExp (fun _ ↦ l₁) t s + c₂ * T.deltaExp (fun _ ↦ l₂) t s)
    (hg : T.IsRdContinuous g) {t : ℝ} (ht : t ∈ T) :
    conv T f g t = c₁ * conv T (fun t s ↦ T.deltaExp (fun _ ↦ l₁) t s) g t +
      c₂ * conv T (fun t s ↦ T.deltaExp (fun _ ↦ l₂) t s) g t := by
  rw [conv_deltaExp_eq h0 hl₁ g ht, conv_deltaExp_eq h0 hl₂ g ht, conv,
    T.deltaIntegral_congr_on (f := fun s ↦ f t (T.σ s) * g s) (g := fun s ↦
      (c₁ * T.deltaExp (fun _ ↦ l₁) t 0) * (g s * laplaceKernel T l₁ s) +
      (c₂ * T.deltaExp (fun _ ↦ l₂) t 0) * (g s * laplaceKernel T l₂ s))
      (fun s hs ↦ by rw [hf, deltaExp_sigma_eq h0 hl₁ ht hs, deltaExp_sigma_eq h0 hl₂ ht hs]; ring)
      0 t,
    T.deltaIntegral_add ((hg.mul (isRdContinuous_laplaceKernel h0 hl₁)).const_mul _)
      ((hg.mul (isRdContinuous_laplaceKernel h0 hl₂)).const_mul _) h0 ht,
    T.deltaIntegral_const_mul, T.deltaIntegral_const_mul]
  ring

/-- **Theorem 3.106 (Convolution Theorem)** (Exercise 3.107), for the exponential-type
kernels `e_α, cosh_α, sinh_α, cos_α, sin_α`. For each exponent `λ` of the kernel
(`f = Σ cᵢ e_{λᵢ}`) we assume `e_λ e_{⊖z} → 0` and `(e_λ * g) e_{⊖z} → 0`, which is what the
book's proof uses (through Theorem 3.87 and Example 3.91). See `TimeScale.Laplace.hasLaplace_conv`
for all
kernels. -/
theorem hasLaplace_conv_exp (hT : IsT0 T) (K : Kernel) (hK : K.Admissible T) (hK' : K.IsExp)
    {g : ℝ → ℂ} (hg : T.IsRdContinuous g) {z F G : ℂ}
    (hF : HasLaplace T (fun t ↦ K.eval T t 0) z F) (hG : HasLaplace T g z G)
    (hlim : ∀ l ∈ K.exponents,
      Tendsto (fun t ↦ T.deltaExp (fun _ ↦ l) t 0 * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0)
        (atTopT T) (𝓝 0) ∧
      Tendsto (fun t ↦ conv T (fun t s ↦ T.deltaExp (fun _ ↦ l) t s) g t *
        T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) (atTopT T) (𝓝 0)) :
    HasLaplace T (conv T (K.eval T) g) z (F * G) := by
  obtain ⟨c₁, l₁, c₂, l₂, hm₁, hm₂, hl₁, hl₂, hf⟩ := Kernel.decomp hK' hK
  have h0 := hT.zero_mem
  obtain ⟨hne₁, hE₁, hC₁⟩ := hasLaplace_conv_deltaExp hT hl₁ hg hG (hlim l₁ hm₁).1 (hlim l₁ hm₁).2
  obtain ⟨hne₂, hE₂, hC₂⟩ := hasLaplace_conv_deltaExp hT hl₂ hg hG (hlim l₂ hm₂).1 (hlim l₂ hm₂).2
  have := hT.neBot
  have hF' := (hE₁.linear hT (isRdContinuous_deltaExp hl₁ h0) (isRdContinuous_deltaExp hl₂ h0)
    hE₂ c₁ c₂).congr (y := fun t ↦ K.eval T t 0) fun t _ ↦ (hf t 0).symm
  have hFeq := tendsto_nhds_unique hF.2 hF'.2
  have hC := (hC₁.linear hT (isRdContinuous_conv_deltaExp h0 hl₁ hg)
    (isRdContinuous_conv_deltaExp h0 hl₂ hg) hC₂ c₁ c₂).congr
    (y := conv T (K.eval T) g) fun t ht ↦ (conv_comb_eq h0 hl₁ hl₂ hf hg ht).symm
  convert hC using 1
  rw [hFeq]
  field_simp

/-- **Corollary 3.110** for exponential-type kernels `f, g`: `f * g = g * f` on `T₀`. See
`TimeScale.Laplace.conv_comm` for all kernels. -/
theorem conv_comm_exp (hT : IsT0 T) (K L : Kernel) (hK : K.Admissible T) (hL : L.Admissible T)
    (hK' : K.IsExp) (hL' : L.IsExp) {t : ℝ} (ht : t ∈ T) :
    conv T (K.eval T) (fun s ↦ L.eval T s 0) t = conv T (L.eval T) (fun s ↦ K.eval T s 0) t := by
  obtain ⟨c₁, l₁, c₂, l₂, -, -, hl₁, hl₂, hf⟩ := Kernel.decomp hK' hK
  obtain ⟨d₁, n₁, d₂, n₂, -, -, hn₁, hn₂, hg⟩ := Kernel.decomp hL' hL
  have h0 := hT.zero_mem
  rw [conv_comb_comb h0 hl₁ hl₂ hn₁ hn₂ hf (fun s _ ↦ hg s 0) ht,
    conv_comb_comb h0 hn₁ hn₂ hl₁ hl₂ hg (fun s _ ↦ hf s 0) ht,
    convV_comm h0 hl₁ hn₁ ht, convV_comm h0 hl₁ hn₂ ht, convV_comm h0 hl₂ hn₁ ht,
    convV_comm h0 hl₂ hn₂ ht]
  ring

/-! ### Theorem 3.112 -/

theorem ne_zero_of_im_ne_zero {w : ℂ} (h : w.im ≠ 0) : w ≠ 0 := fun hw ↦ h (by simp [hw])

/-- `±iβ` are regressive constants for real `β`. -/
theorem isRegressive_I_mul_real (β : ℝ) :
    T.IsRegressive (fun _ ↦ Complex.I * β) ∧ T.IsRegressive (fun _ ↦ -Complex.I * β) := by
  have hp : T.IsRegressive (fun t ↦ (T.μ t : ℂ) * (fun _ ↦ (β : ℂ)) t ^ 2) :=
    ⟨isRdContinuous_mu_complex.mul (isRdContinuous_const T _), fun t _ ↦ by
      rw [Complex.real_smul]
      have h0 : (0 : ℝ) < 1 + T.μ t * (T.μ t * β ^ 2) := by
        have := T.mu_nonneg t
        positivity
      change (1 : ℂ) + (T.μ t : ℂ) * ((T.μ t : ℂ) * (β : ℂ) ^ 2) ≠ 0
      exact_mod_cast h0.ne'⟩
  exact isRegressive_I_mul (isRdContinuous_const T _) hp

/-- **Theorem 3.112 (i).** For `α ≠ β`, `(e_α * e_β)(t) = (e_β(t, 0) - e_α(t, 0)) / (β - α)`. -/
theorem conv_deltaExp_deltaExp (hT : IsT0 T) {α β : ℂ} (hα : T.IsRegressive (fun _ ↦ α))
    (hβ : T.IsRegressive (fun _ ↦ β)) (hne : α ≠ β) {t : ℝ} (ht : t ∈ T) :
    conv T (Kernel.eval T (.exp α)) (fun s ↦ T.deltaExp (fun _ ↦ β) s 0) t =
      (T.deltaExp (fun _ ↦ β) t 0 - T.deltaExp (fun _ ↦ α) t 0) / (β - α) := by
  change conv T (fun t s ↦ T.deltaExp (fun _ ↦ α) t s) _ t = _
  rw [conv_deltaExp_eq hT.zero_mem hα _ ht]
  exact convV_of_ne hT.zero_mem hα hβ (sub_ne_zero.mpr hne.symm) ht

/-- **Theorem 3.112 (ii)** (Exercise 3.113).
`(e_α * e_α)(t) = e_α(t, 0) ∫₀^t 1/(1 + αμ(s)) Δs`. -/
theorem conv_deltaExp_self (hT : IsT0 T) {α : ℂ} (hα : T.IsRegressive (fun _ ↦ α)) {t : ℝ}
    (ht : t ∈ T) :
    conv T (Kernel.eval T (.exp α)) (fun s ↦ T.deltaExp (fun _ ↦ α) s 0) t =
      T.deltaExp (fun _ ↦ α) t 0 * T.deltaIntegral (fun s ↦ 1 / (1 + α * (T.μ s : ℂ))) 0 t := by
  change conv T (fun t s ↦ T.deltaExp (fun _ ↦ α) t s) _ t = _
  rw [conv_deltaExp_eq hT.zero_mem hα _ ht]
  exact convV_self hT.zero_mem hα t

/-- The right-hand side of Theorem 3.112 (iii):
`e_α(u, 0)/α^{k+1} - ∑_{j=0}^k h_j(u, 0)/α^{k+1-j}`. -/
noncomputable def taylorConvRHS (T : TimeScale) (α : ℂ) (k : ℕ) (u : ℝ) : ℂ :=
  T.deltaExp (fun _ ↦ α) u 0 / α ^ (k + 1) -
    ∑ j ∈ Finset.range (k + 1), taylorMono T j u 0 / α ^ (k + 1 - j)

theorem taylorConvRHS_zero (α : ℂ) (u : ℝ) :
    taylorConvRHS T α 0 u = T.deltaExp (fun _ ↦ α) u 0 / α - 1 / α := by
  simp only [taylorConvRHS, zero_add, Finset.sum_range_one, pow_one, Nat.sub_zero]
  rfl

theorem taylorConvRHS_succ {α : ℂ} (h0 : α ≠ 0) (k : ℕ) (u : ℝ) :
    taylorConvRHS T α (k + 1) u = (taylorConvRHS T α k u - taylorMono T (k + 1) u 0) / α := by
  simp only [taylorConvRHS]
  rw [Finset.sum_range_succ, show k + 1 + 1 - (k + 1) = 1 by omega, pow_one]
  have hs : ∑ j ∈ Finset.range (k + 1), taylorMono T j u 0 / α ^ (k + 1 + 1 - j) =
      (∑ j ∈ Finset.range (k + 1), taylorMono T j u 0 / α ^ (k + 1 - j)) / α := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show k + 1 + 1 - j = (k + 1 - j) + 1 by
      have := Finset.mem_range.mp hj
      omega, pow_succ, div_div]
  rw [hs, pow_succ]
  field_simp
  ring

theorem taylorConvRHS_zero_right {α : ℂ} (h0 : α ≠ 0) (k : ℕ) :
    taylorConvRHS T α k 0 = 0 := by
  induction k with
  | zero =>
    rw [taylorConvRHS_zero, T.deltaExp_self, sub_self]
  | succ k ih =>
    rw [taylorConvRHS_succ h0, ih]
    have : taylorMono T (k + 1) 0 0 = 0 := T.deltaIntegral_self _ _
    rw [this]
    simp

theorem hasDeltaDerivAt_taylorConvRHS (hT : IsT0 T) {α : ℂ} (hα : T.IsRegressive (fun _ ↦ α))
    (h0 : α ≠ 0) (k : ℕ) {t : ℝ} (ht : t ∈ T) :
    T.HasDeltaDerivAt (taylorConvRHS T α k) (α * taylorConvRHS T α k t + taylorMono T k t 0) t := by
  induction k generalizing t with
  | zero =>
    have h := ((T.hasDeltaDerivAt_deltaExp hα hT.zero_mem ht).const_mul (1 / α)).sub
      (hasDeltaDerivAt_const T (1 / α) t)
    have e : (fun u ↦ 1 / α * T.deltaExp (fun _ ↦ α) u 0 - 1 / α) = taylorConvRHS T α 0 := by
      funext u
      rw [taylorConvRHS_zero]
      ring
    rw [e] at h
    convert h using 1
    rw [taylorConvRHS_zero, show taylorMono T 0 t 0 = 1 from rfl]
    field_simp
    ring
  | succ k ih =>
    have e : taylorConvRHS T α (k + 1) =
        fun u ↦ 1 / α * (taylorConvRHS T α k u - taylorMono T (k + 1) u 0) := by
      funext u
      rw [taylorConvRHS_succ h0]
      ring
    rw [e]
    convert ((ih ht).sub (hasDeltaDerivAt_taylorMono k hT.zero_mem (hT.mem_kappa ht))).const_mul
      (1 / α) using 1
    field_simp
    ring

/-- **Theorem 3.112 (iii).** For `α ≠ 0`,
`(e_α * h_k)(t) = e_α(t, 0)/α^{k+1} - ∑_{j=0}^k h_j(t, 0)/α^{k+1-j}`. -/
theorem conv_deltaExp_taylorMono (hT : IsT0 T) {α : ℂ} (hα : T.IsRegressive (fun _ ↦ α))
    (h0 : α ≠ 0) (k : ℕ) {t : ℝ} (ht : t ∈ T) :
    conv T (Kernel.eval T (.exp α)) (fun s ↦ taylorMono T k s 0) t =
      T.deltaExp (fun _ ↦ α) t 0 / α ^ (k + 1) -
        ∑ j ∈ Finset.range (k + 1), taylorMono T j t 0 / α ^ (k + 1 - j) := by
  have hz := hT.zero_mem
  change conv T (fun t s ↦ T.deltaExp (fun _ ↦ α) t s) _ t = taylorConvRHS T α k t
  rw [conv_deltaExp_eq hz hα _ ht]
  have hG : ∀ s ∈ T.kappa, T.HasDeltaDerivAt
      (fun u ↦ T.deltaExp (T.circleMinus (fun _ ↦ α)) u 0 * taylorConvRHS T α k u)
      (taylorMono T k s 0 * laplaceKernel T α s) s := fun s hs ↦ by
    convert (T.hasDeltaDerivAt_deltaExp hα.circleMinus hz hs.1).mul
      (hasDeltaDerivAt_taylorConvRHS hT hα h0 k hs.1) hs.1 using 1
    rw [show T.deltaExp (T.circleMinus (fun _ ↦ α)) (T.σ s) 0 = laplaceKernel T α s from rfl,
      (deltaExp_circleMinus_sigma hα hz hs.1).2 h0]
    field_simp
    ring
  rw [T.deltaIntegral_eq_sub_of_hasDeltaDerivAt
    ((isRdContinuous_taylorMono k hz).mul (isRdContinuous_laplaceKernel hz hα)) hG hz ht,
    taylorConvRHS_zero_right h0, mul_zero, sub_zero, T.deltaExp_circleMinus hα ht hz, ← mul_assoc,
    mul_inv_cancel₀ (T.deltaExp_ne_zero _ _ _), one_mul]

/-- **Theorem 3.112 (iv)** (Exercise 3.113). For real `α, β` with `α² + β² > 0`,
`(e_α * sin_β)(t) = (β e_α(t, 0) - α sin_β(t, 0) - β cos_β(t, 0)) / (α² + β²)`. -/
theorem conv_deltaExp_sinΔ (hT : IsT0 T) {α β : ℝ} (hα : T.IsRegressive (fun _ ↦ (α : ℂ)))
    (hpos : 0 < α ^ 2 + β ^ 2) {t : ℝ} (ht : t ∈ T) :
    conv T (Kernel.eval T (.exp α)) (fun s ↦ sinΔ T (fun _ ↦ (β : ℂ)) s 0) t =
      (β * T.deltaExp (fun _ ↦ (α : ℂ)) t 0 - α * sinΔ T (fun _ ↦ (β : ℂ)) t 0 -
        β * cosΔ T (fun _ ↦ (β : ℂ)) t 0) / (α ^ 2 + β ^ 2) := by
  have hz := hT.zero_mem
  obtain ⟨hb₁, hb₂⟩ := isRegressive_I_mul_real (T := T) β
  have hab : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hpos
    norm_num at hpos
  have n₁ : Complex.I * β - α ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im] at h1 h2
    exact hab.elim (fun h ↦ h (by linarith)) fun h ↦ h (by linarith)
  have n₂ : -Complex.I * β - α ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im] at h1 h2
    exact hab.elim (fun h ↦ h (by linarith)) fun h ↦ h (by linarith)
  have hD : (α : ℂ) ^ 2 + (β : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
  rw [conv_comb_comb hz hα hα hb₁ hb₂ (c₁ := 1) (c₂ := 0) (d₁ := 1 / (2 * Complex.I))
      (d₂ := -(1 / (2 * Complex.I))) (fun t s ↦ by simp only [Kernel.eval]; ring)
      (fun s _ ↦ by simp only [sinΔ]; ring) ht,
    convV_of_ne hz hα hb₁ n₁ ht, convV_of_ne hz hα hb₂ n₂ ht]
  simp only [sinΔ, cosΔ]
  have hI := Complex.I_ne_zero
  field_simp
  ring_nf
  have := Complex.I_sq
  grind

/-- **Theorem 3.112 (v).** For real `α, β` with `α² + β² > 0`,
`(e_α * cos_β)(t) = (α e_α(t, 0) + β sin_β(t, 0) - α cos_β(t, 0)) / (α² + β²)`. -/
theorem conv_deltaExp_cosΔ (hT : IsT0 T) {α β : ℝ} (hα : T.IsRegressive (fun _ ↦ (α : ℂ)))
    (hpos : 0 < α ^ 2 + β ^ 2) {t : ℝ} (ht : t ∈ T) :
    conv T (Kernel.eval T (.exp α)) (fun s ↦ cosΔ T (fun _ ↦ (β : ℂ)) s 0) t =
      (α * T.deltaExp (fun _ ↦ (α : ℂ)) t 0 + β * sinΔ T (fun _ ↦ (β : ℂ)) t 0 -
        α * cosΔ T (fun _ ↦ (β : ℂ)) t 0) / (α ^ 2 + β ^ 2) := by
  have hz := hT.zero_mem
  obtain ⟨hb₁, hb₂⟩ := isRegressive_I_mul_real (T := T) β
  have hab : α ≠ 0 ∨ β ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hpos
    norm_num at hpos
  have n₁ : Complex.I * β - α ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im] at h1 h2
    exact hab.elim (fun h ↦ h (by linarith)) fun h ↦ h (by linarith)
  have n₂ : -Complex.I * β - α ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im] at h1 h2
    exact hab.elim (fun h ↦ h (by linarith)) fun h ↦ h (by linarith)
  have hD : (α : ℂ) ^ 2 + (β : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
  rw [conv_comb_comb hz hα hα hb₁ hb₂ (c₁ := 1) (c₂ := 0) (d₁ := 1 / 2) (d₂ := 1 / 2)
      (fun t s ↦ by simp only [Kernel.eval]; ring) (fun s _ ↦ by simp only [cosΔ]; ring) ht,
    convV_of_ne hz hα hb₁ n₁ ht, convV_of_ne hz hα hb₂ n₂ ht]
  simp only [sinΔ, cosΔ]
  have hI := Complex.I_ne_zero
  field_simp
  ring_nf
  have := Complex.I_sq
  grind

/-- **Theorem 3.112 (vi).** For real `α ≠ 0` with `α² ≠ β²`,
`(sin_α * sin_β)(t) = (α sin_β(t, 0) - β sin_α(t, 0)) / (α² - β²)`.
(The book's hypothesis `α ≠ β` must be read as `α² ≠ β²`.) -/
theorem conv_sinΔ_sinΔ (hT : IsT0 T) {α β : ℝ} (h0 : α ≠ 0) (hne : α ^ 2 ≠ β ^ 2) {t : ℝ}
    (ht : t ∈ T) :
    conv T (Kernel.eval T (.sin α)) (fun s ↦ sinΔ T (fun _ ↦ (β : ℂ)) s 0) t =
      (α * sinΔ T (fun _ ↦ (β : ℂ)) t 0 - β * sinΔ T (fun _ ↦ (α : ℂ)) t 0) / (α ^ 2 - β ^ 2) := by
  have hz := hT.zero_mem
  obtain ⟨ha₁, ha₂⟩ := isRegressive_I_mul_real (T := T) α
  obtain ⟨hb₁, hb₂⟩ := isRegressive_I_mul_real (T := T) β
  have hab : α ≠ β := fun h ↦ hne (by rw [h])
  have hab' : α ≠ -β := fun h ↦ hne (by rw [h]; ring)
  have hD : (α : ℂ) ^ 2 - (β : ℂ) ^ 2 ≠ 0 := by
    intro h
    apply hne
    exact_mod_cast (by linear_combination h : (α : ℂ) ^ 2 = β ^ 2)
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast h0
  have r0 : (β : ℂ) - α ≠ 0 := fun h ↦ by
    have h2 := congrArg Complex.re h
    simp at h2
    exact hab (by linarith)
  have r1 : (β : ℂ) + α ≠ 0 := fun h ↦ by
    have h2 := congrArg Complex.re h
    simp at h2
    exact hab' (by linarith)
  have r2 : -(β : ℂ) - α ≠ 0 := fun h ↦ by
    have h2 := congrArg Complex.re h
    simp at h2
    exact hab' (by linarith)
  have r3 : -(β : ℂ) + α ≠ 0 := fun h ↦ by
    have h2 := congrArg Complex.re h
    simp at h2
    exact hab (by linarith)
  have q0 : Complex.I * ↑β - Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact hab (by linarith)
  have q1 : -Complex.I * ↑β - Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact hab' (by linarith)
  have q2 : Complex.I * ↑β - -Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact hab' (by linarith)
  have q3 : -Complex.I * ↑β - -Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact hab (by linarith)
  rw [conv_comb_comb hz ha₁ ha₂ hb₁ hb₂ (c₁ := 1 / (2 * Complex.I)) (c₂ := -(1 / (2 * Complex.I)))
      (d₁ := 1 / (2 * Complex.I)) (d₂ := -(1 / (2 * Complex.I)))
      (fun t s ↦ by simp only [Kernel.eval, sinΔ]; ring) (fun s _ ↦ by simp only [sinΔ]; ring) ht,
    convV_of_ne hz ha₁ hb₁ q0 ht,
    convV_of_ne hz ha₁ hb₂ q1 ht,
    convV_of_ne hz ha₂ hb₁ q2 ht,
    convV_of_ne hz ha₂ hb₂ q3 ht]
  simp only [sinΔ]
  have hI := Complex.I_ne_zero
  field_simp
  ring_nf
  have := Complex.I_sq
  grind

/-- **Theorem 3.112 (vii).** For real `α ≠ 0` with `α² ≠ β²`,
`(cos_α * cos_β)(t) = (α sin_α(t, 0) - β sin_β(t, 0)) / (α² - β²)`. -/
theorem conv_cosΔ_cosΔ (hT : IsT0 T) {α β : ℝ} (h0 : α ≠ 0) (hne : α ^ 2 ≠ β ^ 2) {t : ℝ}
    (ht : t ∈ T) :
    conv T (Kernel.eval T (.cos α)) (fun s ↦ cosΔ T (fun _ ↦ (β : ℂ)) s 0) t =
      (α * sinΔ T (fun _ ↦ (α : ℂ)) t 0 - β * sinΔ T (fun _ ↦ (β : ℂ)) t 0) / (α ^ 2 - β ^ 2) := by
  have hz := hT.zero_mem
  obtain ⟨ha₁, ha₂⟩ := isRegressive_I_mul_real (T := T) α
  obtain ⟨hb₁, hb₂⟩ := isRegressive_I_mul_real (T := T) β
  have hab : α ≠ β := fun h ↦ hne (by rw [h])
  have hab' : α ≠ -β := fun h ↦ hne (by rw [h]; ring)
  have hD : (α : ℂ) ^ 2 - (β : ℂ) ^ 2 ≠ 0 := by
    intro h
    apply hne
    exact_mod_cast (by linear_combination h : (α : ℂ) ^ 2 = β ^ 2)
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast h0
  have r0 : (β : ℂ) - α ≠ 0 := fun h ↦ by
    have h2 := congrArg Complex.re h
    simp at h2
    exact hab (by linarith)
  have r1 : (β : ℂ) + α ≠ 0 := fun h ↦ by
    have h2 := congrArg Complex.re h
    simp at h2
    exact hab' (by linarith)
  have r2 : -(β : ℂ) - α ≠ 0 := fun h ↦ by
    have h2 := congrArg Complex.re h
    simp at h2
    exact hab' (by linarith)
  have r3 : -(β : ℂ) + α ≠ 0 := fun h ↦ by
    have h2 := congrArg Complex.re h
    simp at h2
    exact hab (by linarith)
  have q0 : Complex.I * ↑β - Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact hab (by linarith)
  have q1 : -Complex.I * ↑β - Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact hab' (by linarith)
  have q2 : Complex.I * ↑β - -Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact hab' (by linarith)
  have q3 : -Complex.I * ↑β - -Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact hab (by linarith)
  rw [conv_comb_comb hz ha₁ ha₂ hb₁ hb₂ (c₁ := 1 / 2) (c₂ := 1 / 2) (d₁ := 1 / 2) (d₂ := 1 / 2)
      (fun t s ↦ by simp only [Kernel.eval, cosΔ]; ring) (fun s _ ↦ by simp only [cosΔ]; ring) ht,
    convV_of_ne hz ha₁ hb₁ q0 ht,
    convV_of_ne hz ha₁ hb₂ q1 ht,
    convV_of_ne hz ha₂ hb₁ q2 ht,
    convV_of_ne hz ha₂ hb₂ q3 ht]
  simp only [sinΔ]
  have hI := Complex.I_ne_zero
  field_simp
  ring_nf
  have := Complex.I_sq
  grind

/-- **Theorem 3.112 (viii).** For real `α ≠ 0` with `α² ≠ β²`,
`(sin_α * cos_β)(t) = α (cos_β(t, 0) - cos_α(t, 0)) / (α² - β²)`. -/
theorem conv_sinΔ_cosΔ (hT : IsT0 T) {α β : ℝ} (h0 : α ≠ 0) (hne : α ^ 2 ≠ β ^ 2) {t : ℝ}
    (ht : t ∈ T) :
    conv T (Kernel.eval T (.sin α)) (fun s ↦ cosΔ T (fun _ ↦ (β : ℂ)) s 0) t =
      α * (cosΔ T (fun _ ↦ (β : ℂ)) t 0 - cosΔ T (fun _ ↦ (α : ℂ)) t 0) / (α ^ 2 - β ^ 2) := by
  have hz := hT.zero_mem
  obtain ⟨ha₁, ha₂⟩ := isRegressive_I_mul_real (T := T) α
  obtain ⟨hb₁, hb₂⟩ := isRegressive_I_mul_real (T := T) β
  have hab : α ≠ β := fun h ↦ hne (by rw [h])
  have hab' : α ≠ -β := fun h ↦ hne (by rw [h]; ring)
  have hD : (α : ℂ) ^ 2 - (β : ℂ) ^ 2 ≠ 0 := by
    intro h
    apply hne
    exact_mod_cast (by linear_combination h : (α : ℂ) ^ 2 = β ^ 2)
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast h0
  have r0 : (β : ℂ) - α ≠ 0 := fun h ↦ by
    have h2 := congrArg Complex.re h
    simp at h2
    exact hab (by linarith)
  have r1 : (β : ℂ) + α ≠ 0 := fun h ↦ by
    have h2 := congrArg Complex.re h
    simp at h2
    exact hab' (by linarith)
  have r2 : -(β : ℂ) - α ≠ 0 := fun h ↦ by
    have h2 := congrArg Complex.re h
    simp at h2
    exact hab' (by linarith)
  have r3 : -(β : ℂ) + α ≠ 0 := fun h ↦ by
    have h2 := congrArg Complex.re h
    simp at h2
    exact hab (by linarith)
  have q0 : Complex.I * ↑β - Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact hab (by linarith)
  have q1 : -Complex.I * ↑β - Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact hab' (by linarith)
  have q2 : Complex.I * ↑β - -Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact hab' (by linarith)
  have q3 : -Complex.I * ↑β - -Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact hab (by linarith)
  rw [conv_comb_comb hz ha₁ ha₂ hb₁ hb₂ (c₁ := 1 / (2 * Complex.I)) (c₂ := -(1 / (2 * Complex.I)))
      (d₁ := 1 / 2) (d₂ := 1 / 2)
      (fun t s ↦ by simp only [Kernel.eval, sinΔ]; ring) (fun s _ ↦ by simp only [cosΔ]; ring) ht,
    convV_of_ne hz ha₁ hb₁ q0 ht,
    convV_of_ne hz ha₁ hb₂ q1 ht,
    convV_of_ne hz ha₂ hb₁ q2 ht,
    convV_of_ne hz ha₂ hb₂ q3 ht]
  simp only [cosΔ]
  have hI := Complex.I_ne_zero
  field_simp
  ring_nf
  have := Complex.I_sq
  grind

/-- **Theorem 3.112 (ix)**, corrected. For real `α ≠ 0`,
`(sin_α * sin_α)(t) = sin_α(t, 0)/(2α) - (e_{iα}(t, 0) A₊(t) + e_{-iα}(t, 0) A₋(t))/4`, where
`A_±(t) = ∫₀^t 1/(1 ± iαμ(s)) Δs`. On `T = ℝ`, `A_± = t` and this is the book's
`sin_α(t, 0)/(2α) - (t/2) cos_α(t, 0)`; the printed formula fails on other time scales
(e.g. `T = ℤ`, `t = 2`). -/
theorem conv_sinΔ_self (hT : IsT0 T) {α : ℝ} (h0 : α ≠ 0) {t : ℝ} (ht : t ∈ T) :
    conv T (Kernel.eval T (.sin α)) (fun s ↦ sinΔ T (fun _ ↦ (α : ℂ)) s 0) t =
      sinΔ T (fun _ ↦ (α : ℂ)) t 0 / (2 * α) -
        (T.deltaExp (fun _ ↦ Complex.I * α) t 0 *
            T.deltaIntegral (fun s ↦ 1 / (1 + Complex.I * α * (T.μ s : ℂ))) 0 t +
          T.deltaExp (fun _ ↦ -Complex.I * α) t 0 *
            T.deltaIntegral (fun s ↦ 1 / (1 + -Complex.I * α * (T.μ s : ℂ))) 0 t) / 4 := by
  have hz := hT.zero_mem
  obtain ⟨ha₁, ha₂⟩ := isRegressive_I_mul_real (T := T) α
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast h0
  have q1 : -Complex.I * ↑α - Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact h0 (by linarith)
  have q2 : Complex.I * ↑α - -Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact h0 (by linarith)
  rw [conv_comb_comb hz ha₁ ha₂ ha₁ ha₂ (c₁ := 1 / (2 * Complex.I)) (c₂ := -(1 / (2 * Complex.I)))
      (d₁ := 1 / (2 * Complex.I)) (d₂ := -(1 / (2 * Complex.I)))
      (fun t s ↦ by simp only [Kernel.eval, sinΔ]; ring) (fun s _ ↦ by simp only [sinΔ]; ring) ht,
    convV_of_ne hz ha₁ ha₂ q1 ht, convV_of_ne hz ha₂ ha₁ q2 ht, convV_self hz ha₁ t,
    convV_self hz ha₂ t]
  simp only [sinΔ]
  have hI := Complex.I_ne_zero
  field_simp
  ring_nf
  have := Complex.I_sq
  grind

/-- **Theorem 3.112 (x)**, corrected as (ix). For real `α ≠ 0`,
`(cos_α * cos_α)(t) = sin_α(t, 0)/(2α) + (e_{iα}(t, 0) A₊(t) + e_{-iα}(t, 0) A₋(t))/4`
(the book: `sin_α(t, 0)/(2α) + (t/2) cos_α(t, 0)`, valid on `T = ℝ`). -/
theorem conv_cosΔ_self (hT : IsT0 T) {α : ℝ} (h0 : α ≠ 0) {t : ℝ} (ht : t ∈ T) :
    conv T (Kernel.eval T (.cos α)) (fun s ↦ cosΔ T (fun _ ↦ (α : ℂ)) s 0) t =
      sinΔ T (fun _ ↦ (α : ℂ)) t 0 / (2 * α) +
        (T.deltaExp (fun _ ↦ Complex.I * α) t 0 *
            T.deltaIntegral (fun s ↦ 1 / (1 + Complex.I * α * (T.μ s : ℂ))) 0 t +
          T.deltaExp (fun _ ↦ -Complex.I * α) t 0 *
            T.deltaIntegral (fun s ↦ 1 / (1 + -Complex.I * α * (T.μ s : ℂ))) 0 t) / 4 := by
  have hz := hT.zero_mem
  obtain ⟨ha₁, ha₂⟩ := isRegressive_I_mul_real (T := T) α
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast h0
  have q1 : -Complex.I * ↑α - Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact h0 (by linarith)
  have q2 : Complex.I * ↑α - -Complex.I * ↑α ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    exact h0 (by linarith)
  rw [conv_comb_comb hz ha₁ ha₂ ha₁ ha₂ (c₁ := 1 / 2) (c₂ := 1 / 2) (d₁ := 1 / 2) (d₂ := 1 / 2)
      (fun t s ↦ by simp only [Kernel.eval, cosΔ]; ring) (fun s _ ↦ by simp only [cosΔ]; ring) ht,
    convV_of_ne hz ha₁ ha₂ q1 ht, convV_of_ne hz ha₂ ha₁ q2 ht, convV_self hz ha₁ t,
    convV_self hz ha₂ t]
  simp only [sinΔ]
  have hI := Complex.I_ne_zero
  field_simp
  ring_nf

/-! ### Theorem 3.112 (xi)–(xii) -/

/-- The right-hand side of Theorem 3.112 (xi). For odd `k` the book's upper summation limit
`(k - 1)/2` equals `k / 2` (natural division), so one sum covers both cases. -/
noncomputable def sinTaylorRHS (T : TimeScale) (α : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  (-1) ^ ((k + 1) * (k + 2) / 2) / (α : ℂ) ^ (k + 1) *
      (if Even k then cosΔ T (fun _ ↦ (α : ℂ)) t 0 else sinΔ T (fun _ ↦ (α : ℂ)) t 0) +
    ∑ j ∈ Finset.range (k / 2 + 1), (-1) ^ j * taylorMono T (k - 2 * j) t 0 / (α : ℂ) ^ (2 * j + 1)

/-- The right-hand side of Theorem 3.112 (xii) (the upper limits `(k - 2)/2`, `(k - 1)/2` are
`(k + 1)/2 - 1`). -/
noncomputable def cosTaylorRHS (T : TimeScale) (α : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  (-1) ^ (k * (k + 1) / 2) / (α : ℂ) ^ (k + 1) *
      (if Even k then sinΔ T (fun _ ↦ (α : ℂ)) t 0 else cosΔ T (fun _ ↦ (α : ℂ)) t 0) +
    ∑ j ∈ Finset.range ((k + 1) / 2),
      (-1) ^ j * taylorMono T (k - 2 * j - 1) t 0 / (α : ℂ) ^ (2 * j + 2)

theorem neg_one_pow_tri_succ (k : ℕ) :
    (-1 : ℂ) ^ ((k + 1 + 1) * (k + 1 + 2) / 2) = -(-1) ^ (k * (k + 1) / 2) := by
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
  have h2 : (k + 1 + 1) * (k + 1 + 2) = k * (k + 1) + 4 * k + 6 := by ring
  have h3 : (k + 1 + 1) * (k + 1 + 2) / 2 = k * (k + 1) / 2 + (2 * k + 3) := by
    rw [h2]
    omega
  rw [h3, pow_add, Odd.neg_one_pow (n := 2 * k + 3) ⟨k + 1, by ring⟩]
  ring

theorem sinTaylorRHS_succ {α : ℝ} (k : ℕ) (t : ℝ) :
    sinTaylorRHS T α (k + 1) t = (taylorMono T (k + 1) t 0 - cosTaylorRHS T α k t) / α := by
  simp only [sinTaylorRHS, cosTaylorRHS]
  rw [neg_one_pow_tri_succ, show (k + 1) / 2 + 1 = (k + 1) / 2 + 1 from rfl,
    Finset.sum_range_succ']
  have hs : ∑ j ∈ Finset.range ((k + 1) / 2), (-1 : ℂ) ^ (j + 1) *
      taylorMono T (k + 1 - 2 * (j + 1)) t 0 / (α : ℂ) ^ (2 * (j + 1) + 1) =
      -(∑ j ∈ Finset.range ((k + 1) / 2),
        (-1) ^ j * taylorMono T (k - 2 * j - 1) t 0 / (α : ℂ) ^ (2 * j + 2)) / α := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show k + 1 - 2 * (j + 1) = k - 2 * j - 1 by omega]
    ring
  rw [hs]
  by_cases he : Even k
  · simp only [he, Nat.even_add_one, not_true_eq_false, ite_false, ite_true, mul_zero,
      Nat.sub_zero, pow_zero, pow_one, one_mul, zero_add]
    ring
  · simp only [he, Nat.even_add_one, not_false_eq_true, ite_false, ite_true, mul_zero,
      Nat.sub_zero, pow_zero, pow_one, one_mul, zero_add]
    ring

theorem cosTaylorRHS_succ {α : ℝ} (k : ℕ) (t : ℝ) :
    cosTaylorRHS T α (k + 1) t = sinTaylorRHS T α k t / α := by
  simp only [cosTaylorRHS, sinTaylorRHS]
  rw [show (k + 1 + 1) / 2 = k / 2 + 1 by omega, add_div, Finset.sum_div]
  congr 1
  · by_cases he : Even k
    · simp only [he, Nat.even_add_one, not_true_eq_false, ite_false, ite_true]
      ring
    · simp only [he, Nat.even_add_one, not_false_eq_true, ite_false, ite_true]
      ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show k + 1 - 2 * j - 1 = k - 2 * j by omega]
    ring

/-- `sin_α * h_k` and `cos_α * h_k` through Theorem 3.112 (iii) for `e_{±iα} * h_k`. -/
theorem taylorConvRHS_I (hα0 : (α : ℝ) ≠ 0) (k : ℕ) (t : ℝ) :
    1 / (2 * Complex.I) * (taylorConvRHS T (Complex.I * α) k t -
        taylorConvRHS T (-Complex.I * α) k t) = sinTaylorRHS T α k t ∧
      1 / 2 * (taylorConvRHS T (Complex.I * α) k t + taylorConvRHS T (-Complex.I * α) k t) =
        cosTaylorRHS T α k t := by
  have ha : (α : ℂ) ≠ 0 := by exact_mod_cast hα0
  have hI := Complex.I_ne_zero
  have h₁ : Complex.I * (α : ℂ) ≠ 0 := mul_ne_zero hI ha
  have h₂ : -Complex.I * (α : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hI) ha
  induction k with
  | zero =>
    have h1 : taylorMono T 0 t 0 = 1 := rfl
    simp only [taylorConvRHS_zero, sinTaylorRHS, cosTaylorRHS, sinΔ, cosΔ]
    simp [h1]
    constructor
    · field_simp
      ring_nf
      have := Complex.I_sq
      grind
    · field_simp
      ring_nf
  | succ k ih =>
    rw [taylorConvRHS_succ h₁, taylorConvRHS_succ h₂, sinTaylorRHS_succ, cosTaylorRHS_succ,
      ← ih.1, ← ih.2]
    constructor
    · field_simp
      ring_nf
      have := Complex.I_sq
      grind
    · field_simp
      ring_nf

/-- **Theorem 3.112 (xi).** For real `α ≠ 0` and `k ≥ 0`,
`(sin_α * h_k)(t) = (-1)^{(k+1)(k+2)/2} α^{-(k+1)} cos_α(t, 0)
  + ∑_{j=0}^{k/2} (-1)^j h_{k-2j}(t, 0)/α^{2j+1}` for even `k`,
and the same with `sin_α` and upper limit `(k-1)/2` for odd `k`
(`TimeScale.Laplace.sinTaylorRHS`). -/
theorem conv_sinΔ_taylorMono (hT : IsT0 T) {α : ℝ} (h0 : α ≠ 0) (k : ℕ) {t : ℝ} (ht : t ∈ T) :
    conv T (Kernel.eval T (.sin α)) (fun s ↦ taylorMono T k s 0) t = sinTaylorRHS T α k t := by
  obtain ⟨ha₁, ha₂⟩ := isRegressive_I_mul_real (T := T) α
  have ha : (α : ℂ) ≠ 0 := by exact_mod_cast h0
  have hE₁ : conv T (fun t s ↦ T.deltaExp (fun _ ↦ Complex.I * α) t s)
      (fun s ↦ taylorMono T k s 0) t = taylorConvRHS T (Complex.I * α) k t :=
    conv_deltaExp_taylorMono hT ha₁ (mul_ne_zero Complex.I_ne_zero ha) k ht
  have hE₂ : conv T (fun t s ↦ T.deltaExp (fun _ ↦ -Complex.I * α) t s)
      (fun s ↦ taylorMono T k s 0) t = taylorConvRHS T (-Complex.I * α) k t :=
    conv_deltaExp_taylorMono hT ha₂ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ha) k ht
  rw [conv_comb_eq hT.zero_mem ha₁ ha₂ (c₁ := 1 / (2 * Complex.I)) (c₂ := -(1 / (2 * Complex.I)))
    (fun t s ↦ by simp only [Kernel.eval, sinΔ]; ring) (isRdContinuous_taylorMono k hT.zero_mem)
    ht, hE₁, hE₂, ← (taylorConvRHS_I h0 k t).1]
  ring

/-- **Theorem 3.112 (xii).** For real `α ≠ 0` and `k ≥ 0`,
`(cos_α * h_k)(t) = (-1)^{k(k+1)/2} α^{-(k+1)} sin_α(t, 0)
  + ∑_{j=0}^{(k-2)/2} (-1)^j h_{k-2j-1}(t, 0)/α^{2j+2}` for even `k`,
and the same with `cos_α` and upper limit `(k-1)/2` for odd `k`
(`TimeScale.Laplace.cosTaylorRHS`). -/
theorem conv_cosΔ_taylorMono (hT : IsT0 T) {α : ℝ} (h0 : α ≠ 0) (k : ℕ) {t : ℝ} (ht : t ∈ T) :
    conv T (Kernel.eval T (.cos α)) (fun s ↦ taylorMono T k s 0) t = cosTaylorRHS T α k t := by
  obtain ⟨ha₁, ha₂⟩ := isRegressive_I_mul_real (T := T) α
  have ha : (α : ℂ) ≠ 0 := by exact_mod_cast h0
  have hE₁ : conv T (fun t s ↦ T.deltaExp (fun _ ↦ Complex.I * α) t s)
      (fun s ↦ taylorMono T k s 0) t = taylorConvRHS T (Complex.I * α) k t :=
    conv_deltaExp_taylorMono hT ha₁ (mul_ne_zero Complex.I_ne_zero ha) k ht
  have hE₂ : conv T (fun t s ↦ T.deltaExp (fun _ ↦ -Complex.I * α) t s)
      (fun s ↦ taylorMono T k s 0) t = taylorConvRHS T (-Complex.I * α) k t :=
    conv_deltaExp_taylorMono hT ha₂ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ha) k ht
  rw [conv_comb_eq hT.zero_mem ha₁ ha₂ (c₁ := 1 / 2) (c₂ := 1 / 2)
    (fun t s ↦ by simp only [Kernel.eval, cosΔ]; ring) (isRdContinuous_taylorMono k hT.zero_mem)
    ht, hE₁, hE₂, ← (taylorConvRHS_I h0 k t).2]
  ring

/-! ### Taylor kernels: Theorem 3.106 and Corollary 3.110 for `h_k` -/

theorem isRdContinuous_taylorMono_sigma_mul (k : ℕ) {g : ℝ → ℂ} (hg : T.IsRdContinuous g)
    {t : ℝ} (ht : t ∈ T) : T.IsRdContinuous (fun s ↦ taylorMono T k t (T.σ s) * g s) :=
  (isRdContinuous_taylorMono_sigma k ht).mul hg

/-- `(h_0 * g)(t) = ∫₀^t g(s) Δs`. -/
theorem conv_taylorMono_zero_eq (g : ℝ → ℂ) (t : ℝ) :
    conv T (taylorMono T 0) g t = T.deltaIntegral g 0 t :=
  T.deltaIntegral_congr_on (fun s _ ↦ by rw [taylorMono_zero_apply, one_mul]) 0 t

/-- `(h_{k+1} * g)^Δ = h_k * g` on `T₀`, by Theorem 1.117 (i) applied to
`f(t, s) = h_{k+1}(t, σ(s)) g(s)`. -/
theorem hasDeltaDerivAt_conv_taylorMono_succ (hT : IsT0 T) (k : ℕ) {g : ℝ → ℂ}
    (hg : T.IsRdContinuous g) {t : ℝ} (ht : t ∈ T) :
    T.HasDeltaDerivAt (conv T (taylorMono T (k + 1)) g) (conv T (taylorMono T k) g t) t := by
  have h0 := hT.zero_mem
  set F : ℝ → ℝ → ℂ := fun s r ↦ taylorMono T (k + 1) s (T.σ r) * g r with hF
  set F' : ℝ → ℝ → ℂ := fun s r ↦ taylorMono T k s (T.σ r) * g r with hF'
  have hσt := T.sigma_mem ht
  have hfst : Tendsto Prod.fst (𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t)) (𝓝[(T : Set ℝ)] t) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun _ hp ↦ hp.1
  have hsnd : Tendsto Prod.snd (𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t)) (𝓝[(T : Set ℝ)] t) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun _ hp ↦ hp.2
  -- the uniform estimate
  have hu : ∀ ε > 0, ∀ᶠ s in 𝓝[(T : Set ℝ)] t, ∀ r ∈ T, 0 ≤ r → r < t →
      ‖F (T.σ t) r - F s r - (T.σ t - s) • F' t r‖ ≤ ε * |T.σ t - s| := by
    obtain ⟨G, hG0, hG⟩ := hg.exists_norm_le_on_Icc 0 t
    set B := T.σ t + 2
    set L := B ^ (k - 1) * G
    have hB : 0 ≤ B := by have := (hT.nonneg t ht).trans (T.le_sigma t); positivity
    have hL : 0 ≤ L := by positivity
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Metric.ball_mem_nhds t (show 0 < min 1 (ε / (L + 1)) by positivity))] with s hsT hsδ
    intro r hr hr0 hrt
    rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hsδ
    have hu := T.sigma_mem hr
    have hut : T.σ r ≤ t := T.sigma_le_of_lt ht hrt
    have hu0 : 0 ≤ T.σ r := hr0.trans (T.le_sigma r)
    have e1 := taylorMono_succ_sub k hσt hsT hu
    have e2 : T.deltaIntegral (fun τ ↦ taylorMono T k τ (T.σ r) - taylorMono T k t (T.σ r))
        s (T.σ t) = T.deltaIntegral (fun τ ↦ taylorMono T k τ (T.σ r)) s (T.σ t) -
          (T.σ t - s) • taylorMono T k t (T.σ r) := by
      rw [T.deltaIntegral_sub (isRdContinuous_taylorMono k hu) (isRdContinuous_const T _) hsT hσt,
        T.deltaIntegral_const hsT hσt]
    have e : F (T.σ t) r - F s r - (T.σ t - s) • F' t r =
        T.deltaIntegral (fun τ ↦ taylorMono T k τ (T.σ r) - taylorMono T k t (T.σ r))
          s (T.σ t) * g r := by
      rw [e2, ← e1]
      simp only [hF, hF', Complex.real_smul]
      ring
    have hI : ‖T.deltaIntegral (fun τ ↦ taylorMono T k τ (T.σ r) - taylorMono T k t (T.σ r))
        s (T.σ t)‖ ≤ B ^ (k - 1) * |s - t| * |T.σ t - s| := by
      refine T.norm_deltaIntegral_le_of_norm_le_abs hsT hσt fun τ hτ h1 h2 ↦ ?_
      have hτt := T.abs_sub_le_of_mem_Ico_sigma hτ h1 h2
      have hmin := le_min (show t - 1 ≤ s by linarith [(abs_lt.mp hsδ.1).1])
        (show t - 1 ≤ T.σ t by linarith [T.le_sigma t])
      have hmax := max_le (show s ≤ T.σ t + 1 by linarith [(abs_lt.mp hsδ.1).2, T.le_sigma t])
        (show T.σ t ≤ T.σ t + 1 by linarith)
      have hBv : B = T.σ t + 2 := rfl
      have hst := T.le_sigma t
      have ht0 := hT.nonneg t ht
      have hτu : |τ - T.σ r| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
      have htu : |t - T.σ r| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
      calc _ ≤ B ^ (k - 1) * |τ - t| := norm_taylorMono_sub_le k hτ ht hu hτu htu
        _ ≤ B ^ (k - 1) * |s - t| := by gcongr
    rw [e, norm_mul]
    calc _ ≤ B ^ (k - 1) * |s - t| * |T.σ t - s| * G :=
          mul_le_mul hI (hG r ⟨hr, hr0, hrt.le⟩) (norm_nonneg _) (by positivity)
      _ = (L * |s - t|) * |T.σ t - s| := by ring
      _ ≤ ε * |T.σ t - s| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc L * |s - t| ≤ (L + 1) * |s - t| := by nlinarith [abs_nonneg (s - t)]
            _ ≤ (L + 1) * (ε / (L + 1)) := by gcongr; exact hsδ.2.le
            _ = ε := by field_simp
  -- the local bound
  have hbdd : ∃ M, ∀ᶠ p in 𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t), ‖F p.1 p.2‖ ≤ M := by
    obtain ⟨G, hG0, hG⟩ := hg.exists_norm_le_on_Icc (t - 1) (t + 1)
    have hσev : ∀ᶠ r in 𝓝[(T : Set ℝ)] t, T.σ r ≤ T.σ t + 1 := by
      rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
      · filter_upwards [(T.tendsto_sigma_nhdsWithin_of_sigma_eq ht hσ).mono_right
          nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t))] with r hr
        rw [hσ]
        exact le_of_lt hr
      · filter_upwards [T.eventually_le_of_not_isRightDense ht
          fun hrd ↦ hrs.lt_sigma.ne' hrd.sigma_eq] with r hrt
        linarith [T.sigma_mono ht hrt]
    have hball : Metric.ball t 1 ∈ 𝓝[(T : Set ℝ)] t :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t one_pos)
    set D := T.σ t - t + 3 with hDv
    have hD0 : 0 ≤ D := by linarith [T.le_sigma t]
    refine ⟨D ^ (k + 1) * G, ?_⟩
    filter_upwards [hfst.eventually self_mem_nhdsWithin, hsnd.eventually self_mem_nhdsWithin,
      hsnd.eventually hσev, hfst.eventually hball, hsnd.eventually hball] with p hp1 hp2 hp3 hp4 hp5
    rw [Real.dist_eq] at hp4 hp5
    have h4 := abs_lt.mp hp4
    have h5 := abs_lt.mp hp5
    have hD : |p.1 - T.σ p.2| ≤ D :=
      abs_le.mpr ⟨by linarith [T.le_sigma p.2], by linarith [T.le_sigma p.2, T.le_sigma t]⟩
    simp only [hF, norm_mul]
    exact mul_le_mul ((norm_taylorMono_le (k + 1) hp1 (T.sigma_mem hp2)).trans
      (pow_le_pow_left₀ (abs_nonneg _) hD _)) (hG p.2 ⟨hp2, by linarith, by linarith⟩)
      (norm_nonneg _) (pow_nonneg hD0 _)
  -- continuity at `(t, t)` when `σ(t) = t`
  have hcont : T.σ t = t →
      ContinuousWithinAt (Function.uncurry F) ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t) := by
    intro hσ
    have hval : Function.uncurry F (t, t) = 0 := by
      simp only [Function.uncurry_apply_pair, hF, hσ, taylorMono_succ_self, zero_mul]
    rw [ContinuousWithinAt, hval]
    have h1 : Tendsto (fun p : ℝ × ℝ ↦ p.1 - T.σ p.2)
        (𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t)) (𝓝 (t - t)) :=
      (hfst.mono_right nhdsWithin_le_nhds).sub
        (((T.tendsto_sigma_nhdsWithin_of_sigma_eq ht hσ).comp hsnd).mono_right nhdsWithin_le_nhds)
    have h2 : Tendsto (fun p : ℝ × ℝ ↦ ‖g p.2‖)
        (𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t)) (𝓝 ‖g t‖) :=
      ((hg.continuousWithinAt_of_sigma_eq t ht hσ).tendsto.comp hsnd).norm
    have h3 := (h1.abs.pow (k + 1)).mul h2
    rw [sub_self, abs_zero, zero_pow (Nat.succ_ne_zero k), zero_mul] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hfst.eventually self_mem_nhdsWithin, hsnd.eventually self_mem_nhdsWithin]
      with p hp1 hp2
    simp only [Function.uncurry, hF, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_taylorMono_le (k + 1) hp1 (T.sigma_mem hp2))
      (norm_nonneg _)
  have h := T.hasDeltaDerivAt_deltaIntegral_param (f := F) (f' := F') h0 ht (hT.nonneg t ht)
    (fun s hs ↦ isRdContinuous_taylorMono_sigma_mul (k + 1) hg hs)
    (isRdContinuous_taylorMono_sigma_mul k hg ht) hu hbdd hcont
  have hval : conv T (taylorMono T k) g t = T.deltaIntegral (F' t) 0 t + F (T.σ t) t := by
    change _ = T.deltaIntegral (F' t) 0 t + taylorMono T (k + 1) (T.σ t) (T.σ t) * g t
    rw [taylorMono_succ_self, zero_mul, add_zero]
    rfl
  rw [hval]
  exact h

/-- `h_k * g` is continuous on `T₀` (indeed `Δ`-differentiable). -/
theorem continuousOn_conv_taylorMono (hT : IsT0 T) (k : ℕ) {g : ℝ → ℂ}
    (hg : T.IsRdContinuous g) : ContinuousOn (conv T (taylorMono T k) g) (T : Set ℝ) := by
  cases k with
  | zero =>
    exact T.continuousOn_of_hasDeltaDerivAt fun t ht ↦
      (T.hasDeltaDerivAt_deltaIntegral hg hT.zero_mem ht.1).congr ht.1
        fun s _ ↦ (conv_taylorMono_zero_eq g s).symm
  | succ k =>
    exact T.continuousOn_of_hasDeltaDerivAt fun t ht ↦
      hasDeltaDerivAt_conv_taylorMono_succ hT k hg ht.1

/-- `(h_{k+1} * g)(t) = ∫₀^t (h_k * g)(s) Δs` on `T₀`. -/
theorem conv_taylorMono_succ_eq (hT : IsT0 T) (k : ℕ) {g : ℝ → ℂ} (hg : T.IsRdContinuous g)
    {t : ℝ} (ht : t ∈ T) :
    conv T (taylorMono T (k + 1)) g t = T.deltaIntegral (conv T (taylorMono T k) g) 0 t := by
  rw [T.deltaIntegral_eq_sub_of_hasDeltaDerivAt
    (IsRdContinuous.of_continuousOn (continuousOn_conv_taylorMono hT k hg))
    (fun s hs ↦ hasDeltaDerivAt_conv_taylorMono_succ hT k hg hs.1) hT.zero_mem ht]
  simp [conv]

/-- **Theorem 3.106 for `f = h_k`**: `ℒ{h_k * g}(z) = ℒ{g}(z) / z^{k+1}`, provided
`(h_j * g)(t) e_{⊖z}(t, 0) → 0` for `j ≤ k` (the boundary terms of Theorem 3.89). -/
theorem hasLaplace_conv_taylorMono (hT : IsT0 T) (k : ℕ) {g : ℝ → ℂ} (hg : T.IsRdContinuous g)
    {z G : ℂ} (hG : HasLaplace T g z G) (hz0 : z ≠ 0)
    (hlim : ∀ j ≤ k, Tendsto (fun t ↦ conv T (taylorMono T j) g t *
      T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) (atTopT T) (𝓝 0)) :
    HasLaplace T (conv T (taylorMono T k) g) z (G / z ^ (k + 1)) := by
  induction k with
  | zero =>
    have h := hG.deltaIntegral hT hg hz0 ((hlim 0 le_rfl).congr' (by
      filter_upwards [eventually_mem_atTopT] with t ht
      rw [conv_taylorMono_zero_eq, mul_comm]))
    rw [zero_add, pow_one]
    exact h.congr fun t _ ↦ (conv_taylorMono_zero_eq g t).symm
  | succ k ih =>
    have h := (ih fun j hj ↦ hlim j (hj.trans k.le_succ)).deltaIntegral hT
      (IsRdContinuous.of_continuousOn (continuousOn_conv_taylorMono hT k hg)) hz0
      ((hlim (k + 1) le_rfl).congr' (by
        filter_upwards [eventually_mem_atTopT] with t ht
        rw [conv_taylorMono_succ_eq hT k hg ht, mul_comm]))
    rw [pow_succ, ← div_div]
    exact h.congr fun t ht ↦ (conv_taylorMono_succ_eq hT k hg ht).symm

theorem Kernel.eq_taylor_of_not_isExp {K : Kernel} (h : ¬K.IsExp) : ∃ k, K = .taylor k := by
  cases K <;> first | exact absurd trivial h | exact ⟨_, rfl⟩

/-- **Theorem 3.106 (Convolution Theorem)** (Exercise 3.107): `ℒ{f * g} = ℒ{f} ℒ{g}` for every
kernel of Definition 3.104. For an exponential-type kernel `f = Σ cᵢ e_{λᵢ}` we assume
`e_λ e_{⊖z} → 0` and `(e_λ * g) e_{⊖z} → 0` for each exponent `λ` (`hlim`); for `f = h_k`, that
`h_j e_{⊖z} → 0` and `(h_j * g) e_{⊖z} → 0` for `j ≤ k` (`hlimk`). These are the boundary
conditions used by the book's proof (through Theorems 3.87, 3.89, 3.90 and Example 3.91). -/
theorem hasLaplace_conv (hT : IsT0 T) (K : Kernel) (hK : K.Admissible T)
    {g : ℝ → ℂ} (hg : T.IsRdContinuous g) {z F G : ℂ}
    (hF : HasLaplace T (fun t ↦ K.eval T t 0) z F) (hG : HasLaplace T g z G)
    (hlim : ∀ l ∈ K.exponents,
      Tendsto (fun t ↦ T.deltaExp (fun _ ↦ l) t 0 * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0)
        (atTopT T) (𝓝 0) ∧
      Tendsto (fun t ↦ conv T (fun t s ↦ T.deltaExp (fun _ ↦ l) t s) g t *
        T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) (atTopT T) (𝓝 0))
    (hlimk : ∀ k, K = .taylor k → ∀ j ≤ k,
      Tendsto (fun t ↦ taylorMono T j t 0 * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0)
        (atTopT T) (𝓝 0) ∧
      Tendsto (fun t ↦ conv T (taylorMono T j) g t *
        T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) (atTopT T) (𝓝 0)) :
    HasLaplace T (conv T (K.eval T) g) z (F * G) := by
  by_cases hK' : K.IsExp
  · exact hasLaplace_conv_exp hT K hK hK' hg hF hG hlim
  obtain ⟨k, rfl⟩ := Kernel.eq_taylor_of_not_isExp hK'
  have hl := hlimk k rfl
  have hz := hG.1
  have := hT.neBot
  have hz0 : z ≠ 0 := by
    rintro rfl
    have hc : T.circleMinus (fun _ ↦ (0 : ℂ)) = 0 := by
      funext t
      simp [TimeScale.circleMinus]
    have h1 := (hl 0 (Nat.zero_le k)).1
    simp only [hc, T.deltaExp_zero, taylorMono_zero_apply, mul_one] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
  have hFk := hasLaplace_taylorMono hT k hz hz0 fun i hi ↦ (hl i hi).1
  have hFeq := tendsto_nhds_unique hF.2 hFk.2
  have h := hasLaplace_conv_taylorMono hT k hg hG hz0 fun j hj ↦ (hl j hj).2
  rw [hFeq]
  convert h using 1
  all_goals first | rfl | exact one_div_mul_eq_div _ _

/-- `h_m * h_n = h_{m+n+1}` on `T₀`: `(h_m(·, 0) * h_n(·, 0))(t) = h_{m+n+1}(t, 0)`. -/
theorem conv_taylorMono_taylorMono (hT : IsT0 T) (m n : ℕ) {t : ℝ} (ht : t ∈ T) :
    conv T (taylorMono T m) (fun s ↦ taylorMono T n s 0) t = taylorMono T (m + n + 1) t 0 := by
  induction m generalizing t with
  | zero =>
    rw [conv_taylorMono_zero_eq, zero_add]
    rfl
  | succ m ih =>
    rw [conv_taylorMono_succ_eq hT m (isRdContinuous_taylorMono n hT.zero_mem) ht,
      show m + 1 + n + 1 = (m + n + 1) + 1 by omega, taylorMono_succ_apply]
    exact T.deltaIntegral_congr_on (fun s hs ↦ ih hs) 0 t

/-- `(h_k * e_α(·, 0))(t)` equals the right-hand side of Theorem 3.112 (iii), for `α ≠ 0`. -/
theorem conv_taylorMono_deltaExp_eq (hT : IsT0 T) {α : ℂ} (hα : T.IsRegressive (fun _ ↦ α))
    (h0 : α ≠ 0) (k : ℕ) {t : ℝ} (ht : t ∈ T) :
    conv T (taylorMono T k) (fun s ↦ T.deltaExp (fun _ ↦ α) s 0) t = taylorConvRHS T α k t := by
  have he := isRdContinuous_deltaExp hα hT.zero_mem
  induction k generalizing t with
  | zero =>
    have hd : ∀ s ∈ T.kappa, T.HasDeltaDerivAt (taylorConvRHS T α 0)
        (T.deltaExp (fun _ ↦ α) s 0) s := fun s hs ↦ by
      convert hasDeltaDerivAt_taylorConvRHS hT hα h0 0 hs.1 using 1
      rw [taylorConvRHS_zero, taylorMono_zero_apply]
      field_simp
      ring
    rw [conv_taylorMono_zero_eq, T.deltaIntegral_eq_sub_of_hasDeltaDerivAt he hd hT.zero_mem ht,
      taylorConvRHS_zero_right h0, sub_zero]
  | succ k ih =>
    have hR : T.IsRdContinuous (taylorConvRHS T α k) := IsRdContinuous.of_continuousOn
      (T.continuousOn_of_hasDeltaDerivAt fun s hs ↦ hasDeltaDerivAt_taylorConvRHS hT hα h0 k hs.1)
    have hd : ∀ s ∈ T.kappa, T.HasDeltaDerivAt (taylorConvRHS T α (k + 1))
        (taylorConvRHS T α k s) s := fun s hs ↦ by
      convert hasDeltaDerivAt_taylorConvRHS hT hα h0 (k + 1) hs.1 using 1
      rw [taylorConvRHS_succ h0]
      field_simp
      ring
    rw [conv_taylorMono_succ_eq hT k he ht,
      T.deltaIntegral_congr_on (g := taylorConvRHS T α k) (fun s hs ↦ ih hs) 0 t,
      T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hR hd hT.zero_mem ht,
      taylorConvRHS_zero_right h0, sub_zero]

/-- `e_α * h_k = h_k * e_α` on `T₀`. -/
theorem conv_taylorMono_deltaExp (hT : IsT0 T) {α : ℂ} (hα : T.IsRegressive (fun _ ↦ α))
    (k : ℕ) {t : ℝ} (ht : t ∈ T) :
    conv T (taylorMono T k) (fun s ↦ T.deltaExp (fun _ ↦ α) s 0) t =
      conv T (fun t s ↦ T.deltaExp (fun _ ↦ α) t s) (fun s ↦ taylorMono T k s 0) t := by
  by_cases h0 : α = 0
  · subst h0
    have he : ∀ x y, T.deltaExp (fun _ ↦ (0 : ℂ)) x y = 1 := fun x y ↦ T.deltaExp_zero x y
    have e1 : conv T (taylorMono T k) (fun s ↦ T.deltaExp (fun _ ↦ (0 : ℂ)) s 0) t =
        conv T (taylorMono T k) (fun s ↦ taylorMono T 0 s 0) t := by
      simp only [conv, he, taylorMono_zero_apply]
    have e2 : conv T (fun t s ↦ T.deltaExp (fun _ ↦ (0 : ℂ)) t s) (fun s ↦ taylorMono T k s 0) t =
        conv T (taylorMono T 0) (fun s ↦ taylorMono T k s 0) t := by
      simp only [conv, he, taylorMono_zero_apply]
    rw [e1, e2, conv_taylorMono_taylorMono hT k 0 ht, conv_taylorMono_taylorMono hT 0 k ht,
      add_zero, zero_add]
  · rw [conv_taylorMono_deltaExp_eq hT hα h0 k ht]
    exact (conv_deltaExp_taylorMono hT hα h0 k ht).symm

/-- Convolution with `h_k` is linear in the second argument. -/
theorem conv_taylorMono_comb (hT : IsT0 T) (k : ℕ) {g₁ g₂ : ℝ → ℂ} (hg₁ : T.IsRdContinuous g₁)
    (hg₂ : T.IsRdContinuous g₂) (c₁ c₂ : ℂ) {t : ℝ} (ht : t ∈ T) :
    conv T (taylorMono T k) (fun s ↦ c₁ * g₁ s + c₂ * g₂ s) t =
      c₁ * conv T (taylorMono T k) g₁ t + c₂ * conv T (taylorMono T k) g₂ t := by
  unfold conv
  rw [T.deltaIntegral_congr_on (g := fun s ↦ c₁ * (taylorMono T k t (T.σ s) * g₁ s) +
      c₂ * (taylorMono T k t (T.σ s) * g₂ s)) (fun s _ ↦ by ring) 0 t,
    T.deltaIntegral_add ((isRdContinuous_taylorMono_sigma_mul k hg₁ ht).const_mul c₁)
      ((isRdContinuous_taylorMono_sigma_mul k hg₂ ht).const_mul c₂) hT.zero_mem ht,
    T.deltaIntegral_const_mul, T.deltaIntegral_const_mul]

/-- `f * h_n = h_n * f` for an exponential-type kernel `f`. -/
theorem conv_comm_exp_taylor (hT : IsT0 T) (K : Kernel) (hK : K.Admissible T) (hK' : K.IsExp)
    (n : ℕ) {t : ℝ} (ht : t ∈ T) :
    conv T (K.eval T) (fun s ↦ taylorMono T n s 0) t =
      conv T (taylorMono T n) (fun s ↦ K.eval T s 0) t := by
  obtain ⟨c₁, l₁, c₂, l₂, -, -, hl₁, hl₂, hf⟩ := Kernel.decomp hK' hK
  have h0 := hT.zero_mem
  have e : conv T (taylorMono T n) (fun s ↦ K.eval T s 0) t = conv T (taylorMono T n)
      (fun s ↦ c₁ * T.deltaExp (fun _ ↦ l₁) s 0 + c₂ * T.deltaExp (fun _ ↦ l₂) s 0) t := by
    simp only [conv, hf]
  rw [conv_comb_eq h0 hl₁ hl₂ hf (isRdContinuous_taylorMono n h0) ht, e,
    conv_taylorMono_comb hT n (isRdContinuous_deltaExp hl₁ h0) (isRdContinuous_deltaExp hl₂ h0)
      c₁ c₂ ht, conv_taylorMono_deltaExp hT hl₁ n ht, conv_taylorMono_deltaExp hT hl₂ n ht]

/-- **Corollary 3.110.** For any two kernels `f, g` of Definition 3.104, `f * g = g * f` on
`T₀`. -/
theorem conv_comm (hT : IsT0 T) (K L : Kernel) (hK : K.Admissible T) (hL : L.Admissible T)
    {t : ℝ} (ht : t ∈ T) :
    conv T (K.eval T) (fun s ↦ L.eval T s 0) t = conv T (L.eval T) (fun s ↦ K.eval T s 0) t := by
  by_cases hK' : K.IsExp <;> by_cases hL' : L.IsExp
  · exact conv_comm_exp hT K L hK hL hK' hL' ht
  · obtain ⟨n, rfl⟩ := Kernel.eq_taylor_of_not_isExp hL'
    exact conv_comm_exp_taylor hT K hK hK' n ht
  · obtain ⟨m, rfl⟩ := Kernel.eq_taylor_of_not_isExp hK'
    exact (conv_comm_exp_taylor hT L hL hL' m ht).symm
  · obtain ⟨m, rfl⟩ := Kernel.eq_taylor_of_not_isExp hK'
    obtain ⟨n, rfl⟩ := Kernel.eq_taylor_of_not_isExp hL'
    change conv T (taylorMono T m) (fun s ↦ taylorMono T n s 0) t =
      conv T (taylorMono T n) (fun s ↦ taylorMono T m s 0) t
    rw [conv_taylorMono_taylorMono hT m n ht, conv_taylorMono_taylorMono hT n m ht, add_comm m n]

end TimeScale.Laplace
