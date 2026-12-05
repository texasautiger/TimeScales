/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SecondOrder.EulerCauchy

/-!
# Variation of parameters (Bohner & Peterson, §3.8)

## Main statements

* `TimeScale.SecondOrder.variationOfParameters` (Theorem 3.73).
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SecondOrder

open TimeScale

variable {T : TimeScale}

/-- Every function is continuous within `T` at a point outside `T^κ` (an isolated maximum). -/
theorem continuousWithinAt_of_not_mem_kappa {f : ℝ → ℂ} {t : ℝ} (ht : t ∈ T)
    (hk : t ∉ T.kappa) : ContinuousWithinAt f (T : Set ℝ) t := by
  have h : IsGreatest (T : Set ℝ) t ∧ ¬T.IsLeftDense t := by
    by_contra h
    exact hk ⟨ht, h⟩
  have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, s = t := by
    filter_upwards [self_mem_nhdsWithin, T.eventually_ge_of_not_isLeftDense ht h.2] with s hs h2
    exact le_antisymm (h.1.2 hs) h2
  exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by rw [hs])

/-- Points of `T` to the left of a left-dense point lie in `T^{κ²}`. -/
theorem mem_kappa2_of_lt_isLeftDense {s t : ℝ} (hs : s ∈ T) (hld : T.IsLeftDense t)
    (hst : s < t) : s ∈ kappa2 T := by
  refine ⟨T.mem_kappa_of_lt hs hld.1 hst, ?_⟩
  by_contra h
  have hg : IsGreatest (T : Set ℝ) (T.σ s) ∧ ¬T.IsLeftDense (T.σ s) := by
    by_contra h'
    exact h ⟨T.sigma_mem hs, h'⟩
  have h1 := T.sigma_le_of_lt hld.1 hst
  have h2 := hg.1.2 hld.1
  exact hg.2 (le_antisymm h1 h2 ▸ hld)

/-- A function that agrees on `T^{κ²}` with an rd-continuous function is rd-continuous. -/
theorem isRdContinuous_of_eqOn_kappa2 {f g : ℝ → ℂ} (hg : T.IsRdContinuous g)
    (h : ∀ s ∈ kappa2 T, f s = g s) : T.IsRdContinuous f where
  continuousWithinAt_of_sigma_eq t ht hσ := by
    by_cases hk2 : t ∈ kappa2 T
    · exact (hg.continuousWithinAt_of_sigma_eq t ht hσ).congr_of_eventuallyEq
        ((eventually_mem_kappa2 hk2).mono fun s hs ↦ h s hs) (h t hk2)
    · have hk : t ∉ T.kappa := fun hk ↦ hk2 ⟨hk, by rw [hσ]; exact hk⟩
      exact continuousWithinAt_of_not_mem_kappa ht hk
  exists_left_limit t hld := by
    obtain ⟨l, hl⟩ := hg.exists_left_limit t hld
    refine ⟨l, hl.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h s (mem_kappa2_of_lt_isLeftDense hs.1 hld hs.2)).symm

/-- Twice `Δ`-differentiable functions are rd-continuous (indeed continuous on `T`). -/
theorem IsTwiceDeltaDiff.isRdContinuous {y : ℝ → ℂ} (hy : IsTwiceDeltaDiff T y) :
    T.IsRdContinuous y :=
  IsRdContinuous.of_continuousOn fun t ht ↦ by
    by_cases hk : t ∈ T.kappa
    · exact (hy.1 t hk).hasDeltaDerivAt.continuousWithinAt ht
    · exact continuousWithinAt_of_not_mem_kappa ht hk

/-- For a fundamental system, `τ ↦ u(σ(τ)) g(τ) / W(σ(τ))` is rd-continuous whenever `u` is
twice differentiable (`W` is replaced on `T^{κ²}` by its Abel form). -/
theorem isRdContinuous_div_wronskian_sigma {p q g y₁ y₂ u : ℝ → ℂ}
    (hreg : IsRegressiveEq T p q g) (h₁ : IsSolution T p q 0 y₁) (h₂ : IsSolution T p q 0 y₂)
    (hu : IsTwiceDeltaDiff T u) :
    T.IsRdContinuous (fun τ ↦ u (T.σ τ) / wronskian T y₁ y₂ (T.σ τ) * g τ) := by
  by_cases hk : ∃ b, b ∈ kappa2 T
  · obtain ⟨b, hb⟩ := hk
    have hreg0 : IsRegressiveEq T p q 0 :=
      ⟨hreg.rdContinuous_p, hreg.rdContinuous_q, isRdContinuous_const T 0, hreg.regressive⟩
    have hr : T.IsRegressive (fun s ↦ -p s + (T.μ s : ℂ) * q s) :=
      ⟨hreg.rdContinuous_p.neg.add (isRdContinuous_mu_complex.mul hreg.rdContinuous_q),
        fun s hs ↦ by
          rw [Complex.real_smul]
          convert hreg.regressive s hs using 1
          ring⟩
    refine isRdContinuous_of_eqOn_kappa2 (g := fun τ ↦ u (T.σ τ) *
      (T.deltaExp (fun s ↦ -p s + (T.μ s : ℂ) * q s) b (T.σ τ) *
        (wronskian T y₁ y₂ b)⁻¹) * g τ)
      ((hu.isRdContinuous.sigmaComp.mul
        ((IsRdContinuous.of_continuousOn (T.continuousOn_deltaExp_second hr hb.1.1)).sigmaComp.mul
          (isRdContinuous_const T _))).mul hreg.rdContinuous_f) fun s hs ↦ ?_
    have hWs := abel hreg0 h₁ h₂ hb hs
    have hσ := (hasDeltaDerivAt_wronskian_of_isSolution h₁ h₂ hs).apply_sigma hs.1.1
    have heσ := T.deltaExp_sigma hr hs.1.1 hb.1.1
    have hWσ : wronskian T y₁ y₂ (T.σ s) = T.deltaExp (fun s ↦ -p s + (T.μ s : ℂ) * q s) (T.σ s) b *
        wronskian T y₁ y₂ b := by
      rw [hσ, heσ, hWs, Complex.real_smul, Complex.real_smul]
      ring
    rw [hWσ, ← T.deltaExp_inv, div_eq_mul_inv, mul_inv, inv_inv]
  · push Not at hk
    exact isRdContinuous_of_eqOn_kappa2 (isRdContinuous_const T (0 : ℂ))
      fun s hs ↦ absurd hs (hk s)

/-- **Theorem 3.73 (Variation of Parameters).** Let `t₀ ∈ T^κ` and let `y₁, y₂` be a
fundamental system of `L₂ y = 0`. Then the solution of `L₂ y = g`, `y(t₀) = y₀`,
`y^Δ(t₀) = y₀'` is
`y(t) = α₀ y₁(t) + β₀ y₂(t) + ∫_{t₀}^t (y₁(σ(τ)) y₂(t) - y₂(σ(τ)) y₁(t)) / W(σ(τ)) g(τ) Δτ`,
with `α₀ = (y₂^Δ(t₀) y₀ - y₂(t₀) y₀') / W(t₀)` and `β₀ = (y₁(t₀) y₀' - y₁^Δ(t₀) y₀) / W(t₀)`. -/
theorem variationOfParameters {p q g y₁ y₂ : ℝ → ℂ} (hreg : IsRegressiveEq T p q g)
    (hfs : IsFundamentalSystem T p q y₁ y₂) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) (y₀ y₀' : ℂ) :
    let W := wronskian T y₁ y₂
    let α₀ := (T.deltaDeriv y₂ t₀ * y₀ - y₂ t₀ * y₀') / W t₀
    let β₀ := (y₁ t₀ * y₀' - T.deltaDeriv y₁ t₀ * y₀) / W t₀
    let y : ℝ → ℂ := fun t ↦ α₀ * y₁ t + β₀ * y₂ t +
      T.deltaIntegral (fun τ ↦
        (y₁ (T.σ τ) * y₂ t - y₂ (T.σ τ) * y₁ t) / W (T.σ τ) * g τ) t₀ t
    IsSolution T p q g y ∧ y t₀ = y₀ ∧ T.deltaDeriv y t₀ = y₀' := by
  intro W α₀ β₀ y
  obtain ⟨h₁, h₂, hW⟩ := hfs
  set a : ℝ → ℂ := fun τ ↦ y₁ (T.σ τ) / W (T.σ τ) * g τ with hadef
  set b : ℝ → ℂ := fun τ ↦ y₂ (T.σ τ) / W (T.σ τ) * g τ with hbdef
  have ha : T.IsRdContinuous a := isRdContinuous_div_wronskian_sigma hreg h₁ h₂ h₁.1
  have hb : T.IsRdContinuous b := isRdContinuous_div_wronskian_sigma hreg h₁ h₂ h₂.1
  set A : ℝ → ℂ := fun t ↦ T.deltaIntegral a t₀ t with hAdef
  set B : ℝ → ℂ := fun t ↦ T.deltaIntegral b t₀ t with hBdef
  have hA : ∀ t ∈ T, T.HasDeltaDerivAt A (a t) t := fun t ht ↦
    T.hasDeltaDerivAt_deltaIntegral ha ht₀.1 ht
  have hB : ∀ t ∈ T, T.HasDeltaDerivAt B (b t) t := fun t ht ↦
    T.hasDeltaDerivAt_deltaIntegral hb ht₀.1 ht
  set z : ℝ → ℂ := fun t ↦ α₀ * y₁ t + β₀ * y₂ t + (y₂ t * A t - y₁ t * B t) with hzdef
  have hyz : ∀ t ∈ T, z t = y t := fun t ht ↦ by
    simp only [hzdef, y]
    congr 1
    have e : (fun τ ↦ (y₁ (T.σ τ) * y₂ t - y₂ (T.σ τ) * y₁ t) / W (T.σ τ) * g τ) =
        fun τ ↦ y₂ t * a τ - y₁ t * b τ := by
      funext τ
      simp only [hadef, hbdef]
      ring
    rw [e, T.deltaIntegral_sub (ha.const_mul _) (hb.const_mul _) ht₀.1 ht,
      T.deltaIntegral_const_mul, T.deltaIntegral_const_mul]
  have d₁ := fun t (ht : t ∈ T.kappa) ↦ (h₁.1.1 t ht).hasDeltaDerivAt
  have d₂ := fun t (ht : t ∈ T.kappa) ↦ (h₂.1.1 t ht).hasDeltaDerivAt
  have dd₁ := fun t (ht : t ∈ kappa2 T) ↦ (h₁.1.2 t ht).hasDeltaDerivAt
  have dd₂ := fun t (ht : t ∈ kappa2 T) ↦ (h₂.1.2 t ht).hasDeltaDerivAt
  have hz' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt z (α₀ * T.deltaDeriv y₁ t +
      β₀ * T.deltaDeriv y₂ t + (T.deltaDeriv y₂ t * A t - T.deltaDeriv y₁ t * B t)) t := by
    intro t ht
    have h := ((d₁ t ht).const_mul α₀).add ((d₂ t ht).const_mul β₀) |>.add
      (((d₂ t ht).mul (hA t ht.1) ht.1).sub ((d₁ t ht).mul (hB t ht.1) ht.1))
    convert h using 1
    simp only [hadef, hbdef]
    ring
  have hz : IsSolution T p q g z := by
    refine isSolution_of_hasDeltaDerivAt hz'
      (y'' := fun t ↦ α₀ * T.deltaDeriv (T.deltaDeriv y₁) t +
        β₀ * T.deltaDeriv (T.deltaDeriv y₂) t +
        ((T.deltaDeriv (T.deltaDeriv y₂) t * A t + T.deltaDeriv y₂ (T.σ t) * a t) -
          (T.deltaDeriv (T.deltaDeriv y₁) t * B t + T.deltaDeriv y₁ (T.σ t) * b t)))
      (fun t ht ↦ ((dd₁ t ht).const_mul α₀).add ((dd₂ t ht).const_mul β₀) |>.add
        (((dd₂ t ht).mul (hA t ht.1.1) ht.1.1).sub ((dd₁ t ht).mul (hB t ht.1.1) ht.1.1)))
      fun t ht ↦ ?_
    have hL1 := h₁.2 t ht
    have hL2 := h₂.2 t ht
    simp only [L2, Pi.zero_apply] at hL1 hL2
    have hinv := mul_inv_cancel₀ (hW (T.σ t) ht.2)
    have hWdef : W (T.σ t) = y₁ (T.σ t) * T.deltaDeriv y₂ (T.σ t) -
        T.deltaDeriv y₁ (T.σ t) * y₂ (T.σ t) := rfl
    simp only [hadef, hbdef, hzdef, div_eq_mul_inv]
    linear_combination α₀ * hL1 + β₀ * hL2 + A t * hL2 - B t * hL1 + g t * hinv -
      (W (T.σ t))⁻¹ * g t * hWdef
  have hW0 := hW t₀ ht₀
  have hA0 : A t₀ = 0 := T.deltaIntegral_self (f := a) t₀
  have hB0 : B t₀ = 0 := T.deltaIntegral_self (f := b) t₀
  refine ⟨hz.congr hyz, ?_, ?_⟩
  · rw [← hyz t₀ ht₀.1]
    simp only [hzdef, hA0, hB0, α₀, β₀]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, mul_zero, mul_zero, sub_zero,
      add_zero, div_eq_iff hW0]
    simp only [wronskian]
    ring
  · rw [deltaDeriv_congr (hz.1.1 t₀ ht₀) ht₀ (fun s hs ↦ (hyz s hs).symm),
      (hz' t₀ ht₀).deltaDeriv_eq ht₀, hA0, hB0]
    simp only [α₀, β₀]
    rw [mul_zero, mul_zero, sub_zero, add_zero, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, div_eq_iff hW0]
    simp only [wronskian]
    ring

end TimeScale.SecondOrder
