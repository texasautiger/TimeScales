/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SecondOrder.Uniqueness

/-!
# Wronskians and Abel's theorem (Bohner & Peterson, §3.1)

## Main definitions

* `TimeScale.SecondOrder.wronskian T y₁ y₂`: `W(y₁, y₂) = y₁ y₂^Δ - y₁^Δ y₂` (Definition 3.5).
* `TimeScale.SecondOrder.IsFundamentalSystem T p q y₁ y₂` (Definition 3.5).
* `TimeScale.SecondOrder.IsSolutionSigma T p q y`: `y` solves `x^ΔΔ + p x^{Δσ} + q x^σ = 0`,
  equation (3.6).
* `TimeScale.SecondOrder.IsRegressiveSigmaEq T p q` (Definition 3.11).

## Main statements

* `TimeScale.SecondOrder.wronskian_eq_div_mu` (Example 3.6),
  `TimeScale.SecondOrder.IsFundamentalSystem.general_solution`
  and `TimeScale.SecondOrder.IsFundamentalSystem.ivp_solution` (Theorem 3.7, Exercise 3.8),
  `TimeScale.SecondOrder.wronskian_eq_sigma`, `TimeScale.SecondOrder.hasDeltaDerivAt_wronskian`,
  `TimeScale.SecondOrder.hasDeltaDerivAt_wronskian_of_isSolution` (Lemma 3.9),
  `TimeScale.SecondOrder.abel` (Theorem 3.10), `TimeScale.SecondOrder.isSolutionSigma_iff` (Theorem
  3.12),
  `TimeScale.SecondOrder.abel_sigma` (Theorem 3.13), `TimeScale.SecondOrder.wronskian_const`
  (Corollary 3.14).
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SecondOrder

open TimeScale

variable (T : TimeScale)

/-- **Definition 3.5.** The Wronskian `W(y₁, y₂)(t) = y₁(t) y₂^Δ(t) - y₁^Δ(t) y₂(t)`. -/
noncomputable def wronskian (y₁ y₂ : ℝ → ℂ) (t : ℝ) : ℂ :=
  y₁ t * T.deltaDeriv y₂ t - T.deltaDeriv y₁ t * y₂ t

/-- **Definition 3.5.** Two solutions of `L₂ y = 0` form a *fundamental system* if their
Wronskian does not vanish on `T^κ`. -/
def IsFundamentalSystem (p q y₁ y₂ : ℝ → ℂ) : Prop :=
  IsSolution T p q 0 y₁ ∧ IsSolution T p q 0 y₂ ∧ ∀ t ∈ T.kappa, wronskian T y₁ y₂ t ≠ 0

/-- The adjoint-form equation (3.6): `x^ΔΔ + p(t) x^{Δσ} + q(t) x^σ = 0` on `T^{κ²}`. -/
def IsSolutionSigma (p q x : ℝ → ℂ) : Prop :=
  IsTwiceDeltaDiff T x ∧ ∀ t ∈ kappa2 T,
    T.deltaDeriv (T.deltaDeriv x) t + p t * T.deltaDeriv x (T.σ t) + q t * x (T.σ t) = 0

/-- **Definition 3.11.** Equation (3.6) is regressive if `p ∈ ℛ` and `q ∈ C_rd`. -/
structure IsRegressiveSigmaEq (p q : ℝ → ℂ) : Prop where
  regressive_p : T.IsRegressive p
  rdContinuous_q : T.IsRdContinuous q

variable {T}

/-- **Example 3.6.** Where `μ(t) ≠ 0`,
`W(y₁, y₂)(t) = (y₁(t) y₂(σ(t)) - y₁(σ(t)) y₂(t)) / μ(t)`. -/
theorem wronskian_eq_div_mu {y₁ y₂ : ℝ → ℂ} {t : ℝ} (ht : t ∈ T)
    (h₁ : T.DeltaDifferentiableAt y₁ t) (h₂ : T.DeltaDifferentiableAt y₂ t) (hμ : T.μ t ≠ 0) :
    wronskian T y₁ y₂ t = (y₁ t * y₂ (T.σ t) - y₁ (T.σ t) * y₂ t) / (T.μ t : ℂ) := by
  have e1 := h₁.hasDeltaDerivAt.apply_sigma ht
  have e2 := h₂.hasDeltaDerivAt.apply_sigma ht
  have hμ' : (T.μ t : ℂ) ≠ 0 := by exact_mod_cast hμ
  rw [e1, e2, wronskian]
  simp only [Complex.real_smul]
  field_simp
  ring

/-- The graininess, as a complex-valued function, is rd-continuous. -/
theorem isRdContinuous_mu_complex : T.IsRdContinuous (fun t ↦ (T.μ t : ℂ)) :=
  T.isRdContinuous_mu.comp_continuous Complex.continuous_ofReal

/-- `f / (1 + μ r)` is rd-continuous when `f` and `r` are. -/
theorem isRdContinuous_div_one_add_mu {f r : ℝ → ℂ} (hf : T.IsRdContinuous f)
    (hr : T.IsRdContinuous r) :
    T.IsRdContinuous (fun t ↦ f t / (1 + (T.μ t : ℂ) * r t)) := by
  have hden : T.IsRdContinuous (fun t ↦ (1 : ℂ) + T.μ t • r t) :=
    (isRdContinuous_const T 1).add (T.isRdContinuous_mu.smul hr)
  have h := hf.div hden ?_ ?_
  · simpa only [Complex.real_smul] using h
  · intro t _ hσ
    rw [(T.mu_eq_zero_iff t).mpr hσ]
    simp
  · intro t hld l hl
    have : (𝓝[(T : Set ℝ) ∩ Iio t] t).NeBot :=
      (T.isLeftDense_iff_nhdsWithin_Iio_neBot hld.mem).mp hld
    rw [tendsto_nhds_unique hl (hr.tendsto_one_add_mu_smul_left hld)]
    exact one_ne_zero

/-- A function with zero `Δ`-derivative on `T^{κ²}` is constant on `T^{κ²}`. -/
theorem eq_of_hasDeltaDerivAt_zero_kappa2 {Z : ℝ → ℂ}
    (h : ∀ s ∈ kappa2 T, T.HasDeltaDerivAt Z 0 s) {a b : ℝ} (ha : a ∈ kappa2 T)
    (hb : b ∈ kappa2 T) : Z a = Z b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hab)).symm
  have hn : ‖Z b - Z a‖ ≤ 0 * (b - a) :=
    T.norm_sub_le_of_hasDeltaDerivAt ha.1.1 hb.1.1 hab
      (fun s hs _ hsb ↦ ⟨0, h s (mem_kappa2_of_le hs hb hsb.le), by simp⟩)
      (fun _ ↦ (h b hb).continuousWithinAt hb.1.1)
  rw [zero_mul] at hn
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hn)).symm

/-- Uniqueness for `W^Δ = r W` on `T^{κ²}`: `W(t) = e_r(t, t₀) W(t₀)` for `t, t₀ ∈ T^{κ²}`. -/
theorem eq_deltaExp_mul_of_kappa2 {r W : ℝ → ℂ} (hr : T.IsRegressive r)
    (hW : ∀ s ∈ kappa2 T, T.HasDeltaDerivAt W (r s * W s) s) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ kappa2 T) (ht : t ∈ kappa2 T) :
    W t = T.deltaExp r t t₀ * W t₀ := by
  have hzero : ∀ s ∈ kappa2 T, T.HasDeltaDerivAt (fun u ↦ W u / T.deltaExp r u t₀) 0 s := by
    intro s hs
    have hq := (hW s hs).div (T.hasDeltaDerivAt_deltaExp hr ht₀.1.1 hs.1.1) hs.1.1
      (T.deltaExp_ne_zero r s t₀) (T.deltaExp_ne_zero r (T.σ s) t₀)
    have hnum : (r s * W s * T.deltaExp r s t₀ - W s * (r s * T.deltaExp r s t₀)) /
        (T.deltaExp r s t₀ * T.deltaExp r (T.σ s) t₀) = 0 := by
      ring
    rwa [hnum] at hq
  have h := eq_of_hasDeltaDerivAt_zero_kappa2 hzero ht ht₀
  simp only [deltaExp_self, div_one] at h
  rw [← h]
  field_simp [T.deltaExp_ne_zero r t t₀]

/-- If `T^{κ²}` is empty, `T^κ` has at most one point. -/
theorem eq_of_kappa2_empty (hk : ∀ t, t ∉ kappa2 T) {t s : ℝ} (ht : t ∈ T.kappa)
    (hs : s ∈ T.kappa) : t = s := by
  have key : ∀ {a b : ℝ}, a ∈ T.kappa → b ∈ T.kappa → ¬ a < b := by
    intro a b ha hb hab
    have hσk : T.σ a ∉ T.kappa := fun h ↦ hk a ⟨ha, h⟩
    have h1 := T.sigma_le_of_lt hb.1 hab
    have h2 := (isGreatest_of_not_mem_kappa (T.sigma_mem ha.1) hσk).2 hb.1
    exact hσk (le_antisymm h1 h2 ▸ hb)
  exact le_antisymm (not_lt.mp (key hs ht)) (not_lt.mp (key ht hs))

/-- **Theorem 3.7** (last statement, Exercise 3.8): the solution of the IVP (3.3)
`L₂ y = 0`, `y(t₀) = y₀`, `y^Δ(t₀) = y₀'` in terms of a fundamental system. -/
theorem IsFundamentalSystem.ivp_solution {p q y₁ y₂ : ℝ → ℂ}
    (hfs : IsFundamentalSystem T p q y₁ y₂) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) (y₀ y₀' : ℂ) :
    let y : ℝ → ℂ := fun t ↦
      (T.deltaDeriv y₂ t₀ * y₀ - y₂ t₀ * y₀') / wronskian T y₁ y₂ t₀ * y₁ t +
        (y₁ t₀ * y₀' - T.deltaDeriv y₁ t₀ * y₀) / wronskian T y₁ y₂ t₀ * y₂ t
    IsSolution T p q 0 y ∧ y t₀ = y₀ ∧ T.deltaDeriv y t₀ = y₀' := by
  intro y
  obtain ⟨h₁, h₂, hW⟩ := hfs
  have hW0 := hW t₀ ht₀
  refine ⟨h₁.linear_comb h₂ _ _, ?_, ?_⟩
  · simp only [y]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hW0, wronskian]
    ring
  · simp only [y]
    rw [deltaDeriv_linear_comb h₁.1 h₂.1 _ _ ht₀, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, div_eq_iff hW0, wronskian]
    ring

/-- **Theorem 3.7.** If `y₁, y₂` form a fundamental system, every solution of `L₂ y = 0` is a
linear combination of them on `T^κ`. -/
theorem IsFundamentalSystem.general_solution {p q y₁ y₂ y : ℝ → ℂ}
    (hreg : IsRegressiveEq T p q 0) (hfs : IsFundamentalSystem T p q y₁ y₂)
    (hy : IsSolution T p q 0 y) : ∃ α β : ℂ, ∀ t ∈ T.kappa, y t = α * y₁ t + β * y₂ t := by
  by_cases hk : ∃ t₀, t₀ ∈ kappa2 T
  · obtain ⟨t₀, ht₀⟩ := hk
    obtain ⟨hz, hz0, hz1⟩ := hfs.ivp_solution ht₀.1 (y t₀) (T.deltaDeriv y t₀)
    exact ⟨_, _, fun t ht ↦ IsSolution.eq_of_initial hreg hy hz ht₀ hz0.symm hz1.symm t ht⟩
  · push Not at hk
    rcases (T.kappa).eq_empty_or_nonempty with he | ⟨t₀, ht₀⟩
    · exact ⟨0, 0, fun t ht ↦ by simp [he] at ht⟩
    · obtain ⟨_, hz0, _⟩ := hfs.ivp_solution ht₀ (y t₀) 0
      refine ⟨(T.deltaDeriv y₂ t₀ * y t₀ - y₂ t₀ * 0) / wronskian T y₁ y₂ t₀,
        (y₁ t₀ * 0 - T.deltaDeriv y₁ t₀ * y t₀) / wronskian T y₁ y₂ t₀, fun t ht ↦ ?_⟩
      obtain rfl := eq_of_kappa2_empty hk ht ht₀
      exact hz0.symm

/-- **Lemma 3.9 (i).** `W(y₁, y₂) = y₁^σ y₂^Δ - y₁^Δ y₂^σ`. -/
theorem wronskian_eq_sigma {y₁ y₂ : ℝ → ℂ} {t : ℝ} (ht : t ∈ T)
    (h₁ : T.DeltaDifferentiableAt y₁ t) (h₂ : T.DeltaDifferentiableAt y₂ t) :
    wronskian T y₁ y₂ t =
      y₁ (T.σ t) * T.deltaDeriv y₂ t - T.deltaDeriv y₁ t * y₂ (T.σ t) := by
  rw [h₁.hasDeltaDerivAt.apply_sigma ht, h₂.hasDeltaDerivAt.apply_sigma ht, wronskian]
  simp only [Complex.real_smul]
  ring

/-- **Lemma 3.9 (ii).** `W^Δ = y₁^σ y₂^ΔΔ - y₁^ΔΔ y₂^σ` on `T^{κ²}`. -/
theorem hasDeltaDerivAt_wronskian {y₁ y₂ : ℝ → ℂ} (h₁ : IsTwiceDeltaDiff T y₁)
    (h₂ : IsTwiceDeltaDiff T y₂) {t : ℝ} (ht : t ∈ kappa2 T) :
    T.HasDeltaDerivAt (wronskian T y₁ y₂)
      (y₁ (T.σ t) * T.deltaDeriv (T.deltaDeriv y₂) t -
        T.deltaDeriv (T.deltaDeriv y₁) t * y₂ (T.σ t)) t := by
  have htT : t ∈ T := ht.1.1
  have d1 := (h₁.1 t ht.1).hasDeltaDerivAt
  have d2 := (h₂.1 t ht.1).hasDeltaDerivAt
  have dd1 := (h₁.2 t ht).hasDeltaDerivAt
  have dd2 := (h₂.2 t ht).hasDeltaDerivAt
  have hW := (d1.mul dd2 htT).sub (dd1.mul d2 htT)
  have hdef : wronskian T y₁ y₂ =
      fun s ↦ y₁ s * T.deltaDeriv y₂ s - T.deltaDeriv y₁ s * y₂ s := rfl
  rw [hdef]
  convert hW using 1
  rw [dd1.apply_sigma htT, d2.apply_sigma htT]
  simp only [Complex.real_smul]
  ring

/-- **Lemma 3.9 (iii).** If `y₁, y₂` solve `L₂ y = 0`, then `W^Δ = (-p + μ q) W` on `T^{κ²}`. -/
theorem hasDeltaDerivAt_wronskian_of_isSolution {p q y₁ y₂ : ℝ → ℂ}
    (h₁ : IsSolution T p q 0 y₁) (h₂ : IsSolution T p q 0 y₂) {t : ℝ} (ht : t ∈ kappa2 T) :
    T.HasDeltaDerivAt (wronskian T y₁ y₂)
      ((-p t + (T.μ t : ℂ) * q t) * wronskian T y₁ y₂ t) t := by
  have htT : t ∈ T := ht.1.1
  have hL1 := h₁.2 t ht
  have hL2 := h₂.2 t ht
  simp only [L2, Pi.zero_apply] at hL1 hL2
  convert hasDeltaDerivAt_wronskian h₁.1 h₂.1 ht using 1
  rw [(h₁.1.1 t ht.1).hasDeltaDerivAt.apply_sigma htT,
    (h₂.1.1 t ht.1).hasDeltaDerivAt.apply_sigma htT, wronskian]
  simp only [Complex.real_smul]
  linear_combination (y₂ t + (T.μ t : ℂ) * T.deltaDeriv y₂ t) * hL1 -
    (y₁ t + (T.μ t : ℂ) * T.deltaDeriv y₁ t) * hL2

/-- **Theorem 3.10 (Abel's Theorem).** For two solutions of a regressive equation
`L₂ y = 0`, `W(t) = e_{-p+μq}(t, t₀) W(t₀)` (for `t, t₀ ∈ T^{κ²}`). -/
theorem abel {p q y₁ y₂ : ℝ → ℂ} (hreg : IsRegressiveEq T p q 0)
    (h₁ : IsSolution T p q 0 y₁) (h₂ : IsSolution T p q 0 y₂) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ kappa2 T) (ht : t ∈ kappa2 T) :
    wronskian T y₁ y₂ t =
      T.deltaExp (fun s ↦ -p s + (T.μ s : ℂ) * q s) t t₀ * wronskian T y₁ y₂ t₀ := by
  have hr : T.IsRegressive (fun s ↦ -p s + (T.μ s : ℂ) * q s) :=
    ⟨hreg.rdContinuous_p.neg.add (isRdContinuous_mu_complex.mul hreg.rdContinuous_q),
      fun s hs ↦ by
        rw [Complex.real_smul]
        convert hreg.regressive s hs using 1
        ring⟩
  exact eq_deltaExp_mul_of_kappa2 hr (fun s hs ↦ hasDeltaDerivAt_wronskian_of_isSolution h₁ h₂ hs)
    ht₀ ht

/-- **Theorem 3.12** (first half). If (3.6) is regressive, it is equivalent to the regressive
equation `L₂ y = 0` with `p₁ = (p + μ q)/(1 + μ p)` and `q₁ = q/(1 + μ p)`. -/
theorem isSolutionSigma_iff {p q x : ℝ → ℂ} (hreg : IsRegressiveSigmaEq T p q) :
    let p₁ : ℝ → ℂ := fun t ↦ (p t + (T.μ t : ℂ) * q t) / (1 + (T.μ t : ℂ) * p t)
    let q₁ : ℝ → ℂ := fun t ↦ q t / (1 + (T.μ t : ℂ) * p t)
    IsRegressiveEq T p₁ q₁ 0 ∧ (IsSolutionSigma T p q x ↔ IsSolution T p₁ q₁ 0 x) := by
  intro p₁ q₁
  have hden : ∀ t ∈ T, 1 + (T.μ t : ℂ) * p t ≠ 0 := fun t ht ↦ by
    simpa only [Complex.real_smul] using hreg.regressive_p.one_add_mu_smul_ne_zero ht
  have hp := hreg.regressive_p.rdContinuous
  refine ⟨⟨isRdContinuous_div_one_add_mu (hp.add (isRdContinuous_mu_complex.mul
      hreg.rdContinuous_q)) hp, isRdContinuous_div_one_add_mu hreg.rdContinuous_q hp,
      isRdContinuous_const T (0 : ℂ), fun t ht h ↦ ?_⟩, ?_⟩
  · have hinv := mul_inv_cancel₀ (hden t ht.1)
    have key : (1 - (T.μ t : ℂ) * p₁ t + (T.μ t : ℂ) ^ 2 * q₁ t) * (1 + (T.μ t : ℂ) * p t) = 1 := by
      simp only [p₁, q₁, div_eq_mul_inv]
      linear_combination (-((T.μ t : ℂ) * p t)) * hinv
    rw [h, zero_mul] at key
    exact zero_ne_one key
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun t ht ↦ ?_⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun t ht ↦ ?_⟩⟩
  all_goals
    have hinv := mul_inv_cancel₀ (hden t ht.1.1)
    have e := h t ht
    have s1 := (hx.1 t ht.1).hasDeltaDerivAt.apply_sigma ht.1.1
    have s2 := (hx.2 t ht).hasDeltaDerivAt.apply_sigma ht.1.1
    simp only [Complex.real_smul] at s1 s2
    simp only [L2, Pi.zero_apply, p₁, q₁, div_eq_mul_inv] at e ⊢
  · linear_combination (1 + (T.μ t : ℂ) * p t)⁻¹ * e -
      (1 + (T.μ t : ℂ) * p t)⁻¹ * p t * s2 - (1 + (T.μ t : ℂ) * p t)⁻¹ * q t * s1 -
      T.deltaDeriv (T.deltaDeriv x) t * hinv
  · linear_combination (1 + (T.μ t : ℂ) * p t) * e + p t * s2 + q t * s1 -
      ((p t + (T.μ t : ℂ) * q t) * T.deltaDeriv x t + q t * x t) * hinv

/-- **Theorem 3.12** (second half). If `L₂ y = 0` is regressive, it is equivalent to the
regressive equation (3.7) of the form (3.6) with `p₂ = (p - μ q)/(1 - μ p + μ² q)` and
`q₂ = q/(1 - μ p + μ² q)`. -/
theorem isSolution_iff_isSolutionSigma {p q x : ℝ → ℂ} (hreg : IsRegressiveEq T p q 0) :
    let d : ℝ → ℂ := fun t ↦ 1 - (T.μ t : ℂ) * p t + (T.μ t : ℂ) ^ 2 * q t
    let p₂ : ℝ → ℂ := fun t ↦ (p t - (T.μ t : ℂ) * q t) / d t
    let q₂ : ℝ → ℂ := fun t ↦ q t / d t
    IsRegressiveSigmaEq T p₂ q₂ ∧ (IsSolution T p q 0 x ↔ IsSolutionSigma T p₂ q₂ x) := by
  intro d p₂ q₂
  have hden : ∀ t ∈ T.kappa, d t ≠ 0 := hreg.regressive
  have hr : T.IsRdContinuous (fun t ↦ -p t + (T.μ t : ℂ) * q t) :=
    hreg.rdContinuous_p.neg.add (isRdContinuous_mu_complex.mul hreg.rdContinuous_q)
  have hrd : ∀ {f : ℝ → ℂ}, T.IsRdContinuous f → T.IsRdContinuous (fun t ↦ f t / d t) :=
    fun hf ↦ (isRdContinuous_div_one_add_mu hf hr).congr fun t _ ↦ by
      simp only [d]
      congr 1
      ring
  refine ⟨⟨⟨hrd (hreg.rdContinuous_p.sub (isRdContinuous_mu_complex.mul hreg.rdContinuous_q)),
      fun t ht h ↦ ?_⟩, hrd hreg.rdContinuous_q⟩, ?_⟩
  · have hinv := mul_inv_cancel₀ (hden t ht)
    have key : (1 + T.μ t • p₂ t) * d t = 1 := by
      simp only [p₂, d, div_eq_mul_inv, Complex.real_smul] at hinv ⊢
      linear_combination ((T.μ t : ℂ) * (p t - (T.μ t : ℂ) * q t)) * hinv
    rw [h, zero_mul] at key
    exact zero_ne_one key
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun t ht ↦ ?_⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun t ht ↦ ?_⟩⟩
  all_goals
    have hinv := mul_inv_cancel₀ (hden t ht.1)
    have e := h t ht
    have s1 := (hx.1 t ht.1).hasDeltaDerivAt.apply_sigma ht.1.1
    have s2 := (hx.2 t ht).hasDeltaDerivAt.apply_sigma ht.1.1
    simp only [Complex.real_smul] at s1 s2
    simp only [L2, Pi.zero_apply, p₂, q₂, d, div_eq_mul_inv] at e hinv ⊢
  · linear_combination (1 - (T.μ t : ℂ) * p t + (T.μ t : ℂ) ^ 2 * q t)⁻¹ * e +
      (p t - (T.μ t : ℂ) * q t) * (1 - (T.μ t : ℂ) * p t + (T.μ t : ℂ) ^ 2 * q t)⁻¹ * s2 +
      q t * (1 - (T.μ t : ℂ) * p t + (T.μ t : ℂ) ^ 2 * q t)⁻¹ * s1 -
      T.deltaDeriv (T.deltaDeriv x) t * hinv
  · linear_combination (1 - (T.μ t : ℂ) * p t + (T.μ t : ℂ) ^ 2 * q t) * e -
      (1 - (T.μ t : ℂ) * p t + (T.μ t : ℂ) ^ 2 * q t) * ((p t - (T.μ t : ℂ) * q t) *
        (1 - (T.μ t : ℂ) * p t + (T.μ t : ℂ) ^ 2 * q t)⁻¹ * s2 +
        q t * (1 - (T.μ t : ℂ) * p t + (T.μ t : ℂ) ^ 2 * q t)⁻¹ * s1) -
      (((T.μ t : ℂ) * p t - (T.μ t : ℂ) ^ 2 * q t) * T.deltaDeriv (T.deltaDeriv x) t +
        p t * T.deltaDeriv x t + q t * x t) * hinv

/-- **Theorem 3.13 (Abel's Theorem for (3.6)).** `W(t) = W(t₀) e_{⊖p}(t, t₀)` on `T^{κ²}`. -/
theorem abel_sigma {p q x₁ x₂ : ℝ → ℂ} (hreg : IsRegressiveSigmaEq T p q)
    (h₁ : IsSolutionSigma T p q x₁) (h₂ : IsSolutionSigma T p q x₂) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ kappa2 T) (ht : t ∈ kappa2 T) :
    wronskian T x₁ x₂ t = wronskian T x₁ x₂ t₀ * T.deltaExp (T.circleMinus p) t t₀ := by
  obtain ⟨-, hiff⟩ := isSolutionSigma_iff (x := x₁) hreg
  obtain ⟨-, hiff₂⟩ := isSolutionSigma_iff (x := x₂) hreg
  have hW : ∀ s ∈ kappa2 T, T.HasDeltaDerivAt (wronskian T x₁ x₂)
      (T.circleMinus p s * wronskian T x₁ x₂ s) s := by
    intro s hs
    convert hasDeltaDerivAt_wronskian_of_isSolution (hiff.mp h₁) (hiff₂.mp h₂) hs using 2
    simp only [circleMinus, Complex.real_smul]
    ring
  rw [eq_deltaExp_mul_of_kappa2 hreg.regressive_p.circleMinus hW ht₀ ht, mul_comm]

/-- **Corollary 3.14.** If `q ∈ C_rd`, the Wronskian of two solutions of
`x^ΔΔ + q(t) x^σ = 0` is constant on `T^{κ²}`. -/
theorem wronskian_const {q x₁ x₂ : ℝ → ℂ} (hq : T.IsRdContinuous q)
    (h₁ : IsSolutionSigma T 0 q x₁) (h₂ : IsSolutionSigma T 0 q x₂) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ kappa2 T) (ht : t ∈ kappa2 T) :
    wronskian T x₁ x₂ t = wronskian T x₁ x₂ t₀ := by
  have h := abel_sigma ⟨isRegressive_zero T, hq⟩ h₁ h₂ ht₀ ht
  have h0 : T.circleMinus (0 : ℝ → ℂ) = 0 := by
    funext s
    simp [circleMinus]
  rw [h, h0, deltaExp_zero, mul_one]

end TimeScale.SecondOrder
