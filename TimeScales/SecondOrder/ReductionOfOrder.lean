/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SecondOrder.HyperTrig

/-!
# Reduction of order (Bohner & Peterson, §3.3)

The case of a double characteristic root, `α² - 4β = 0`, of (3.8). Then `λ₁ = λ₂ = p = -α/2` and
(3.8) is (3.15) `y^ΔΔ - 2p y^Δ + p² y = 0`.

## Main statements

* `TimeScale.SecondOrder.fundamental_reductionOfOrder` (Theorem 3.34, Exercise 3.35).
* `TimeScale.SecondOrder.reals_reductionOfOrder` (Example 3.37),
  `TimeScale.SecondOrder.integers_reductionOfOrder`
  (Example 3.38).

## Formalization note

The printed Wronskian in Theorem 3.34 reads `e_{μα²/4}(·, t₀)`. By Abel's theorem
(Theorem 3.10) the Wronskian is `e_{μβ-α}(·, t₀) = e_{μα²/4-α}(·, t₀)`; on `T = ℝ` the two
functions are `1` and `e^{-α(t-t₀)}`. We state the Abel form.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SecondOrder

open TimeScale

variable {T : TimeScale}

/-- **Theorem 3.34** (Exercise 3.35). Suppose `α² - 4β = 0` and `p = -α/2` is regressive. Then
`e_p(·, t₀)` and `e_p(·, t₀) ∫_{t₀}^· 1/(1 + pμ(τ)) Δτ` form a fundamental system of (3.8)
with Wronskian `e_{μβ-α}(·, t₀)`, and the IVP (3.11) is solved by
`e_p(t, t₀) [y₀ + (y₀' - p y₀) ∫_{t₀}^t 1/(1 + pμ(τ)) Δτ]`. -/
theorem fundamental_reductionOfOrder {α β : ℂ} (hd : α ^ 2 - 4 * β = 0)
    (hp : T.IsRegressive (fun _ ↦ -α / 2)) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) (y₀ y₀' : ℂ) :
    let p : ℂ := -α / 2
    let I : ℝ → ℂ := fun t ↦ T.deltaIntegral (fun τ ↦ 1 / (1 + p * (T.μ τ : ℂ))) t₀ t
    let y₁ : ℝ → ℂ := fun t ↦ T.deltaExp (fun _ ↦ p) t t₀
    let y₂ : ℝ → ℂ := fun t ↦ T.deltaExp (fun _ ↦ p) t t₀ * I t
    let y : ℝ → ℂ := fun t ↦ T.deltaExp (fun _ ↦ p) t t₀ * (y₀ + (y₀' - p * y₀) * I t)
    IsFundamentalSystem T (fun _ ↦ α) (fun _ ↦ β) y₁ y₂ ∧
      (∀ t ∈ T.kappa,
        wronskian T y₁ y₂ t = T.deltaExp (fun s ↦ (T.μ s : ℂ) * β - α) t t₀) ∧
      IsSolution T (fun _ ↦ α) (fun _ ↦ β) 0 y ∧ y t₀ = y₀ ∧ T.deltaDeriv y t₀ = y₀' := by
  intro p I y₁ y₂ y
  have hβ : β = p ^ 2 := by simp only [p]; linear_combination (-1 / 4 : ℂ) * hd
  have hα : α = -2 * p := by simp only [p]; ring
  have hD : ∀ u ∈ T, 1 + p * (T.μ u : ℂ) ≠ 0 := fun u hu ↦ by
    have h := hp.one_add_mu_smul_ne_zero hu
    rw [Complex.real_smul, mul_comm] at h
    exact h
  have hrd : T.IsRdContinuous (fun τ ↦ 1 / (1 + p * (T.μ τ : ℂ))) :=
    (isRdContinuous_div_one_add_mu (isRdContinuous_const T (1 : ℂ))
      (isRdContinuous_const T p)).congr fun t _ ↦ by ring
  have dI : ∀ t ∈ T, T.HasDeltaDerivAt I (1 / (1 + p * (T.μ t : ℂ))) t := fun t ht ↦
    T.hasDeltaDerivAt_deltaIntegral hrd ht₀.1 ht
  have dE : ∀ t ∈ T, T.HasDeltaDerivAt y₁ (p * y₁ t) t := fun t ht ↦
    T.hasDeltaDerivAt_deltaExp hp ht₀.1 ht
  have d2 : ∀ t ∈ T, T.HasDeltaDerivAt y₂ (p * y₂ t + y₁ t) t := fun t ht ↦ by
    have h := (dE t ht).mul (dI t ht) ht
    have hσ : y₁ (T.σ t) = (1 + (T.μ t : ℂ) * p) * y₁ t := by
      have := T.deltaExp_sigma hp ht ht₀.1
      rw [Complex.real_smul] at this
      exact this
    have hinv := mul_inv_cancel₀ (hD t ht)
    convert h using 1
    rw [hσ]
    change p * (y₁ t * I t) + y₁ t = _
    linear_combination (-y₁ t) * hinv
  have hs₁ : IsSolution T (fun _ ↦ α) (fun _ ↦ β) 0 y₁ :=
    isSolution_deltaExp_const hp (by linear_combination p * hα + hβ) ht₀.1
  have hs₂ : IsSolution T (fun _ ↦ α) (fun _ ↦ β) 0 y₂ := by
    refine isSolution_of_hasDeltaDerivAt (y' := fun t ↦ p * y₂ t + y₁ t)
      (y'' := fun t ↦ p * (p * y₂ t + y₁ t) + p * y₁ t) (fun t ht ↦ d2 t ht.1)
      (fun t ht ↦ ((d2 t ht.1.1).const_mul p).add (dE t ht.1.1)) fun t _ ↦ ?_
    simp only [Pi.zero_apply]
    linear_combination (p * y₂ t + y₁ t) * hα + y₂ t * hβ
  have hW : ∀ t ∈ T.kappa,
      wronskian T y₁ y₂ t = T.deltaExp (fun s ↦ (T.μ s : ℂ) * β - α) t t₀ := fun t ht ↦ by
    rw [wronskian, (dE t ht.1).deltaDeriv_eq ht, (d2 t ht.1).deltaDeriv_eq ht,
      ← deltaExp_congr (p := T.circlePlus (fun _ ↦ p) (fun _ ↦ p)) (fun s _ ↦ by
        simp only [circlePlus, Complex.real_smul]
        linear_combination hα - (T.μ s : ℂ) * hβ),
      T.deltaExp_circlePlus hp hp ht.1 ht₀.1]
    simp only [y₂]
    ring
  set c := y₀' - p * y₀ with hc
  have hy : ∀ s ∈ T, y₀ * y₁ s + c * y₂ s = y s := fun s _ ↦ by
    simp only [y, y₁, y₂]
    ring
  have hI0 : I t₀ = 0 := T.deltaIntegral_self (f := fun τ ↦ 1 / (1 + p * (T.μ τ : ℂ))) t₀
  have hE0 : y₁ t₀ = 1 := T.deltaExp_self _ _
  refine ⟨⟨hs₁, hs₂, fun t ht ↦ by rw [hW t ht]; exact T.deltaExp_ne_zero _ _ _⟩, hW,
    (hs₁.linear_comb hs₂ y₀ c).congr hy, ?_, ?_⟩
  · simp only [y]
    rw [hI0, T.deltaExp_self]
    ring
  · have h := (((dE t₀ ht₀.1).const_mul y₀).add ((d2 t₀ ht₀.1).const_mul c)).congr ht₀.1 hy
    rw [h.deltaDeriv_eq ht₀, hE0]
    simp only [y₂]
    rw [hI0, hc]
    ring

/-- **Example 3.37.** On `T = ℝ`, `y(t) = t e^{pt}` solves `y'' - 2p y' + p² y = 0`. -/
theorem reals_reductionOfOrder (p : ℂ) :
    IsSolution reals (fun _ ↦ -2 * p) (fun _ ↦ p ^ 2) 0
      (fun t ↦ (t : ℂ) * Complex.exp (p * t)) := by
  have hE : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (p * t)) (p * Complex.exp (p * t)) t :=
    fun t ↦ by
      have := (((hasDerivAt_id t).ofReal_comp).const_mul p).cexp
      simp only [id, Complex.ofReal_one, mul_one] at this
      convert this using 1
      ring
  have hX : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := fun t ↦ by
    simpa using (hasDerivAt_id t).ofReal_comp
  have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.exp (p * t))
      (Complex.exp (p * t) + p * ((t : ℂ) * Complex.exp (p * t))) t := fun t ↦ by
    convert (hX t).mul (hE t) using 1
    ring
  have d2 : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ ↦ Complex.exp (p * t) + p * ((t : ℂ) * Complex.exp (p * t)))
      (p * Complex.exp (p * t) +
        p * (Complex.exp (p * t) + p * ((t : ℂ) * Complex.exp (p * t)))) t := fun t ↦
    (hE t).add ((d1 t).const_mul p)
  refine isSolution_of_hasDeltaDerivAt (fun t _ ↦ hasDeltaDerivAt_reals_iff.mpr (d1 t))
    (fun t _ ↦ hasDeltaDerivAt_reals_iff.mpr (d2 t)) fun t _ ↦ ?_
  simp only [Pi.zero_apply]
  ring

/-- **Example 3.38.** On `T = ℤ`, `y(t) = t (1 + p)^t` solves (3.20)
`Δ²y - 2p Δy + p² y = 0`. -/
theorem integers_reductionOfOrder {p : ℂ} (hp : 1 + p ≠ 0) :
    IsSolution integers (fun _ ↦ -2 * p) (fun _ ↦ p ^ 2) 0
      (fun t ↦ (t : ℂ) * (1 + p) ^ ⌊t⌋) := by
  set y : ℝ → ℂ := fun t ↦ (t : ℂ) * (1 + p) ^ ⌊t⌋ with hy
  have hmem : ∀ t ∈ integers, ∃ n : ℤ, t = n := fun t ht ↦ by
    obtain ⟨n, rfl⟩ := ht
    exact ⟨n, rfl⟩
  have hd : ∀ (f : ℝ → ℂ) t, t ∈ integers →
      integers.HasDeltaDerivAt f (f (t + 1) - f t) t := fun f t ht ↦ by
    obtain ⟨n, rfl⟩ := hmem t ht
    exact hasDeltaDerivAt_integers f n
  refine isSolution_of_hasDeltaDerivAt (y' := fun t ↦ y (t + 1) - y t)
    (y'' := fun t ↦ (y (t + 1 + 1) - y (t + 1)) - (y (t + 1) - y t))
    (fun t ht ↦ hd y t ht.1) (fun t ht ↦ hd _ t ht.1.1) fun t ht ↦ ?_
  obtain ⟨n, rfl⟩ := hmem t ht.1.1
  have h1 : ⌊(n : ℝ) + 1⌋ = n + 1 := by rw [Int.floor_add_one, Int.floor_intCast]
  have h2 : ⌊(n : ℝ) + 1 + 1⌋ = n + 1 + 1 := by
    rw [Int.floor_add_one, Int.floor_add_one, Int.floor_intCast]
  simp only [hy, Pi.zero_apply, h1, h2, Int.floor_intCast, zpow_add₀ hp, zpow_one]
  push_cast
  ring

end TimeScale.SecondOrder
