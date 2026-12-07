/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Higher.Examples
public import TimeScales.Systems.Asymptotic.DichotomyExamples

/-!
# Abel's formula on `ℝ` and `ℤ` (Bohner & Peterson, §5.5, Exercise 5.112)

Corollary 5.110 (`TimeScale.Systems.abel`) specialized to `T = ℝ` and `T = ℤ`, with the first order equation
for the Wronskian solved explicitly.

## Main statements

* `TimeScale.Systems.abel_reals`: on `ℝ`, `W' = -p₁ W` and `W(t) = exp(-∫_{t₀}^t p₁) W(t₀)`.
* `TimeScale.Systems.abel_integers`: on `ℤ`, `W(t + 1) = (1 + ∑_{i=1}^n (-1)^i p_i(t)) W(t)`.
* `TimeScale.Systems.abel_integers_prod`: on `ℤ`,
  `W(t₀ + k) = ∏_{l<k} (1 + ∑_{i=1}^n (-1)^i p_i(t₀ + l)) W(t₀)`.

Here `p₁ = a_n` for an equation of order `n + 1` (coefficients are indexed by derivative order).
-/

@[expose] public section
open Set Filter Topology

namespace TimeScale.Systems

open TimeScale

variable {n : ℕ}

theorem bRec_zero_left {𝕂 : Type*} [RCLike 𝕂] (a : ℕ → 𝕂) (n : ℕ) : bRec 0 a n = a n := by
  cases n <;> simp [bRec]

/-- **Exercise 5.112** (`T = ℝ`). For `n + 1` solutions of a regressive equation (5.85) on `ℝ`,
`W' = -p₁ W` and `W(t) = exp(-∫_{t₀}^t p₁(τ) dτ) W(t₀)`. -/
theorem abel_reals {a : ℕ → ℝ → ℂ} (ha : ∀ j, reals.IsRdContinuous (a j))
    (hreg : IsHRegressive reals (n + 1) a) {Y : Fin (n + 1) → ℕ → ℝ → ℂ}
    (hY : ∀ j, IsHSolution reals (n + 1) a (Y j)) (t₀ t : ℝ) :
    HasDerivAt (wronskian (n + 1) Y) (-a n t * wronskian (n + 1) Y t) t ∧
      wronskian (n + 1) Y t =
        Complex.exp (-∫ τ in t₀..t, a n τ) * wronskian (n + 1) Y t₀ := by
  obtain ⟨hd, hW⟩ := abel ha hreg hY (mem_reals t₀)
  refine ⟨?_, ?_⟩
  · have := hd t (by rw [kappa_reals]; trivial)
    rw [hasDeltaDerivAt_reals_iff, mu_reals, bRec_zero_left] at this
    exact this
  · rw [hW t (mem_reals t), sExp_eq_deltaExp (hreg.isRegressive_neg_bRec ha) (mem_reals _)
      (mem_reals _), deltaExp, reals_deltaIntegral_eq_intervalIntegral,
      ← intervalIntegral.integral_neg]
    congr 3
    funext τ
    rw [mu_reals, cylinder_zero, bRec_zero_left]

variable {𝕂 : Type*} [RCLike 𝕂]

/-- **Exercise 5.112** (`T = ℤ`). For `n + 1` solutions of a regressive equation (5.85) on `ℤ`,
`W(t + 1) = (1 + ∑_{i=1}^{n+1} (-1)^i p_i(t)) W(t)`. -/
theorem abel_integers {a : ℕ → ℝ → 𝕂} (ha : ∀ j, integers.IsRdContinuous (a j))
    (hreg : IsHRegressive integers (n + 1) a) {Y : Fin (n + 1) → ℕ → ℝ → 𝕂}
    (hY : ∀ j, IsHSolution integers (n + 1) a (Y j)) (m : ℤ) :
    wronskian (n + 1) Y ((m : ℝ) + 1) =
      regSum (n + 1) 1 (fun j ↦ a j m) * wronskian (n + 1) Y m := by
  have hm := intCast_mem_integers m
  have hd := (abel ha hreg hY hm).1 m (by rw [kappa_integers]; exact hm)
  have := hd.apply_sigma hm
  rw [sigma_integers, mu_integers] at this
  rw [this, regSum_eq_bRec]
  simp only [one_smul]
  ring

/-- **Exercise 5.112** (`T = ℤ`), solved:
`W(t₀ + k) = ∏_{l<k} (1 + ∑_{i=1}^{n+1} (-1)^i p_i(t₀ + l)) W(t₀)`. -/
theorem abel_integers_prod {a : ℕ → ℝ → 𝕂} (ha : ∀ j, integers.IsRdContinuous (a j))
    (hreg : IsHRegressive integers (n + 1) a) {Y : Fin (n + 1) → ℕ → ℝ → 𝕂}
    (hY : ∀ j, IsHSolution integers (n + 1) a (Y j)) (m₀ : ℤ) (k : ℕ) :
    wronskian (n + 1) Y ((m₀ + k : ℤ) : ℝ) =
      (∏ i ∈ Finset.range k, regSum (n + 1) 1 (fun j ↦ a j ((m₀ + i : ℤ) : ℝ))) *
        wronskian (n + 1) Y m₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show ((m₀ + (k + 1 : ℕ) : ℤ) : ℝ) = ((m₀ + k : ℤ) : ℝ) + 1 by push_cast; ring,
      abel_integers ha hreg hY, ih, Finset.prod_range_succ]
    ring

end TimeScale.Systems
