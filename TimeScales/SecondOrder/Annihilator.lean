/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SecondOrder.VariationOfParameters

/-!
# Annihilator method (Bohner & Peterson, §3.9)

`D` is the delta derivative operator and `Dⁿ f = f^{Δⁿ}`.

## Main definitions

* `TimeScale.SecondOrder.iterDeltaDeriv T n f`: `Dⁿ f`.
* `TimeScale.SecondOrder.CanBeAnnihilated T f` (Definition 3.77).

## Main statements

* `TimeScale.SecondOrder.annihilator_comm` (Exercise 3.79).
* `TimeScale.SecondOrder.annihilate_deltaExp` (Example 3.78 and Table 3.1, first rows).
* `TimeScale.SecondOrder.annihilate_sinΔ_cosΔ` (Table 3.1).
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SecondOrder

open TimeScale

variable (T : TimeScale)

/-- `Dⁿ f = f^{Δⁿ}`, the `n`-th iterated delta derivative. -/
noncomputable abbrev iterDeltaDeriv (n : ℕ) (f : ℝ → ℂ) : ℝ → ℂ :=
  TimeScale.iterDeltaDeriv T n f

/-- **Definition 3.77.** `f` *can be annihilated* if some operator
`aₙ Dⁿ + ⋯ + a₀ I`, with constants not all zero, sends `f` to `0` on `T^{κⁿ}`
(`TimeScale.kappaN T n`). -/
def CanBeAnnihilated (f : ℝ → ℂ) : Prop :=
  ∃ (n : ℕ) (a : Fin (n + 1) → ℂ), a ≠ 0 ∧
    ∀ t ∈ kappaN T n, ∑ i, a i * iterDeltaDeriv T i f t = 0

variable {T}

/-- **Exercise 3.79.** `(D - αI)(D - βI) = (D - βI)(D - αI)` on twice differentiable
functions. -/
theorem annihilator_comm {f : ℝ → ℂ} (hf : IsTwiceDeltaDiff T f) (α β : ℂ) {t : ℝ}
    (ht : t ∈ kappa2 T) :
    T.deltaDeriv (fun s ↦ T.deltaDeriv f s - β * f s) t - α * (T.deltaDeriv f t - β * f t) =
      T.deltaDeriv (fun s ↦ T.deltaDeriv f s - α * f s) t - β * (T.deltaDeriv f t - α * f t) := by
  have hd := fun γ : ℂ ↦ (((hf.2 t ht).hasDeltaDerivAt.sub
    ((hf.1 t ht.1).hasDeltaDerivAt.const_mul γ)).deltaDeriv_eq ht.1 :
    T.deltaDeriv (fun s ↦ T.deltaDeriv f s - γ * f s) t =
      T.deltaDeriv (T.deltaDeriv f) t - γ * T.deltaDeriv f t)
  rw [hd, hd]
  ring

/-- **Example 3.78 / Table 3.1.** `D - aI` annihilates `e_a(·, t₀)`. -/
theorem annihilate_deltaExp {a : ℂ} (ha : T.IsRegressive (fun _ ↦ a)) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    {t : ℝ} (ht : t ∈ T.kappa) :
    T.deltaDeriv (fun s ↦ T.deltaExp (fun _ ↦ a) s t₀) t -
      a * T.deltaExp (fun _ ↦ a) t t₀ = 0 := by
  rw [deltaDeriv_deltaExp_const ha ht₀ ht, sub_self]

/-- **Table 3.1.** `D² + a²I` annihilates `sin_a(·, t₀)` and `cos_a(·, t₀)` for `a > 0`. -/
theorem annihilate_sinΔ_cosΔ {a : ℝ} (ha : 0 < a) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {t : ℝ}
    (ht : t ∈ kappa2 T) :
    iterDeltaDeriv T 2 (fun s ↦ sinΔ T (fun _ ↦ (a : ℂ)) s t₀) t +
        (a : ℂ) ^ 2 * sinΔ T (fun _ ↦ (a : ℂ)) t t₀ = 0 ∧
      iterDeltaDeriv T 2 (fun s ↦ cosΔ T (fun _ ↦ (a : ℂ)) s t₀) t +
        (a : ℂ) ^ 2 * cosΔ T (fun _ ↦ (a : ℂ)) t t₀ = 0 := by
  have hp : T.IsRegressive (fun t ↦ (T.μ t : ℂ) * (fun _ ↦ (a : ℂ)) t ^ 2) :=
    ⟨isRdContinuous_mu_complex.mul (isRdContinuous_const T _), fun t _ ↦ by
      rw [Complex.real_smul]
      have h0 : (0 : ℝ) < 1 + T.μ t * (T.μ t * a ^ 2) := by
        have := T.mu_nonneg t
        positivity
      change (1 : ℂ) + (T.μ t : ℂ) * ((T.μ t : ℂ) * (a : ℂ) ^ 2) ≠ 0
      exact_mod_cast h0.ne'⟩
  have d := fun u (hu : u ∈ T) ↦ hasDeltaDerivAt_cosΔ (isRdContinuous_const T (a : ℂ)) hp ht₀ hu
  have hs2 : iterDeltaDeriv T 2 (fun s ↦ sinΔ T (fun _ ↦ (a : ℂ)) s t₀) t =
      (a : ℂ) * (-(a : ℂ) * sinΔ T (fun _ ↦ (a : ℂ)) t t₀) := by
    rw [SecondOrder.iterDeltaDeriv, iterDeltaDeriv_two_eq_of_mem_kappa2 T _ ht]
    exact (((d t ht.1.1).1.const_mul (a : ℂ)).congr_kappa ht
      fun u hu ↦ ((d u hu.1).2.deltaDeriv_eq hu).symm).deltaDeriv_eq ht.1
  have hc2 : iterDeltaDeriv T 2 (fun s ↦ cosΔ T (fun _ ↦ (a : ℂ)) s t₀) t =
      -(a : ℂ) * ((a : ℂ) * cosΔ T (fun _ ↦ (a : ℂ)) t t₀) := by
    rw [SecondOrder.iterDeltaDeriv, iterDeltaDeriv_two_eq_of_mem_kappa2 T _ ht]
    exact (((d t ht.1.1).2.const_mul (-(a : ℂ))).congr_kappa ht
      fun u hu ↦ ((d u hu.1).1.deltaDeriv_eq hu).symm).deltaDeriv_eq ht.1
  rw [hs2, hc2]
  constructor <;> ring

end TimeScale.SecondOrder
