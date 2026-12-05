/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SecondOrder.ReductionOfOrder
public import TimeScales.HilgerPlane

/-!
# Method of factoring and the equation `x^ΔΔ - q^⟨2⟩ x^σ = 0` (Bohner & Peterson, §3.4–3.5)

## Main definitions

* `TimeScale.SecondOrder.angleSq T z`: `z^⟨2⟩ = z² / (1 + μ z) = -z (⊖z)`.

## Main statements

* `TimeScale.SecondOrder.factored_form` (Theorem 3.43 (i)),
  `TimeScale.SecondOrder.factored_form_const` (Theorem 3.43 (ii)).
* `TimeScale.SecondOrder.general_solution_angleSq` (Theorem 3.45) is in
  `TimeScales.SecondOrder.NonconstantCoeff`, since its proof
  uses Theorems 3.49 and 3.50.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SecondOrder

open TimeScale

variable (T : TimeScale)

/-- `z^⟨2⟩(t) = z(t)² / (1 + μ(t) z(t))`, so that `z^⟨2⟩ = -z (⊖z)`. -/
noncomputable abbrev angleSq (z : ℝ → ℂ) (t : ℝ) : ℂ :=
  hilgerSquare (T.μ t) (z t)

variable {T}

/-- **Theorem 3.43 (i).** If `a = p^σ + q` and `b = pq - p^Δ`, then (3.26)
`y^ΔΔ - a(t) y^Δ + b(t) y = 0` has the factored form (3.21)
`(y^Δ - p y)^Δ - q (y^Δ - p y) = 0`. -/
theorem factored_form {p p' q y : ℝ → ℂ} (hp : ∀ t ∈ T.kappa, T.HasDeltaDerivAt p (p' t) t)
    (hy : IsTwiceDeltaDiff T y) {t : ℝ} (ht : t ∈ kappa2 T) :
    T.deltaDeriv (fun s ↦ T.deltaDeriv y s - p s * y s) t -
        q t * (T.deltaDeriv y t - p t * y t) =
      L2 T (fun s ↦ -(p (T.σ s) + q s)) (fun s ↦ p s * q s - p' s) y t := by
  have h := (hy.2 t ht).hasDeltaDerivAt.sub
    ((hp t ht.1).mul (hy.1 t ht.1).hasDeltaDerivAt ht.1.1)
  rw [h.deltaDeriv_eq ht.1, L2]
  ring

/-- **Theorem 3.43 (ii).** If `p` is constant, `a = p + q` and `b = pq`, then (3.26) has the
factored form (3.21). -/
theorem factored_form_const {p : ℂ} {q y : ℝ → ℂ} (hy : IsTwiceDeltaDiff T y) {t : ℝ}
    (ht : t ∈ kappa2 T) :
    T.deltaDeriv (fun s ↦ T.deltaDeriv y s - p * y s) t -
        q t * (T.deltaDeriv y t - p * y t) =
      L2 T (fun s ↦ -(p + q s)) (fun s ↦ p * q s) y t := by
  have h := (hy.2 t ht).hasDeltaDerivAt.sub ((hy.1 t ht.1).hasDeltaDerivAt.const_mul p)
  rw [h.deltaDeriv_eq ht.1, L2]
  ring

end TimeScale.SecondOrder
