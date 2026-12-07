/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Matrix.Exponential

/-!
# Liouville's formula (Bohner & Peterson, Theorem 5.28)

For a regressive `2 × 2`-matrix-valued `A` and a solution `X` of `X^Δ = A(t) X`,
`det X(t) = e_{tr A + μ det A}(t, t₀) det X(t₀)`.

## Main statements

* `TimeScale.Systems.hasDeltaDerivAt_det_fin_two`: `(det X)^Δ = (tr A + μ det A) det X`.
* `TimeScale.Systems.liouville` (complex matrices, `TimeScale.deltaExp`) and `TimeScale.Systems.liouville_real` (real
  matrices, `TimeScale.deltaExpReal`).

Exercise 5.29 (the `n × n` case) is in `TimeScale.Systems/Matrix/LiouvilleN.lean`.
-/

@[expose] public section
open Set Filter Topology Matrix

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale}

/-- `(det X)^Δ = (tr A + μ det A) det X` for a solution of `X^Δ = A(t) X` (`2 × 2`). -/
theorem hasDeltaDerivAt_det_fin_two {A : ℝ → Matrix (Fin 2) (Fin 2) 𝕂}
    {X : ℝ → Matrix (Fin 2) (Fin 2) 𝕂} (hX : IsMSolution T A X) {t : ℝ} (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (fun s ↦ (X s).det)
      (((A t).trace + (T.μ t : 𝕂) * (A t).det) * (X t).det) t := by
  have htT := T.kappa_subset ht
  have hd := hX t ht
  have hσ := hd.sigma htT
  simp only [Matrix.det_fin_two]
  have h := ((hd 0 0).mul (hd 1 1) htT).sub ((hd 0 1).mul (hd 1 0) htT)
  convert h using 1
  have e : ∀ i j, X (T.σ t) i j = X t i j + (T.μ t : 𝕂) * (A t * X t) i j := fun i j ↦ by
    rw [hσ]; simp [RCLike.real_smul_eq_coe_mul]
  rw [e 0 0, e 0 1]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
  ring

/-- `tr A + μ det A` is regressive when `A` is. -/
theorem IsMRegressive.trace_add_mu_det {A : ℝ → Matrix (Fin 2) (Fin 2) 𝕂}
    (hA : IsMRegressive T A) :
    T.IsRegressive (fun t ↦ (A t).trace + (T.μ t : 𝕂) * (A t).det) :=
  (isMRegressive_fin_two_iff.mp hA).2

/-- **Theorem 5.28 (Liouville's Formula).** `det X(t) = e_{tr A + μ det A}(t, t₀) det X(t₀)`. -/
theorem liouville {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hA : IsMRegressive T A)
    {X : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hX : IsMSolution T A X) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ∀ t ∈ T, (X t).det =
      T.deltaExp (fun s ↦ (A s).trace + (T.μ s : ℂ) * (A s).det) t t₀ * (X t₀).det := by
  intro t ht
  rw [T.eq_mul_deltaExp_of_hasDeltaDerivAt hA.trace_add_mu_det
    (fun s hs ↦ hasDeltaDerivAt_det_fin_two hX hs) ht ht₀, mul_comm]
  rfl

/-- **Theorem 5.28 (Liouville's Formula)** for real matrices. -/
theorem liouville_real {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hA : IsMRegressive T A)
    {X : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hX : IsMSolution T A X) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ∀ t ∈ T, (X t).det =
      T.deltaExpReal (fun s ↦ (A s).trace + T.μ s * (A s).det) t t₀ * (X t₀).det := by
  intro t ht
  rw [T.eq_mul_deltaExpReal_of_hasDeltaDerivAt hA.trace_add_mu_det
    (fun s hs ↦ hasDeltaDerivAt_det_fin_two hX hs) ht ht₀, mul_comm]
  simp only [RCLike.ofReal_real_eq_id, id]

end TimeScale.Systems
