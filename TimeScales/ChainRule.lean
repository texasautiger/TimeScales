/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.DeltaIntegral

/-!
# Chain Rules and Substitution on Time Scales

This file formalizes results from Section 1.5 of Bohner and Peterson,
*Dynamic Equations on Time Scales: An Introduction with Applications* (2001).
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

section ChangeOfTimeScale

variable {T U : TimeScale} {ν : ℝ → ℝ} {ν' : ℝ} {t : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {w : ℝ → E} {w' : E}

/-- **Change-of-time-scale chain rule** (Theorem 1.93).

The jump-commutation identity is stated explicitly so the result applies to any pair of scales
and map for which it has been established. -/
theorem HasDeltaDerivAt.comp_of_sigma
    (hν : T.HasDeltaDerivAt ν ν' t)
    (hw : U.HasDeltaDerivAt w w' (ν t))
    (ht : t ∈ T)
    (hstrict : StrictMonoOn ν (T : Set ℝ))
    (hmap : ∀ s ∈ T, ν s ∈ U)
    (hσ : ∀ s ∈ T, ν (T.σ s) = U.σ (ν s)) :
    T.HasDeltaDerivAt (w ∘ ν) (ν' • w') t := by
  rcases T.sigma_eq_self_or_isRightScattered ht with htdense | htrs
  · have hDenseU : U.σ (ν t) = ν t := by
      rw [← hσ t ht, htdense]
    have hνDense := (T.hasDeltaDerivAt_iff_hasDerivWithinAt htdense).mp hν
    have hwDense := (U.hasDeltaDerivAt_iff_hasDerivWithinAt hDenseU).mp hw
    rw [T.hasDeltaDerivAt_iff_hasDerivWithinAt htdense]
    exact hwDense.scomp t hνDense (fun s hs ↦ hmap s hs)
  · have hνraw := hν
    have hwraw := hw
    rw [T.hasDeltaDerivAt_iff_of_isRightScattered htrs] at hν ⊢
    have htU : ν t ∈ U := hmap t ht
    have hUjump : ν (T.σ t) = U.σ (ν t) := hσ t ht
    have hUrs : U.IsRightScattered (ν t) := by
      refine ⟨htU, ?_⟩
      rw [← hUjump]
      exact hstrict ht (T.sigma_mem ht) htrs.lt_sigma
    have hwσ := hwraw.apply_sigma htU
    have hμ : U.μ (ν t) = T.μ t * ν' := by
      unfold TimeScale.μ
      rw [← hUjump, hνraw.apply_sigma ht]
      simp only [smul_eq_mul]
      rw [add_sub_cancel_left]
      rfl
    have hcont : ContinuousWithinAt (w ∘ ν) (T : Set ℝ) t :=
      (hwraw.continuousWithinAt htU).comp (hνraw.continuousWithinAt ht)
        (fun s hs ↦ hmap s hs)
    refine ⟨hcont, ?_⟩
    rw [Function.comp_apply, Function.comp_apply, hUjump, hwσ, hμ,
      add_sub_cancel_left, smul_smul]
    congr 1
    field_simp [htrs.mu_pos.ne']

end ChangeOfTimeScale

end TimeScale
