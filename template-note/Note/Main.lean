/-
Copyright (c) 2026 Your Name. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Your Name
-/
module

public import TimeScales

/-!
# Main Formalization File (Tier 3 Note Template)

Replace this file with the definitions and theorems of your note, and list each main theorem
in `scripts/audit_axioms.lean`. State in the module docstring which result of Bohner & Peterson
the note fills in or corrects.
-/

@[expose] public section

namespace MyNote

/-- Sample theorem importing `TimeScales`: for any regressive `p` on any time scale `T`,
the generalized exponential satisfies `e_p(σ(t), t₀) = (1 + μ(t) p(t)) e_p(t, t₀)`. -/
theorem sample_shift_identity (T : TimeScale) {p : ℝ → ℂ} (hp : T.IsRegressive p)
    {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    T.deltaExp p (T.σ t) t₀ = (1 + (T.μ t : ℂ) * p t) * T.deltaExp p t t₀ := by
  have hshift := (T.hasDeltaDerivAt_deltaExp hp ht₀ ht).apply_sigma ht
  rw [Complex.real_smul] at hshift
  linear_combination hshift

end MyNote
