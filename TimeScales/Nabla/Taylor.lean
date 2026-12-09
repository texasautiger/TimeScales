/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Nabla.NablaIntegral
public import TimeScales.Taylor

/-!
# Nabla generalized polynomials (Anderson et al., §11)

The generalized polynomials `ĥ_k : T² → ℝ` are defined by `ĥ₀ ≡ 1` (53) and
`ĥ_{k+1}(t, s) = ∫_s^t ĥ_k(τ, s) ∇τ` (54).

## Main results

* `TimeScale.nablaTaylorMono`: the functions `ĥ_k` (equations (53) and (54)).
* `TimeScale.nablaTaylorMono_eq_dual`: `ĥ_k(t, s) = (-1)^k h_k(-t, -s)`, where `h_k` are the
  delta polynomials (`TimeScale.hPoly`) of the dual time scale `-T`.
* `TimeScale.hasNablaDerivAt_nablaTaylorMono`: equation (55), `ĥ_k^∇(t, s) = ĥ_{k-1}(t, s)`.
* `TimeScale.nablaTaylorMono_one`: `ĥ₁(t, s) = t - s`.

## Not formalized

The variation of constants formula for `n`-th order equations (Theorem 103), Taylor's formula
(Theorem 104), Corollary 106 and the worked Examples 99, 100 and 107 are recorded as
omissions in `FORMALIZATION_NOTES.md`.
-/

@[expose] public section

namespace TimeScale

variable (T : TimeScale)

/-- The nabla generalized polynomials `ĥ_k(t, s)` (equations (53) and (54)). -/
noncomputable def nablaTaylorMono : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, t, s => T.nablaIntegral (fun τ ↦ nablaTaylorMono k τ s) s t

variable {T}

theorem nablaTaylorMono_zero_apply (t s : ℝ) : T.nablaTaylorMono 0 t s = 1 := rfl

theorem nablaTaylorMono_succ_apply (k : ℕ) (t s : ℝ) :
    T.nablaTaylorMono (k + 1) t s = T.nablaIntegral (fun τ ↦ T.nablaTaylorMono k τ s) s t :=
  rfl

@[simp]
theorem nablaTaylorMono_succ_self (k : ℕ) (t : ℝ) : T.nablaTaylorMono (k + 1) t t = 0 :=
  T.nablaIntegral_self _ _

/-- `ĥ_k(t, s) = (-1)^k h_k(-t, -s)` with `h_k` the delta polynomials of `-T`. -/
theorem nablaTaylorMono_eq_dual (k : ℕ) (t s : ℝ) :
    T.nablaTaylorMono k t s = (-1) ^ k * T.dual.hPoly k (-t) (-s) := by
  induction k generalizing t with
  | zero => simp [nablaTaylorMono_zero_apply, hPoly_zero_apply]
  | succ k ih =>
    rw [nablaTaylorMono_succ_apply, hPoly_succ_apply]
    unfold nablaIntegral
    simp only [ih, neg_neg]
    rw [T.dual.deltaIntegral_const_mul, T.dual.deltaIntegral_symm, pow_succ]
    ring

/-- `ĥ_k(·, s)` is ld-continuous. -/
theorem isLdContinuous_nablaTaylorMono (k : ℕ) {s : ℝ} (hs : s ∈ T) :
    T.IsLdContinuous (fun τ ↦ T.nablaTaylorMono k τ s) := by
  induction k with
  | zero => exact isLdContinuous_const T 1
  | succ k ih =>
    exact IsLdContinuous.of_continuousOn fun t ht ↦
      (T.hasNablaDerivAt_nablaIntegral ih hs ht).continuousWithinAt ht

/-- Equation (55): `ĥ_{k+1}^∇(t, s) = ĥ_k(t, s)`. -/
theorem hasNablaDerivAt_nablaTaylorMono (k : ℕ) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    T.HasNablaDerivAt (fun u ↦ T.nablaTaylorMono (k + 1) u s) (T.nablaTaylorMono k t s) t :=
  T.hasNablaDerivAt_nablaIntegral (isLdContinuous_nablaTaylorMono k hs) hs ht

/-- `ĥ₁(t, s) = t - s`. -/
theorem nablaTaylorMono_one {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    T.nablaTaylorMono 1 t s = t - s := by
  rw [nablaTaylorMono_succ_apply]
  simp only [nablaTaylorMono_zero_apply]
  rw [T.nablaIntegral_const hs ht, smul_eq_mul, mul_one]

end TimeScale
