/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.LinearEquations
public import TimeScales.Examples
public import TimeScales.Leibniz

/-!
# Second order linear dynamic equations (Bohner & Peterson, §3.1, first part)

We consider the second order linear dynamic equation (3.1)
`y^ΔΔ + p(t) y^Δ + q(t) y = f(t)` on a time scale `T`, with complex-valued coefficients.

## Main definitions

* `BPCh3.kappa2 T`: the set `T^{κ²}` on which `y^ΔΔ` is evaluated.
* `BPCh3.IsTwiceDeltaDiff T y`: `y^Δ` exists on `T^κ` and `(y^Δ)^Δ` exists on `T^{κ²}`.
* `BPCh3.L2 T p q y t`: the operator `L₂ y = y^ΔΔ + p y^Δ + q y`.
* `BPCh3.IsSolution T p q f y`: `y` solves `L₂ y = f` on `T`.
* `BPCh3.IsRegressiveEq T p q f`: the regressivity condition (3.2), Definition 3.3.

## Main statements

* `BPCh3.L2_linear_comb` / `BPCh3.IsSolution.linear_comb` (Theorem 3.1).
* `BPCh3.IsSolution.eq_of_initial` (Theorem 3.4, uniqueness) is in `BPCh3.Uniqueness`.

## Implementation notes

`T^{κ²}` is taken to be `{t ∈ T^κ | σ(t) ∈ T^κ}`: the points where `y^ΔΔ(t)` only involves
values of `y^Δ` on `T^κ`. For time scales that are unbounded above, `T^{κ²} = T^κ = T`.
At a point of `T^κ ∖ T^{κ²}` (e.g. `t = 1` in `[0, 1] ∪ {2}`) the equation says nothing about
`y^Δ`, so initial conditions there do not determine the solution; Theorem 3.4 and Abel's
theorem are therefore stated for `t₀ ∈ T^{κ²}`.
The book derives Theorem 3.4 from Corollary 5.90 (Chapter 5); here only the uniqueness part
is proved, which is all that Chapter 3 uses.
-/

@[expose] public section

open Set Filter Topology

namespace BPCh3

open TimeScale

variable (T : TimeScale)

/-- The set `T^{κ²}`: points of `T^κ` whose forward jump also lies in `T^κ`. -/
def kappa2 : Set ℝ := {t ∈ T.kappa | T.σ t ∈ T.kappa}

/-- `y` is twice `Δ`-differentiable: `y^Δ` exists on `T^κ` and `(y^Δ)^Δ` exists on `T^{κ²}`. -/
def IsTwiceDeltaDiff (y : ℝ → ℂ) : Prop :=
  (∀ t ∈ T.kappa, T.DeltaDifferentiableAt y t) ∧
    ∀ t ∈ kappa2 T, T.DeltaDifferentiableAt (T.deltaDeriv y) t

/-- The second order linear operator `L₂ y = y^ΔΔ + p y^Δ + q y` (§3.1). -/
noncomputable def L2 (p q y : ℝ → ℂ) (t : ℝ) : ℂ :=
  T.deltaDeriv (T.deltaDeriv y) t + p t * T.deltaDeriv y t + q t * y t

/-- `y` is a solution of `L₂ y = f` on `T` (§3.1). -/
def IsSolution (p q f y : ℝ → ℂ) : Prop :=
  IsTwiceDeltaDiff T y ∧ ∀ t ∈ kappa2 T, L2 T p q y t = f t

/-- **Definition 3.3.** The equation `L₂ y = f` is *regressive* if `p, q, f ∈ C_rd` and
`1 - μ(t) p(t) + μ²(t) q(t) ≠ 0` on `T^κ` (condition (3.2)). -/
structure IsRegressiveEq (p q f : ℝ → ℂ) : Prop where
  rdContinuous_p : T.IsRdContinuous p
  rdContinuous_q : T.IsRdContinuous q
  rdContinuous_f : T.IsRdContinuous f
  regressive : ∀ t ∈ T.kappa, 1 - (T.μ t : ℂ) * p t + (T.μ t : ℂ) ^ 2 * q t ≠ 0

variable {T}

/-- Points of `T^κ` have a `T`-neighbourhood inside `T^κ` (`T ∖ T^κ` is at most a left-scattered
maximum). -/
theorem eventually_mem_kappa {t : ℝ} (ht : t ∈ T.kappa) :
    ∀ᶠ s in 𝓝[(T : Set ℝ)] t, s ∈ T.kappa := by
  by_cases hm : ∃ m ∈ T, m ∉ T.kappa
  · obtain ⟨m, hmT, hmk⟩ := hm
    have hne : t ≠ m := fun h ↦ hmk (h ▸ ht)
    have hmax : ∀ s ∈ T, s ∉ T.kappa → s = m := by
      intro s hs hsk
      have h1 : IsGreatest (T : Set ℝ) s := by
        by_contra h
        exact hsk ⟨hs, fun h' ↦ h h'.1⟩
      have h2 : IsGreatest (T : Set ℝ) m := by
        by_contra h
        exact hmk ⟨hmT, fun h' ↦ h h'.1⟩
      exact le_antisymm (h2.2 h1.1) (h1.2 h2.1)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_ne_nhds hne).filter_mono nhdsWithin_le_nhds] with s hs hsm
    by_contra hk
    exact hsm (hmax s hs hk)
  · push Not at hm
    filter_upwards [self_mem_nhdsWithin] with s hs using hm s hs

/-- A `Δ`-derivative at `t ∈ T^{κ²}` only depends on values on `T^κ`. -/
theorem _root_.TimeScale.HasDeltaDerivAt.congr_kappa {f g : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (h : T.HasDeltaDerivAt f f' t) (ht : t ∈ kappa2 T) (heq : ∀ s ∈ T.kappa, f s = g s) :
    T.HasDeltaDerivAt g f' t :=
  h.congr_of_eventuallyEq
    (by filter_upwards [eventually_mem_kappa ht.1] with s hs using heq s hs) (heq _ ht.2)

theorem kappa2_subset_kappa : kappa2 T ⊆ T.kappa := fun _ ht ↦ ht.1

/-- `(a y₁ + b y₂)^Δ = a y₁^Δ + b y₂^Δ` on `T^κ`. -/
theorem deltaDeriv_linear_comb {y₁ y₂ : ℝ → ℂ} (hy₁ : IsTwiceDeltaDiff T y₁)
    (hy₂ : IsTwiceDeltaDiff T y₂) (a b : ℂ) {s : ℝ} (hs : s ∈ T.kappa) :
    T.deltaDeriv (fun u ↦ a * y₁ u + b * y₂ u) s =
      a * T.deltaDeriv y₁ s + b * T.deltaDeriv y₂ s :=
  ((((hy₁.1 s hs).hasDeltaDerivAt).const_mul a).add
    (((hy₂.1 s hs).hasDeltaDerivAt).const_mul b)).deltaDeriv_eq hs

/-- `(a y₁ + b y₂)^ΔΔ = a y₁^ΔΔ + b y₂^ΔΔ` on `T^{κ²}`. -/
theorem hasDeltaDerivAt_deltaDeriv_linear_comb {y₁ y₂ : ℝ → ℂ} (hy₁ : IsTwiceDeltaDiff T y₁)
    (hy₂ : IsTwiceDeltaDiff T y₂) (a b : ℂ) {t : ℝ} (ht : t ∈ kappa2 T) :
    T.HasDeltaDerivAt (T.deltaDeriv (fun u ↦ a * y₁ u + b * y₂ u))
      (a * T.deltaDeriv (T.deltaDeriv y₁) t + b * T.deltaDeriv (T.deltaDeriv y₂) t) t :=
  ((((hy₁.2 t ht).hasDeltaDerivAt).const_mul a).add
    (((hy₂.2 t ht).hasDeltaDerivAt).const_mul b)).congr_kappa ht
    (fun _ hs ↦ (deltaDeriv_linear_comb hy₁ hy₂ a b hs).symm)

theorem IsTwiceDeltaDiff.linear_comb {y₁ y₂ : ℝ → ℂ} (hy₁ : IsTwiceDeltaDiff T y₁)
    (hy₂ : IsTwiceDeltaDiff T y₂) (a b : ℂ) :
    IsTwiceDeltaDiff T (fun u ↦ a * y₁ u + b * y₂ u) :=
  ⟨fun s hs ↦ ((((hy₁.1 s hs).hasDeltaDerivAt).const_mul a).add
      (((hy₂.1 s hs).hasDeltaDerivAt).const_mul b)).deltaDifferentiableAt,
    fun _ ht ↦ (hasDeltaDerivAt_deltaDeriv_linear_comb hy₁ hy₂ a b ht).deltaDifferentiableAt⟩

/-- **Theorem 3.1** (linearity of `L₂`). -/
theorem L2_linear_comb {p q y₁ y₂ : ℝ → ℂ} (hy₁ : IsTwiceDeltaDiff T y₁)
    (hy₂ : IsTwiceDeltaDiff T y₂) (a b : ℂ) {t : ℝ} (ht : t ∈ kappa2 T) :
    L2 T p q (fun s ↦ a * y₁ s + b * y₂ s) t = a * L2 T p q y₁ t + b * L2 T p q y₂ t := by
  unfold L2
  rw [(hasDeltaDerivAt_deltaDeriv_linear_comb hy₁ hy₂ a b ht).deltaDeriv_eq ht.1,
    deltaDeriv_linear_comb hy₁ hy₂ a b ht.1]
  ring

/-- **Theorem 3.1** (superposition): linear combinations of solutions of `L₂ y = 0` are
solutions. -/
theorem IsSolution.linear_comb {p q y₁ y₂ : ℝ → ℂ} (hy₁ : IsSolution T p q 0 y₁)
    (hy₂ : IsSolution T p q 0 y₂) (a b : ℂ) :
    IsSolution T p q 0 (fun s ↦ a * y₁ s + b * y₂ s) := by
  refine ⟨hy₁.1.linear_comb hy₂.1 a b, fun t ht ↦ ?_⟩
  rw [L2_linear_comb hy₁.1 hy₂.1 a b ht, hy₁.2 t ht, hy₂.2 t ht]
  simp

/-- **Exercise 3.2**: a solution of `L₂ y = 0` plus a solution of `L₂ y = f` solves
`L₂ y = f`. -/
theorem IsSolution.add_homogeneous {p q f u v : ℝ → ℂ} (hu : IsSolution T p q 0 u)
    (hv : IsSolution T p q f v) : IsSolution T p q f (fun s ↦ u s + v s) := by
  have h := hu.1.linear_comb hv.1 1 1
  simp only [one_mul] at h
  refine ⟨h, fun t ht ↦ ?_⟩
  have hL := L2_linear_comb (p := p) (q := q) hu.1 hv.1 1 1 ht
  simp only [one_mul] at hL
  rw [hL, hu.2 t ht, hv.2 t ht]
  simp

end BPCh3
