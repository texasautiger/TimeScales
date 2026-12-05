/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.BVP

/-!
# Periodic boundary value problems (Bohner & Peterson, §4.4, end)

We consider (4.44) `Lx = 0`, `x(0) = x(σ²(τ))`, `x^Δ(0) = x^Δ(σ(τ))`, for `τ ∈ T ∩ [0, ∞)`.

## Main definitions

* `TimeScale.SelfAdjoint.IsPeriodic T P` (Definition 4.87): `t ∈ T` implies `t + P ∈ T`.

## Main statements

* `TimeScale.SelfAdjoint.periodic_existsUnique` (Theorem 4.88).
* `TimeScale.SelfAdjoint.isGreenFunction_periodic` (Theorem 4.89).

## Implementation notes

The book writes the boundary conditions at `a` and `a + σ²(T)`, `a + σ(T)`, but integrates
Green's function over `[a, σ(T))` and evaluates it at `a + σ²(T)` in the proof; these agree only
for `a = 0`, which is also the case of Example 4.90. We take `a = 0`. The periodicity of `T`
(Definition 4.87), a standing assumption in the book, is not needed for Theorems 4.88 and 4.89,
which are two point boundary value problems with the boundary points `0` and `σ²(τ)`; it is
kept as a hypothesis to match the book.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

variable (T : TimeScale)

/-- **Definition 4.87.** `T` is *periodic with period `P`* if `t ∈ T` implies `t + P ∈ T`. -/
def IsPeriodic (P : ℝ) : Prop :=
  ∀ t ∈ T, t + P ∈ T

/-- The periodic boundary operators `x(0) - x(σ²(τ))` and `x^Δ(0) - x^Δ(σ(τ))` of (4.44). -/
noncomputable def bcPeriodic₁ (τ : ℝ) (x : ℝ → ℝ) : ℝ :=
  x 0 - x (T.σ (T.σ τ))

noncomputable def bcPeriodic₂ (τ : ℝ) (x : ℝ → ℝ) : ℝ :=
  T.deltaDeriv x 0 - T.deltaDeriv x (T.σ τ)

variable {T}

theorem bcPeriodic₁_eq_endBC (τ : ℝ) : bcPeriodic₁ T τ = endBC T 0 τ 1 0 (-1) 0 := by
  funext x
  simp only [bcPeriodic₁, endBC]
  ring

theorem bcPeriodic₂_eq_endBC (τ : ℝ) : bcPeriodic₂ T τ = endBC T 0 τ 0 1 0 (-1) := by
  funext x
  simp only [bcPeriodic₂, endBC]
  ring

/-- **Theorem 4.88.** If the periodic problem (4.44) has only the trivial solution, then for
`h ∈ C_rd` and constants `A, B` the problem (4.45) `Lx = h`, `x(0) - x(σ²(τ)) = A`,
`x^Δ(0) - x^Δ(σ(τ)) = B` has a solution, unique on `[0, σ²(τ)]`. -/
theorem periodic_existsUnique {p q h : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hh : T.IsRdContinuous h) {τ : ℝ} (h0 : (0 : ℝ) ∈ T.kappa) (hτ : τ ∈ kappa2 T) (hτ0 : 0 ≤ τ)
    (hper : IsPeriodic T (T.σ (T.σ τ)))
    (htriv : HasOnlyTrivialSolution T p q (bcPeriodic₁ T τ) (bcPeriodic₂ T τ)) (A B : ℝ) :
    ∃ x, IsSolution T p q h x ∧ bcPeriodic₁ T τ x = A ∧ bcPeriodic₂ T τ x = B ∧
      ∀ y, IsSolutionOn T p q h y 0 τ → bcPeriodic₁ T τ y = A → bcPeriodic₂ T τ y = B →
        ∀ t ∈ T, 0 ≤ t → t ≤ T.σ (T.σ τ) → y t = x t := by
  rw [bcPeriodic₁_eq_endBC, bcPeriodic₂_eq_endBC] at htriv ⊢
  obtain ⟨u, v, hu, hv, hu0, hu1, hv0, hv1, -⟩ := exists_fundamental hyp h0
  have hdet := (hasOnlyTrivial_endBC_iff hyp h0 hτ hu hv hu0 hu1 hv0 hv1 _ _ _ _ _ _ _ _).mp htriv
  obtain ⟨y₀, hy₀, -, -⟩ := exists_isSolution hyp hh h0 0 0
  obtain ⟨x, hx, h1, h2⟩ := exists_endBC h0 hτ hu hv hy₀ hdet A B
  exact ⟨x, hx, h1, h2, fun y hy hy1 hy2 ↦ eq_of_endBC hyp hh h0 hτ hτ0 htriv hx hy
    (hy1.trans h1.symm) (hy2.trans h2.symm)⟩

/-- **Theorem 4.89** (Green's function for periodic BVPs). Assume (4.44) has only the trivial
solution, let `K` be the Cauchy function, and for `s ∈ [0, τ]` let `U(·, s)` solve (4.47):
`L U(·, s) = 0`, `U(0, s) - U(σ²(τ), s) = K(σ²(τ), s)`,
`U^Δ(0, s) - U^Δ(σ(τ), s) = K^Δ(σ(τ), s)`. Then `V = U + K` solves (4.1) with
`U(0, s) = V(σ²(τ), s)`, `U^Δ(0, s) = V^Δ(σ(τ), s)`, and (4.48) `G = greenFun K U` is a Green's
function for (4.45) with `A = B = 0`. -/
theorem isGreenFunction_periodic {p q : ℝ → ℝ} {K U : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    {τ : ℝ} (h0 : (0 : ℝ) ∈ T.kappa) (hτ : τ ∈ kappa2 T) (hτ0 : 0 ≤ τ)
    (hper : IsPeriodic T (T.σ (T.σ τ)))
    (htriv : HasOnlyTrivialSolution T p q (bcPeriodic₁ T τ) (bcPeriodic₂ T τ))
    (hK : IsCauchyFunction T p q K)
    (hU : ∀ s ∈ T, 0 ≤ s → s ≤ τ → IsSolution T p q 0 (fun t ↦ U t s) ∧
      bcPeriodic₁ T τ (fun t ↦ U t s) = K (T.σ (T.σ τ)) s ∧
      bcPeriodic₂ T τ (fun t ↦ U t s) = T.deltaDeriv (fun t ↦ K t s) (T.σ τ)) :
    (∀ s ∈ T, 0 ≤ s → s ≤ τ → IsSolution T p q 0 (fun t ↦ U t s + K t s) ∧
      U 0 s = U (T.σ (T.σ τ)) s + K (T.σ (T.σ τ)) s ∧
      T.deltaDeriv (fun t ↦ U t s) 0 = T.deltaDeriv (fun t ↦ U t s + K t s) (T.σ τ)) ∧
    IsGreenFunction T p q 0 τ (bcPeriodic₁ T τ) (bcPeriodic₂ T τ) (greenFun K U) := by
  have hKs : ∀ s ∈ T, 0 ≤ s → s ≤ τ → IsSolution T p q 0 (fun t ↦ K t s) :=
    fun s hs _ hsτ ↦ (hK s (mem_kappa_of_le hs hτ.1 hsτ)).1
  refine ⟨fun s hs hs0 hsτ ↦ ?_, ?_⟩
  · obtain ⟨hUs, h1, h2⟩ := hU s hs hs0 hsτ
    simp only [bcPeriodic₁, bcPeriodic₂] at h1 h2
    refine ⟨hUs.add_homogeneous (hKs s hs hs0 hsτ), by linarith, ?_⟩
    rw [deltaDeriv_eq_comb (z := fun t ↦ U t s + K t s) (c := 1) (d := 1) hUs.1
      (hKs s hs hs0 hsτ).1 hτ.2 (fun r _ ↦ by ring)]
    linarith
  · rw [bcPeriodic₁_eq_endBC, bcPeriodic₂_eq_endBC] at htriv ⊢
    refine isGreenFunction_endBC hyp h0 hτ hτ0 htriv hK fun s hs hs0 hsτ ↦ ?_
    obtain ⟨hUs, h1, h2⟩ := hU s hs hs0 hsτ
    simp only [bcPeriodic₁, bcPeriodic₂] at h1 h2
    refine ⟨hUs, ?_, ?_⟩
    · simp only [endBC]
      linarith
    · simp only [endBC]
      linarith

end TimeScale.SelfAdjoint
