/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.LinearEquations
public import TimeScales.Taylor

/-!
# Self-adjoint equations (Bohner & Peterson, §4.1, first part)

We consider the self-adjoint second order dynamic equation (4.1)
`Lx = 0`, `Lx(t) = (p x^Δ)^Δ(t) + q(t) x^σ(t)`, with real-valued `p, q ∈ C_rd` and
`p(t) ≠ 0` on `T`.

## Main definitions

* `TimeScale.SelfAdjoint.SelfAdjointHyp T p q`: the standing hypotheses `p, q ∈ C_rd`, `p ≠ 0` on
  `T`.
* `TimeScale.SelfAdjoint.quasiDeriv T p x`: the quasi-derivative `p x^Δ`.
* `TimeScale.SelfAdjoint.IsInD T p x`: `x ∈ 𝔻`, the domain of `L`.
* `TimeScale.SelfAdjoint.L T p q x`: the operator `Lx = (p x^Δ)^Δ + q x^σ`.
* `TimeScale.SelfAdjoint.IsSolution T p q f x`: `x ∈ 𝔻` and `Lx = f` on `T^{κ²}`.
* `TimeScale.SelfAdjoint.IsSolutionOn T p q f x a b`: `x` solves `Lx = f` on `[a, b]`.

## Main statements

* `TimeScale.SelfAdjoint.L_linear_comb`, `TimeScale.SelfAdjoint.IsSolution.linear_comb` (Exercise
  4.1).

## Implementation notes

`T^{κ²}` is `TimeScale.kappa2 T = {t ∈ T^κ | σ(t) ∈ T^κ}`, as in Chapter 3.

The book defines `𝔻` by asking that `x^Δ` be continuous on `T^κ`. With `p` only rd-continuous
this is incompatible with Theorem 4.5: at a point where `p` jumps, continuity of both `x^Δ` and
`p x^Δ` forces `x^Δ = 0` there for every solution. We ask instead that the quasi-derivative
`p x^Δ` be continuous on `T^κ`; for continuous `p` the two definitions agree (`p ≠ 0`). Without
some continuity at the points of `T^κ ∖ T^{κ²}` the initial value problem would not have a
unique solution (see `FORMALIZATION_NOTES.md`).
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

variable (T : TimeScale)

/-- The standing hypotheses of Chapter 4: `p, q ∈ C_rd` and `p(t) ≠ 0` for all `t ∈ T`, and
`1/p ∈ C_rd` (the book's hypotheses do not imply this at a left-dense point where `p` jumps
and its left limit is `0`; without it Theorem 4.5 fails, see `FORMALIZATION_NOTES.md`). -/
structure SelfAdjointHyp (p q : ℝ → ℝ) : Prop where
  rdContinuous_p : T.IsRdContinuous p
  rdContinuous_q : T.IsRdContinuous q
  ne_zero : ∀ t ∈ T, p t ≠ 0
  rdContinuous_inv_p : T.IsRdContinuous (fun t ↦ (p t)⁻¹)

/-- The quasi-derivative `p x^Δ`. -/
noncomputable def quasiDeriv (p x : ℝ → ℝ) (t : ℝ) : ℝ :=
  p t * T.deltaDeriv x t

/-- The domain `𝔻` of `L`: `x^Δ` exists on `T^κ`, the quasi-derivative `p x^Δ` is continuous
on `T^κ`, and `(p x^Δ)^Δ` exists on `T^{κ²}` and agrees there with an rd-continuous function. -/
structure IsInD (p x : ℝ → ℝ) : Prop where
  deltaDifferentiableAt : ∀ t ∈ T.kappa, T.DeltaDifferentiableAt x t
  continuousOn_quasiDeriv : ContinuousOn (quasiDeriv T p x) T.kappa
  deltaDifferentiableAt_quasiDeriv : ∀ t ∈ kappa2 T, T.DeltaDifferentiableAt (quasiDeriv T p x) t
  rdContinuous_deltaDeriv_quasiDeriv :
    ∃ g : ℝ → ℝ, T.IsRdContinuous g ∧ ∀ t ∈ kappa2 T, T.deltaDeriv (quasiDeriv T p x) t = g t

/-- The self-adjoint operator `Lx(t) = (p x^Δ)^Δ(t) + q(t) x(σ(t))` of (4.1). -/
noncomputable def L (p q x : ℝ → ℝ) (t : ℝ) : ℝ :=
  T.deltaDeriv (quasiDeriv T p x) t + q t * x (T.σ t)

/-- `x` is a solution of `Lx = f` on `T`: `x ∈ 𝔻` and `Lx(t) = f(t)` for `t ∈ T^{κ²}`. -/
def IsSolution (p q f x : ℝ → ℝ) : Prop :=
  IsInD T p x ∧ ∀ t ∈ kappa2 T, L T p q x t = f t

/-- `x` solves `Lx = f` on `[a, b]` (for boundary value problems on `[a, σ²(b)]`): `x^Δ` exists
on `[a, σ(b)]`, and `(p x^Δ)^Δ` exists and `Lx = f` on `[a, b]`. -/
def IsSolutionOn (p q f x : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ t ∈ T, a ≤ t → t ≤ T.σ b → T.DeltaDifferentiableAt x t) ∧
    ∀ t ∈ T, a ≤ t → t ≤ b →
      T.DeltaDifferentiableAt (quasiDeriv T p x) t ∧ L T p q x t = f t

variable {T}

/-- A `Δ`-derivative at `t ∈ T^{κ²}` only depends on values on `T^κ`. -/
theorem _root_.TimeScale.HasDeltaDerivAt.congr_kappa_real {f g : ℝ → ℝ} {f' t : ℝ}
    (h : T.HasDeltaDerivAt f f' t) (ht : t ∈ kappa2 T) (heq : ∀ s ∈ T.kappa, f s = g s) :
    T.HasDeltaDerivAt g f' t :=
  h.congr_of_eventuallyEq
    (by filter_upwards [eventually_mem_kappa ht.1] with s hs using heq s hs) (heq _ ht.2)

/-- `(a x₁ + b x₂)^Δ = a x₁^Δ + b x₂^Δ` on `T^κ`. -/
theorem hasDeltaDerivAt_linear_comb {x₁ x₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : T.DeltaDifferentiableAt x₁ t) (h₂ : T.DeltaDifferentiableAt x₂ t) (a b : ℝ) :
    T.HasDeltaDerivAt (fun s ↦ a * x₁ s + b * x₂ s)
      (a * T.deltaDeriv x₁ t + b * T.deltaDeriv x₂ t) t :=
  (h₁.hasDeltaDerivAt.const_mul a).add (h₂.hasDeltaDerivAt.const_mul b)

theorem quasiDeriv_linear_comb {p x₁ x₂ : ℝ → ℝ} (h₁ : IsInD T p x₁) (h₂ : IsInD T p x₂)
    (a b : ℝ) {t : ℝ} (ht : t ∈ T.kappa) :
    quasiDeriv T p (fun s ↦ a * x₁ s + b * x₂ s) t =
      a * quasiDeriv T p x₁ t + b * quasiDeriv T p x₂ t := by
  unfold quasiDeriv
  rw [(hasDeltaDerivAt_linear_comb (h₁.1 t ht) (h₂.1 t ht) a b).deltaDeriv_eq ht]
  ring

theorem hasDeltaDerivAt_quasiDeriv_linear_comb {p x₁ x₂ : ℝ → ℝ} (h₁ : IsInD T p x₁)
    (h₂ : IsInD T p x₂) (a b : ℝ) {t : ℝ} (ht : t ∈ kappa2 T) :
    T.HasDeltaDerivAt (quasiDeriv T p (fun s ↦ a * x₁ s + b * x₂ s))
      (a * T.deltaDeriv (quasiDeriv T p x₁) t + b * T.deltaDeriv (quasiDeriv T p x₂) t) t :=
  (hasDeltaDerivAt_linear_comb (h₁.3 t ht) (h₂.3 t ht) a b).congr_kappa_real ht
    (fun _ hs ↦ (quasiDeriv_linear_comb h₁ h₂ a b hs).symm)

/-- **Exercise 4.1** (domain). `𝔻` is closed under linear combinations. -/
theorem IsInD.linear_comb {p x₁ x₂ : ℝ → ℝ} (h₁ : IsInD T p x₁) (h₂ : IsInD T p x₂) (a b : ℝ) :
    IsInD T p (fun s ↦ a * x₁ s + b * x₂ s) := by
  obtain ⟨g₁, hg₁, hg₁'⟩ := h₁.4
  obtain ⟨g₂, hg₂, hg₂'⟩ := h₂.4
  refine ⟨fun t ht ↦
      (hasDeltaDerivAt_linear_comb (h₁.1 t ht) (h₂.1 t ht) a b).deltaDifferentiableAt,
    ?_, fun t ht ↦ (hasDeltaDerivAt_quasiDeriv_linear_comb h₁ h₂ a b ht).deltaDifferentiableAt,
    ⟨fun t ↦ a * g₁ t + b * g₂ t, (hg₁.const_mul a).add (hg₂.const_mul b), fun t ht ↦ ?_⟩⟩
  · exact (((continuousOn_const.mul h₁.2).add (continuousOn_const.mul h₂.2))).congr
      (fun t ht ↦ quasiDeriv_linear_comb h₁ h₂ a b ht)
  · rw [(hasDeltaDerivAt_quasiDeriv_linear_comb h₁ h₂ a b ht).deltaDeriv_eq ht.1, hg₁' t ht,
      hg₂' t ht]

/-- **Exercise 4.1.** `L` is linear: `L(a x₁ + b x₂) = a L x₁ + b L x₂` on `T^{κ²}`. -/
theorem L_linear_comb {p q x₁ x₂ : ℝ → ℝ} (h₁ : IsInD T p x₁) (h₂ : IsInD T p x₂) (a b : ℝ)
    {t : ℝ} (ht : t ∈ kappa2 T) :
    L T p q (fun s ↦ a * x₁ s + b * x₂ s) t = a * L T p q x₁ t + b * L T p q x₂ t := by
  unfold L
  rw [(hasDeltaDerivAt_quasiDeriv_linear_comb h₁ h₂ a b ht).deltaDeriv_eq ht.1]
  ring

/-- Linear combinations of solutions of `Lx = f₁`, `Lx = f₂` solve `Lx = a f₁ + b f₂`. -/
theorem IsSolution.linear_comb' {p q f₁ f₂ x₁ x₂ : ℝ → ℝ} (h₁ : IsSolution T p q f₁ x₁)
    (h₂ : IsSolution T p q f₂ x₂) (a b : ℝ) :
    IsSolution T p q (fun s ↦ a * f₁ s + b * f₂ s) (fun s ↦ a * x₁ s + b * x₂ s) :=
  ⟨h₁.1.linear_comb h₂.1 a b, fun t ht ↦ by
    rw [L_linear_comb h₁.1 h₂.1 a b ht, h₁.2 t ht, h₂.2 t ht]⟩

/-- **Exercise 4.1** (superposition). Linear combinations of solutions of `Lx = 0` are
solutions. -/
theorem IsSolution.linear_comb {p q x₁ x₂ : ℝ → ℝ} (h₁ : IsSolution T p q 0 x₁)
    (h₂ : IsSolution T p q 0 x₂) (a b : ℝ) :
    IsSolution T p q 0 (fun s ↦ a * x₁ s + b * x₂ s) := by
  have h := h₁.linear_comb' h₂ a b
  simp only [Pi.zero_apply, mul_zero, add_zero] at h
  exact h

/-- A solution of `Lx = f` minus a solution of `Lx = g` solves `Lx = f - g`. -/
theorem IsSolution.sub {p q f g x y : ℝ → ℝ} (hx : IsSolution T p q f x)
    (hy : IsSolution T p q g y) : IsSolution T p q (f - g) (fun s ↦ x s - y s) := by
  have h := hx.linear_comb' hy 1 (-1)
  have e1 : (fun s ↦ 1 * f s + -1 * g s) = f - g := by funext s; simp; ring
  have e2 : (fun s ↦ 1 * x s + -1 * y s) = fun s ↦ x s - y s := by funext s; ring
  rwa [e1, e2] at h

/-- A solution of `Lx = f` plus a solution of `Lx = 0` solves `Lx = f`. -/
theorem IsSolution.add_homogeneous {p q f x y : ℝ → ℝ} (hx : IsSolution T p q f x)
    (hy : IsSolution T p q 0 y) : IsSolution T p q f (fun s ↦ x s + y s) := by
  have h := hx.linear_comb' hy 1 1
  have e1 : (fun s ↦ 1 * f s + 1 * (0 : ℝ → ℝ) s) = f := by funext s; simp
  have e2 : (fun s ↦ 1 * x s + 1 * y s) = fun s ↦ x s + y s := by funext s; ring
  rwa [e1, e2] at h

/-- Functions in `𝔻` are continuous on `T`. -/
theorem IsInD.continuousOn {p x : ℝ → ℝ} (hx : IsInD T p x) : ContinuousOn x (T : Set ℝ) :=
  T.continuousOn_of_hasDeltaDerivAt (fun t ht ↦ (hx.1 t ht).hasDeltaDerivAt)

/-- Points of `T` below a point of `T^κ` lie in `T^κ`. -/
theorem mem_kappa_of_le {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T.kappa) (hst : s ≤ t) :
    s ∈ T.kappa := by
  rcases hst.lt_or_eq with h | rfl
  · exact T.mem_kappa_of_lt hs (T.kappa_subset ht) h
  · exact ht

/-- A solution on `T` is a solution on `[a, b]` when `b ∈ T^{κ²}`. -/
theorem IsSolution.isSolutionOn {p q f x : ℝ → ℝ} (hx : IsSolution T p q f x) {a b : ℝ}
    (hb : b ∈ kappa2 T) : IsSolutionOn T p q f x a b :=
  ⟨fun t ht _ htb ↦ hx.1.1 t (mem_kappa_of_le ht hb.2 htb),
    fun t ht _ htb ↦ ⟨hx.1.3 t (mem_kappa2_of_le ht hb htb), hx.2 t (mem_kappa2_of_le ht hb htb)⟩⟩

end TimeScale.SelfAdjoint
