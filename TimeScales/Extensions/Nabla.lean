/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Examples
public import TimeScales.Extensions.AlphaDeriv
public import TimeScales.Extensions.Dual

/-!
# Nabla Derivatives (Bohner & Peterson, §8.4, Theorems 8.39–8.41, Definition 8.43)

Taking `α = ρ` in the alpha derivative of §8.3 gives the *nabla derivative* `f^∇` of Atıcı and
Guseinov. We define it this way and prove that it is the delta derivative on the dual time scale
`-T`: `f^∇(t) = -(f ∘ neg)^Δ(-t)`. This duality transports the results of Chapter 1 to the nabla
setting.

## Main definitions

* `TimeScale.HasNablaDerivAt T f f' t`: `f` has nabla derivative `f'` at `t`.
* `TimeScale.nablaDeriv T f t`: the nabla derivative (junk value `0`).
* `TimeScale.IsLdContinuous T f`: ld-continuity (Definition 8.43).

## Main results

* `TimeScale.hasNablaDerivAt_iff_dual`: `f^∇(t) = f'` iff `(f ∘ neg)^Δ(-t) = -f'` on `-T`.
* `TimeScale.HasNablaDerivAt.unique`: uniqueness on `T_κ`.
* Theorem 8.39: `TimeScale.HasNablaDerivAt.continuousWithinAt`,
  `TimeScale.hasNablaDerivAt_of_isLeftScattered`, `TimeScale.hasNablaDerivAt_iff_hasDerivWithinAt`,
  `TimeScale.HasNablaDerivAt.apply_rho`.
* Example 8.40: `TimeScale.hasNablaDerivAt_reals_iff`, `TimeScale.hasNablaDerivAt_integers`.
* Theorem 8.41: `TimeScale.HasNablaDerivAt.add`, `.const_smul`, `.mul`, `.mul'`, `.inv`, `.div`.
* `TimeScale.isLdContinuous_iff_dual`: `f` is ld-continuous iff `f ∘ neg` is rd-continuous on
  `-T`; Exercise 8.44.

## Implementation notes

As for rd-continuity (`TimeScale.IsRdContinuous`), ld-continuity asks for continuity at every
point with `ρ(t) = t`, which includes a right-dense minimum (the book: left-dense points).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace TimeScale

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : TimeScale} {f g : ℝ → E} {f' g' : E} {t : ℝ}

/-! ### The nabla derivative -/

/-- `f` has *nabla derivative* `f'` at `t` (Bohner & Peterson, §8.4): the alpha derivative
with `α = ρ`, i.e. for every `ε > 0`, eventually for `s ∈ T` near `t`,
`‖f(ρ t) - f(s) - (ρ t - s) • f'‖ ≤ ε |ρ t - s|`. -/
def HasNablaDerivAt (T : TimeScale) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  Alpha.HasAlphaDerivAt (T : Set ℝ) T.ρ f f' t

/-- `f` is nabla differentiable at `t`. -/
def NablaDifferentiableAt (T : TimeScale) (f : ℝ → E) (t : ℝ) : Prop :=
  ∃ f', T.HasNablaDerivAt f f' t

/-- The nabla derivative `f^∇(t)` (junk value `0` if `f` is not nabla differentiable at `t`). -/
noncomputable def nablaDeriv (T : TimeScale) (f : ℝ → E) (t : ℝ) : E :=
  open scoped Classical in
  if h : T.NablaDifferentiableAt f t then h.choose else 0

/-- **Duality**: `f` has nabla derivative `f'` at `t` on `T` iff `x ↦ f(-x)` has delta
derivative `-f'` at `-t` on `-T`. -/
theorem hasNablaDerivAt_iff_dual :
    T.HasNablaDerivAt f f' t ↔ T.dual.HasDeltaDerivAt (fun x ↦ f (-x)) (-f') (-t) := by
  unfold HasNablaDerivAt Alpha.HasAlphaDerivAt HasDeltaDerivAt
  refine forall₂_congr fun ε _ ↦ ?_
  rw [eventually_nhdsWithin_dual]
  refine eventually_congr (Eventually.of_forall fun s ↦ ?_)
  have h1 : T.dual.σ (-t) = -T.ρ t := by rw [sigma_dual, neg_neg]
  have h2 : -T.ρ t - -s = -(T.ρ t - s) := by ring
  simp only [h1, neg_neg, h2, abs_neg, neg_smul, smul_neg]

theorem HasNablaDerivAt.of_dual (h : T.dual.HasDeltaDerivAt (fun x ↦ f (-x)) (-f') (-t)) :
    T.HasNablaDerivAt f f' t :=
  hasNablaDerivAt_iff_dual.mpr h

theorem HasNablaDerivAt.dual (h : T.HasNablaDerivAt f f' t) :
    T.dual.HasDeltaDerivAt (fun x ↦ f (-x)) (-f') (-t) :=
  hasNablaDerivAt_iff_dual.mp h

/-- **Duality, the other way**: `f` has delta derivative `f'` at `t` on `T` iff `x ↦ f(-x)` has
nabla derivative `-f'` at `-t` on `-T`. -/
theorem hasDeltaDerivAt_iff_dual :
    T.HasDeltaDerivAt f f' t ↔ T.dual.HasNablaDerivAt (fun x ↦ f (-x)) (-f') (-t) := by
  rw [hasNablaDerivAt_iff_dual, dual_dual]
  simp only [neg_neg]

theorem HasNablaDerivAt.nablaDifferentiableAt (h : T.HasNablaDerivAt f f' t) :
    T.NablaDifferentiableAt f t :=
  ⟨f', h⟩

/-- Points of `T_κ` lie in the interior of `T` relative to `ρ`. -/
theorem kappaSub_subset_alphaInterior : T.kappaSub ⊆ Alpha.alphaInterior (T : Set ℝ) T.ρ := by
  intro t ht
  refine ⟨ht.1, ?_⟩
  by_cases hρ : T.ρ t = t
  · exact Or.inr (T.accPt_of_mem_kappaSub_of_rho_eq ht hρ)
  · exact Or.inl hρ

/-- Uniqueness of the nabla derivative on `T_κ`. -/
theorem HasNablaDerivAt.unique (h1 : T.HasNablaDerivAt f f' t) (h2 : T.HasNablaDerivAt f g' t)
    (ht : t ∈ T.kappaSub) : f' = g' :=
  Alpha.HasAlphaDerivAt.unique h1 h2 (kappaSub_subset_alphaInterior ht)

theorem HasNablaDerivAt.nablaDeriv_eq (h : T.HasNablaDerivAt f f' t) (ht : t ∈ T.kappaSub) :
    T.nablaDeriv f t = f' := by
  have hd : T.NablaDifferentiableAt f t := h.nablaDifferentiableAt
  simp only [nablaDeriv, hd, ↓reduceDIte]
  exact hd.choose_spec.unique h ht

theorem NablaDifferentiableAt.hasNablaDerivAt (h : T.NablaDifferentiableAt f t) :
    T.HasNablaDerivAt f (T.nablaDeriv f t) t := by
  simp only [nablaDeriv, h, ↓reduceDIte]
  exact h.choose_spec

theorem HasNablaDerivAt.congr (h : T.HasNablaDerivAt f f' t) (ht : t ∈ T)
    (heq : ∀ s ∈ T, f s = g s) : T.HasNablaDerivAt g f' t :=
  Alpha.HasAlphaDerivAt.congr h (T.rho_mem ht) heq

/-! ### Theorem 8.39 -/

/-- **Theorem 8.39 (i)**: a nabla differentiable function is continuous. -/
theorem HasNablaDerivAt.continuousWithinAt (h : T.HasNablaDerivAt f f' t) (ht : t ∈ T) :
    ContinuousWithinAt f (T : Set ℝ) t :=
  Alpha.HasAlphaDerivAt.continuousWithinAt h ht

/-- **Theorem 8.39 (iv)**: `f^ρ(t) = f(t) - ν(t) f^∇(t)`. -/
theorem HasNablaDerivAt.apply_rho (h : T.HasNablaDerivAt f f' t) (ht : t ∈ T) :
    f (T.ρ t) = f t - T.ν t • f' := by
  rw [Alpha.HasAlphaDerivAt.apply_alpha h ht, ν, ← neg_sub, neg_smul, ← sub_eq_add_neg]

/-- **Theorem 8.39 (ii)**: if `f` is continuous at a left-scattered `t`, then `f` is nabla
differentiable at `t` with `f^∇(t) = (f(t) - f(ρ t)) / ν(t)`. -/
theorem hasNablaDerivAt_of_isLeftScattered (hls : T.IsLeftScattered t)
    (hf : ContinuousWithinAt f (T : Set ℝ) t) :
    T.HasNablaDerivAt f ((T.ν t)⁻¹ • (f t - f (T.ρ t))) t := by
  have := Alpha.hasAlphaDerivAt_of_ne (α := T.ρ) hls.rho_lt.ne hf
  have e : (T.ν t)⁻¹ • (f t - f (T.ρ t)) = (T.ρ t - t)⁻¹ • (f (T.ρ t) - f t) := by
    rw [ν, ← neg_sub (T.ρ t), inv_neg, neg_smul, ← smul_neg, neg_sub]
  rw [e]
  exact this

/-- **Theorem 8.39 (ii), converse**: at a left-scattered point the nabla derivative is the
backward difference quotient. -/
theorem HasNablaDerivAt.eq_inv_nu_smul_sub (h : T.HasNablaDerivAt f f' t)
    (hls : T.IsLeftScattered t) : f' = (T.ν t)⁻¹ • (f t - f (T.ρ t)) := by
  have hν : T.ν t ≠ 0 := sub_ne_zero.mpr hls.rho_lt.ne'
  rw [h.apply_rho hls.mem, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hν, one_smul]

/-- **Theorem 8.39 (iii)**: at a point with `ρ(t) = t` (in particular at a left-dense point),
`f^∇(t) = f'` iff `f'` is the derivative of `f` within `T` at `t`, i.e. the limit of
`(f(t) - f(s)) / (t - s)` as `s → t` in `T`. -/
theorem hasNablaDerivAt_iff_hasDerivWithinAt (hρ : T.ρ t = t) :
    T.HasNablaDerivAt f f' t ↔ HasDerivWithinAt f f' (T : Set ℝ) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  unfold HasNablaDerivAt Alpha.HasAlphaDerivAt
  refine forall₂_congr fun ε _ ↦ eventually_congr (Eventually.of_forall fun s ↦ ?_)
  rw [hρ]
  have h1 : f t - f s - (t - s) • f' = -((f s - f t) - (s - t) • f') := by
    rw [← neg_sub s t, neg_smul]; abel
  rw [h1, norm_neg, Real.norm_eq_abs, abs_sub_comm]

/-! ### Example 8.40 -/

/-- **Example 8.40** (`T = ℝ`): the nabla derivative is the usual derivative. -/
theorem hasNablaDerivAt_reals_iff : reals.HasNablaDerivAt f f' t ↔ HasDerivAt f f' t := by
  rw [hasNablaDerivAt_iff_hasDerivWithinAt (rho_reals t), coe_reals, hasDerivWithinAt_univ]

/-- **Example 8.40** (`T = ℤ`): the nabla derivative is the backward difference
`∇f(t) = f(t) - f(t - 1)`. -/
theorem hasNablaDerivAt_integers (f : ℝ → E) (n : ℤ) :
    integers.HasNablaDerivAt f (f n - f (n - 1)) n := by
  have := hasNablaDerivAt_of_isLeftScattered (isLeftScattered_integers n)
    (continuousWithinAt_integers f n)
  have hν : integers.ν n = 1 := by rw [ν, rho_integers]; ring
  rwa [hν, inv_one, one_smul, rho_integers] at this

/-! ### Theorem 8.41 -/

/-- **Theorem 8.41 (i)**. -/
theorem HasNablaDerivAt.add (hf : T.HasNablaDerivAt f f' t) (hg : T.HasNablaDerivAt g g' t) :
    T.HasNablaDerivAt (f + g) (f' + g') t :=
  Alpha.HasAlphaDerivAt.add hf hg

/-- **Theorem 8.41 (ii)**. -/
theorem HasNablaDerivAt.const_smul (c : ℝ) (hf : T.HasNablaDerivAt f f' t) :
    T.HasNablaDerivAt (c • f) (c • f') t :=
  Alpha.HasAlphaDerivAt.const_smul c hf

theorem HasNablaDerivAt.neg (hf : T.HasNablaDerivAt f f' t) : T.HasNablaDerivAt (-f) (-f') t :=
  Alpha.HasAlphaDerivAt.neg hf

theorem HasNablaDerivAt.sub (hf : T.HasNablaDerivAt f f' t) (hg : T.HasNablaDerivAt g g' t) :
    T.HasNablaDerivAt (f - g) (f' - g') t :=
  Alpha.HasAlphaDerivAt.sub hf hg

theorem hasNablaDerivAt_const (c : E) : T.HasNablaDerivAt (fun _ ↦ c) 0 t :=
  Alpha.hasAlphaDerivAt_const c

theorem hasNablaDerivAt_id : T.HasNablaDerivAt (fun s : ℝ ↦ s) 1 t :=
  Alpha.hasAlphaDerivAt_id

end NormedSpace

section Ring

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {T : TimeScale} {f g : ℝ → A} {f' g' : A} {t : ℝ}

/-- **Theorem 8.41 (iii)**, first product rule: `(fg)^∇ = f^∇ g + f^ρ g^∇`. -/
theorem HasNablaDerivAt.mul (hf : T.HasNablaDerivAt f f' t) (hg : T.HasNablaDerivAt g g' t)
    (ht : t ∈ T) : T.HasNablaDerivAt (f * g) (f' * g t + f (T.ρ t) * g') t :=
  Alpha.HasAlphaDerivAt.mul' hf hg ht

/-- **Theorem 8.41 (iii)**, second product rule: `(fg)^∇ = f g^∇ + f^∇ g^ρ`. -/
theorem HasNablaDerivAt.mul' (hf : T.HasNablaDerivAt f f' t) (hg : T.HasNablaDerivAt g g' t)
    (ht : t ∈ T) : T.HasNablaDerivAt (f * g) (f' * g (T.ρ t) + f t * g') t :=
  Alpha.HasAlphaDerivAt.mul hf hg ht

end Ring

section Field

variable {𝕂 : Type*} [NormedField 𝕂] [NormedAlgebra ℝ 𝕂]
variable {T : TimeScale} {f g : ℝ → 𝕂} {f' g' : 𝕂} {t : ℝ}

/-- **Theorem 8.41 (iv)**: if `f(t) f^ρ(t) ≠ 0`, then `(1/f)^∇ = -f^∇ / (f f^ρ)`. -/
theorem HasNablaDerivAt.inv (hf : T.HasNablaDerivAt f f' t) (ht : t ∈ T) (hft : f t ≠ 0)
    (hfρ : f (T.ρ t) ≠ 0) :
    T.HasNablaDerivAt (fun s ↦ (f s)⁻¹) (-(f' / (f t * f (T.ρ t)))) t :=
  Alpha.HasAlphaDerivAt.inv hf ht hft hfρ

/-- **Theorem 8.41 (v)** (quotient rule): if `g(t) g^ρ(t) ≠ 0`, then
`(f/g)^∇ = (f^∇ g - f g^∇) / (g g^ρ)`. -/
theorem HasNablaDerivAt.div (hf : T.HasNablaDerivAt f f' t) (hg : T.HasNablaDerivAt g g' t)
    (ht : t ∈ T) (hgt : g t ≠ 0) (hgρ : g (T.ρ t) ≠ 0) :
    T.HasNablaDerivAt (fun s ↦ f s / g s) ((f' * g t - f t * g') / (g t * g (T.ρ t))) t :=
  Alpha.HasAlphaDerivAt.div hf hg ht hgt hgρ

end Field

/-! ### ld-continuity (Definition 8.43) -/

section LdContinuous

variable {α : Type*} [TopologicalSpace α] {T : TimeScale} {f : ℝ → α}

/-- A function `f` is *ld-continuous* on `T` (Bohner & Peterson, Definition 8.43) if it is
continuous within `T` at every point with `ρ(t) = t` (the left-dense points and a minimum) and
has a finite right-sided limit at every right-dense point. -/
structure IsLdContinuous (T : TimeScale) (f : ℝ → α) : Prop where
  /-- Continuity within `T` at every point with `ρ(t) = t`. -/
  continuousWithinAt_of_rho_eq : ∀ t ∈ T, T.ρ t = t → ContinuousWithinAt f (T : Set ℝ) t
  /-- Existence of finite right-sided limits at right-dense points. -/
  exists_right_limit : ∀ t, T.IsRightDense t →
    ∃ l, Tendsto f (𝓝[(T : Set ℝ) ∩ Ioi t] t) (𝓝 l)

/-- Neighborhoods within any set are reflected by negation. -/
theorem map_neg_nhdsWithin (S : Set ℝ) (t : ℝ) :
    Filter.map (fun s : ℝ ↦ -s) (𝓝[S] t) = 𝓝[-S] (-t) := by
  have := (Homeomorph.neg ℝ).isEmbedding.map_nhdsWithin_eq S t
  simpa [Set.image_neg_eq_neg] using this

/-- `f` is ld-continuous on `T` iff `x ↦ f(-x)` is rd-continuous on `-T`. -/
theorem isLdContinuous_iff_dual :
    T.IsLdContinuous f ↔ T.dual.IsRdContinuous (fun x ↦ f (-x)) := by
  have hlim : ∀ t : ℝ, ∀ l : α, Tendsto f (𝓝[(T : Set ℝ) ∩ Ioi t] t) (𝓝 l) ↔
      Tendsto (fun x ↦ f (-x)) (𝓝[(T.dual : Set ℝ) ∩ Iio (-t)] (-t)) (𝓝 l) := by
    intro t l
    have hS : (T.dual : Set ℝ) ∩ Iio (-t) = -((T : Set ℝ) ∩ Ioi t) := by
      ext x; simp
    rw [hS, ← map_neg_nhdsWithin, tendsto_map'_iff]
    simp [Function.comp_def]
  constructor
  · intro hf
    refine ⟨fun x hx hσ ↦ ?_, fun x hld ↦ ?_⟩
    · have hρ : T.ρ (-x) = -x := by rw [sigma_dual] at hσ; linarith
      have := hf.continuousWithinAt_of_rho_eq (-x) hx hρ
      rw [← continuousWithinAt_dual_iff, neg_neg] at this
      exact this
    · obtain ⟨l, hl⟩ := hf.exists_right_limit (-x) (T.isLeftDense_dual.mp hld)
      exact ⟨l, by simpa using (hlim (-x) l).mp hl⟩
  · intro hf
    refine ⟨fun t ht hρ ↦ ?_, fun t hrd ↦ ?_⟩
    · have hσ : T.dual.σ (-t) = -t := by rw [sigma_dual, neg_neg, hρ]
      exact T.continuousWithinAt_dual_iff.mp (hf.continuousWithinAt_of_sigma_eq (-t)
        (by simpa using ht) hσ)
    · obtain ⟨l, hl⟩ := hf.exists_left_limit (-t) (T.isLeftDense_dual.mpr (by simpa using hrd))
      exact ⟨l, (hlim t l).mpr hl⟩

theorem IsLdContinuous.dual (hf : T.IsLdContinuous f) :
    T.dual.IsRdContinuous (fun x ↦ f (-x)) :=
  isLdContinuous_iff_dual.mp hf

/-- `f` is rd-continuous on `T` iff `x ↦ f(-x)` is ld-continuous on `-T`. -/
theorem isRdContinuous_iff_dual :
    T.IsRdContinuous f ↔ T.dual.IsLdContinuous (fun x ↦ f (-x)) := by
  rw [isLdContinuous_iff_dual, dual_dual]
  simp only [neg_neg]

theorem IsLdContinuous.of_continuous (hf : Continuous f) : T.IsLdContinuous f :=
  isLdContinuous_iff_dual.mpr (IsRdContinuous.of_continuous (hf.comp continuous_neg))

theorem IsLdContinuous.comp_continuous {β : Type*} [TopologicalSpace β] (hf : T.IsLdContinuous f)
    {h : α → β} (hh : Continuous h) : T.IsLdContinuous (fun t ↦ h (f t)) :=
  isLdContinuous_iff_dual.mpr (hf.dual.comp_continuous hh)

/-- **Exercise 8.44 (i)**: the backward jump operator `ρ` is ld-continuous. -/
theorem isLdContinuous_rho (T : TimeScale) : T.IsLdContinuous T.ρ := by
  rw [isLdContinuous_iff_dual]
  have := (isRdContinuous_sigma T.dual).neg
  refine this.congr fun x _ ↦ ?_
  simp [sigma_dual]

/-- **Exercise 8.44 (ii)**: `g ∘ ρ` is ld-continuous for every continuous `g : ℝ → α`. -/
theorem isLdContinuous_comp_rho (T : TimeScale) {g : ℝ → α} (hg : Continuous g) :
    T.IsLdContinuous (fun t ↦ g (T.ρ t)) :=
  (isLdContinuous_rho T).comp_continuous hg

/-- **Exercise 8.44 (iii)**: on `T = ℝ`, every continuous function is ld-continuous. -/
theorem isLdContinuous_reals {g : ℝ → α} (hg : Continuous g) : reals.IsLdContinuous g :=
  .of_continuous hg

/-- **Exercise 8.44 (iv)**: if every point of `T` is isolated, then every function is
ld-continuous. -/
theorem isLdContinuous_of_forall_isolated (hT : ∀ t ∈ T, T.IsLeftScattered t ∧
    (T.IsRightScattered t ∨ IsGreatest (T : Set ℝ) t)) (g : ℝ → α) : T.IsLdContinuous g := by
  refine ⟨fun t ht hρ ↦ absurd hρ (hT t ht).1.rho_lt.ne, fun t hrd ↦ ?_⟩
  rcases (hT t hrd.mem).2 with hrs | hmax
  · exact absurd hrd.sigma_eq hrs.lt_sigma.ne'
  · obtain ⟨s, hs, hts⟩ := hrd.exists_gt
    exact absurd (hmax.2 hs) (not_le.mpr hts)

end LdContinuous

end TimeScale
