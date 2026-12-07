/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.System.Picard

/-!
# Existence and uniqueness for linear systems (Bohner & Peterson, Theorem 5.8)

For a finite dimensional real normed space `E`, an rd-continuous `A : ℝ → (E →L[ℝ] E)` with
`I + μ(t) A(t)` invertible on `T^κ`, and rd-continuous `f : ℝ → E`, the initial value problem
`y^Δ = A(t) y + f(t)`, `y(t₀) = y₀` has a unique solution on `T`.

The book obtains Theorem 5.8 as a special case of Theorem 8.20. We prove it directly:

* uniqueness, forward and backward, from local estimates (`TimeScale.Systems.IntSol.eq_zero_fwd`,
  `TimeScale.Systems.IntSol.eq_zero_bwd`);
* forward existence by Picard iteration (`TimeScale.Systems.exists_intSol`);
* backward existence from forward existence and uniqueness: for `a < t₀` the map from the
  value at `a` to the value at `t₀` is linear and injective on `E`, hence onto since `E` is
  finite dimensional.

Vector equations `y^Δ = A(t) y + f(t)` with `A(t)` an `n × n`-matrix and matrix equations
`Y^Δ = A(t) Y` are obtained in `TimeScale.Systems.Matrix.Exponential` by choosing `E` and the operator.

## Main definitions

* `TimeScale.Systems.IsRegressiveOp T A`: `A` is rd-continuous and `I + μ A` is injective on `T^κ`.
* `TimeScale.Systems.IsSolution T A f y`: `y^Δ(t) = A(t) y(t) + f(t)` for all `t ∈ T^κ`.

## Main statements

* `TimeScale.Systems.IsSolution.eq_of_eq` (uniqueness) and `TimeScale.Systems.exists_isSolution` (existence).
-/

@[expose] public section
open Set Filter Topology

namespace TimeScale.Systems

open TimeScale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

variable {T : TimeScale} {A : ℝ → E →L[ℝ] E} {f : ℝ → E}

/-- Regressivity of a linear operator-valued function (Definition 5.5): `A` is rd-continuous
and `I + μ(t) A(t)` is injective (equivalently, in finite dimension, invertible) on `T^κ`. -/
structure IsRegressiveOp (T : TimeScale) (A : ℝ → E →L[ℝ] E) : Prop where
  rdContinuous : T.IsRdContinuous A
  injective : ∀ t ∈ T.kappa, Function.Injective (ContinuousLinearMap.id ℝ E + T.μ t • A t)

/-- `y` solves `y^Δ = A(t) y + f(t)` on `T`: the equation holds at every `t ∈ T^κ`. -/
def IsSolution (T : TimeScale) (A : ℝ → E →L[ℝ] E) (f : ℝ → E) (y : ℝ → E) : Prop :=
  ∀ t ∈ T.kappa, T.HasDeltaDerivAt y (A t (y t) + f t) t

theorem IsSolution.continuousOn {y : ℝ → E} (h : IsSolution T A f y) :
    ContinuousOn y (T : Set ℝ) :=
  T.continuousOn_of_hasDeltaDerivAt h

/-- A solution on `T` is an integral solution from every `a ∈ T`. -/
theorem IsSolution.intSol (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f) {y : ℝ → E}
    (h : IsSolution T A f y) {a : ℝ} (ha : a ∈ T) : IntSol T A f a y :=
  ⟨h.continuousOn, fun t ht _ ↦ by
    rw [T.deltaIntegral_eq_sub_of_hasDeltaDerivAt (rd_integrand hA hf h.continuousOn) h ha ht]
    abel⟩

/-- **Theorem 5.8 (uniqueness).** Two solutions of `y^Δ = A(t) y + f(t)` that agree at one point
`t₀ ∈ T` agree on `T`. -/
theorem IsSolution.eq_of_eq (hA : IsRegressiveOp T A) (hf : T.IsRdContinuous f) {y z : ℝ → E}
    (hy : IsSolution T A f y) (hz : IsSolution T A f z) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (h₀ : y t₀ = z t₀) : ∀ t ∈ T, y t = z t := by
  have hw : ∀ a ∈ T, IntSol T A (fun _ ↦ 0) a (fun s ↦ y s - z s) := fun a ha ↦
    (hy.intSol hA.rdContinuous hf ha).sub hA.rdContinuous hf ha (hz.intSol hA.rdContinuous hf ha)
  intro t ht
  rw [← sub_eq_zero]
  rcases le_total t₀ t with h | h
  · exact (hw t₀ ht₀).eq_zero_fwd hA.rdContinuous ht₀ (sub_eq_zero.mpr h₀) t ht h
  · exact (hw t ht).eq_zero_bwd hA.rdContinuous hA.injective ht ht₀ (sub_eq_zero.mpr h₀) t ht
      le_rfl h

/-- Integral solutions from `a` that agree at `t₀ ≥ a` agree on `[a, ∞)`. -/
theorem IntSol.eq_of_eq (hA : IsRegressiveOp T A) (hf : T.IsRdContinuous f) {a : ℝ}
    (ha : a ∈ T) {y z : ℝ → E} (hy : IntSol T A f a y) (hz : IntSol T A f a z) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) (hat₀ : a ≤ t₀) (h₀ : y t₀ = z t₀) : ∀ t ∈ T, a ≤ t → y t = z t := by
  have hw := hy.sub hA.rdContinuous hf ha hz
  intro t ht hat
  rw [← sub_eq_zero]
  rcases le_total t₀ t with h | h
  · exact (hw.rebase hA.rdContinuous (isRdContinuous_const T 0) ha ht₀ hat₀).eq_zero_fwd
      hA.rdContinuous ht₀ (sub_eq_zero.mpr h₀) t ht h
  · exact hw.eq_zero_bwd hA.rdContinuous hA.injective ha ht₀ (sub_eq_zero.mpr h₀) t ht hat h

section Backward

variable [FiniteDimensional ℝ E]

/-- **Backward existence.** For `a ≤ t₀` in `T` there is an integral solution from `a` with
any prescribed value at `t₀`. -/
theorem exists_intSol_target (hA : IsRegressiveOp T A) (hf : T.IsRdContinuous f) {a t₀ : ℝ}
    (ha : a ∈ T) (ht₀ : t₀ ∈ T) (hat₀ : a ≤ t₀) (y₀ : E) :
    ∃ y, IntSol T A f a y ∧ y t₀ = y₀ := by
  have hA' := hA.rdContinuous
  have h0 : T.IsRdContinuous (fun _ : ℝ ↦ (0 : E)) := isRdContinuous_const T 0
  choose S hS hSa using fun v : E ↦ exists_intSol hA' h0 ha v
  obtain ⟨p, hp, -⟩ := exists_intSol hA' hf ha 0
  -- `S v` agrees with any homogeneous integral solution from `a` with value `v` at `a`.
  have hSeq : ∀ v (z : ℝ → E), IntSol T A (fun _ ↦ 0) a z → z a = v → S v t₀ = z t₀ :=
    fun v z hz hza ↦ (IntSol.eq_of_eq hA h0 ha (hS v) hz ha le_rfl (by rw [hSa, hza])) t₀ ht₀
      hat₀
  let Φ : E →ₗ[ℝ] E :=
    { toFun := fun v ↦ S v t₀
      map_add' := fun v w ↦ by
        have H := (hS v).linear_comb hA' h0 h0 ha (hS w) 1 1
        simp only [one_smul, add_zero] at H
        rw [hSeq (v + w) _ H (by simp only [hSa])]
      map_smul' := fun c v ↦ by
        have H := (hS v).linear_comb hA' h0 h0 ha (hS 0) c 0
        simp only [zero_smul, add_zero, smul_zero] at H
        rw [hSeq (c • v) _ H (by simp only [hSa]), RingHom.id_apply] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have := (hS v).eq_zero_bwd hA' hA.injective ha ht₀ hv a ha le_rfl hat₀
    rwa [hSa] at this
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hinj) (y₀ - p t₀)
  refine ⟨fun s ↦ p s + S v s, hp.add_hom hA' hf ha (hS v), ?_⟩
  change p t₀ + Φ v = y₀
  rw [hv]; abel

/-- **Theorem 5.8 (existence).** The initial value problem `y^Δ = A(t) y + f(t)`, `y(t₀) = y₀`
has a solution on `T`. -/
theorem exists_isSolution (hA : IsRegressiveOp T A) (hf : T.IsRdContinuous f) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) (y₀ : E) : ∃ y, IsSolution T A f y ∧ y t₀ = y₀ := by
  have hA' := hA.rdContinuous
  have hex : ∀ a : ℝ, ∃ z : ℝ → E, a ∈ T → a ≤ t₀ → IntSol T A f a z ∧ z t₀ = y₀ := by
    intro a
    by_cases h : a ∈ T ∧ a ≤ t₀
    · obtain ⟨z, hz⟩ := exists_intSol_target hA hf h.1 ht₀ h.2 y₀
      exact ⟨z, fun _ _ ↦ hz⟩
    · exact ⟨0, fun ha hat ↦ absurd ⟨ha, hat⟩ h⟩
  choose Z hZ using hex
  set y : ℝ → E := fun t ↦ Z (min t t₀) t with hy
  have hmin : ∀ t ∈ T, min t t₀ ∈ T := fun t ht ↦ by
    rcases min_choice t t₀ with h | h <;> rw [h] <;> assumption
  -- All the `Z a` agree with `y` on `[a, ∞)`.
  have hagree : ∀ a ∈ T, a ≤ t₀ → ∀ t ∈ T, a ≤ t → Z a t = y t := by
    intro a ha hat₀ t ht hat
    set a' := min t t₀
    have ha' : a' ∈ T := hmin t ht
    have haa' : a ≤ a' := le_min hat hat₀
    have h1 := ((hZ a ha hat₀).1).rebase hA' hf ha ha' haa'
    have h2 := (hZ a' ha' (min_le_right _ _)).1
    exact IntSol.eq_of_eq hA hf ha' h1 h2 ht₀ (min_le_right _ _)
      (by rw [(hZ a ha hat₀).2, (hZ a' ha' (min_le_right _ _)).2]) t ht (min_le_left _ _)
  refine ⟨y, fun t ht ↦ ?_, ?_⟩
  · have htT := T.kappa_subset ht
    by_cases hex : ∃ a ∈ T, a < t ∧ a ≤ t₀
    · obtain ⟨a, ha, hat, hat₀⟩ := hex
      have hd := ((hZ a ha hat₀).1).hasDeltaDerivAt hA' hf ha htT (Or.inl hat)
      rw [hagree a ha hat₀ t htT hat.le] at hd
      refine hd.congr_of_eventuallyEq ?_
        (hagree a ha hat₀ _ (T.sigma_mem htT) (hat.le.trans (T.le_sigma t)))
      filter_upwards [(eventually_gt_nhds hat).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s has hs using hagree a ha hat₀ s hs has.le
    · push Not at hex
      have htt₀ : t ≤ t₀ := by
        by_contra h
        exact absurd (hex t₀ ht₀ (lt_of_not_ge h)) (lt_irrefl _)
      have hleast : ∀ s ∈ T, t ≤ s := fun s hs ↦ by
        by_contra h
        push Not at h
        exact absurd (hex s hs h) (by linarith [h.le.trans htt₀] : ¬ t₀ < s)
      have hd := ((hZ t htT htt₀).1).hasDeltaDerivAt hA' hf htT htT (Or.inr hleast)
      rw [hagree t htT htt₀ t htT le_rfl] at hd
      exact hd.congr htT fun s hs ↦ hagree t htT htt₀ s hs (hleast s hs)
  · change Z (min t₀ t₀) t₀ = y₀
    rw [min_self]
    exact (hZ t₀ ht₀ le_rfl).2

/-- **Theorem 5.8.** Existence and uniqueness for `y^Δ = A(t) y + f(t)`, `y(t₀) = y₀`. -/
theorem existsUnique_isSolution (hA : IsRegressiveOp T A) (hf : T.IsRdContinuous f) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) (y₀ : E) :
    (∃ y, IsSolution T A f y ∧ y t₀ = y₀) ∧
      ∀ y z, IsSolution T A f y → y t₀ = y₀ → IsSolution T A f z → z t₀ = y₀ →
        ∀ t ∈ T, y t = z t :=
  ⟨exists_isSolution hA hf ht₀ y₀, fun _ _ hy hy₀ hz hz₀ ↦
    hy.eq_of_eq hA hf hz ht₀ (hy₀.trans hz₀.symm)⟩

end Backward

end TimeScale.Systems
