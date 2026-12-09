/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.RdContinuous
public import TimeScales.Nabla.Dual

/-!
# ld-continuous functions (Anderson–Bullock–Erbe–Peterson–Tran, §1)

A function `f : T → ℝ` is *left-dense continuous* (`f ∈ C_ld`) if it is continuous at
left-dense points and its right-sided limits exist (finite) at right-dense points.

As for the nabla derivative, ld-continuity on `T` is rd-continuity of the reflected function
on the dual time scale `-T` (`TimeScale.isLdContinuous_iff_dual`), and the algebraic closure
properties are transported from `TimeScales.RdContinuous`.

As in the library's treatment of `C_rd`, continuity is required at every point with
`ρ(t) = t` (this includes a minimum of `T`, where continuity within `T` is the natural
one-sided requirement).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace TimeScale

/-- Reflection maps one-sided neighborhoods filters to one-sided neighborhoods filters. -/
theorem map_neg_nhdsWithin (s : Set ℝ) (x : ℝ) :
    Filter.map Neg.neg (𝓝[s] x) = 𝓝[Neg.neg ⁻¹' s] (-x) := by
  have := (Homeomorph.neg ℝ).isEmbedding.map_nhdsWithin_eq s x
  simp only [Homeomorph.coe_neg] at this
  rw [this, Set.image_neg_eq_neg]
  rfl

section Defs

variable {α : Type*} [TopologicalSpace α]

/-- A function `f : ℝ → α` is *ld-continuous* (`f ∈ C_ld`) on `T` if it is continuous within
`T` at every point `t ∈ T` with `ρ(t) = t`, and its right-sided limits exist at all
right-dense points (Anderson et al., §1). -/
structure IsLdContinuous (T : TimeScale) (f : ℝ → α) : Prop where
  /-- Continuity within `T` at every point with `ρ(t) = t`. -/
  continuousWithinAt_of_rho_eq : ∀ t ∈ T, T.ρ t = t → ContinuousWithinAt f (T : Set ℝ) t
  /-- Existence of finite right-sided limits at all right-dense points. -/
  exists_right_limit : ∀ t, T.IsRightDense t →
    ∃ l, Tendsto f (𝓝[(T : Set ℝ) ∩ Ioi t] t) (𝓝 l)

variable {T : TimeScale} {f g : ℝ → α}

private theorem preimage_neg_inter_Iio (t : ℝ) :
    Neg.neg ⁻¹' ((T.dual : Set ℝ) ∩ Iio (-t)) = (T : Set ℝ) ∩ Ioi t := by
  ext s
  simp only [Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe, mem_dual, neg_neg,
    Set.mem_Iio, Set.mem_Ioi, neg_lt_neg_iff]

private theorem preimage_neg_dual :
    Neg.neg ⁻¹' (T.dual : Set ℝ) = (T : Set ℝ) := by
  ext s
  simp

theorem continuousWithinAt_dual_iff {t : ℝ} :
    ContinuousWithinAt (fun u ↦ f (-u)) (T.dual : Set ℝ) (-t) ↔
      ContinuousWithinAt f (T : Set ℝ) t := by
  unfold ContinuousWithinAt
  rw [show (fun u ↦ f (-u)) = f ∘ Neg.neg from rfl, ← tendsto_map'_iff, map_neg_nhdsWithin,
    preimage_neg_dual, neg_neg, Function.comp_apply, neg_neg]

omit [TopologicalSpace α] in
theorem tendsto_dual_Iio_iff {t : ℝ} {l : Filter α} :
    Tendsto (fun u ↦ f (-u)) (𝓝[(T.dual : Set ℝ) ∩ Iio (-t)] (-t)) l ↔
      Tendsto f (𝓝[(T : Set ℝ) ∩ Ioi t] t) l := by
  rw [show (fun u ↦ f (-u)) = f ∘ Neg.neg from rfl, ← tendsto_map'_iff, map_neg_nhdsWithin,
    preimage_neg_inter_Iio, neg_neg]

/-- **Duality**: ld-continuity on `T` is rd-continuity of the reflection on `-T`. -/
theorem isLdContinuous_iff_dual :
    T.IsLdContinuous f ↔ T.dual.IsRdContinuous (fun u ↦ f (-u)) := by
  constructor
  · intro hf
    refine ⟨fun u hu hσ ↦ ?_, fun u hld ↦ ?_⟩
    · rw [← neg_neg u, continuousWithinAt_dual_iff]
      refine hf.continuousWithinAt_of_rho_eq _ hu ?_
      rw [sigma_dual] at hσ
      linarith
    · rw [← neg_neg u] at hld ⊢
      rw [isLeftDense_dual_iff] at hld
      obtain ⟨l, hl⟩ := hf.exists_right_limit _ hld
      exact ⟨l, tendsto_dual_Iio_iff.mpr hl⟩
  · intro hf
    refine ⟨fun t ht hρ ↦ ?_, fun t hrd ↦ ?_⟩
    · rw [← continuousWithinAt_dual_iff]
      exact hf.continuousWithinAt_of_sigma_eq _ (by simpa using ht) (by rw [sigma_neg_dual, hρ])
    · obtain ⟨l, hl⟩ := hf.exists_left_limit _ ((T.isLeftDense_dual_iff).mpr hrd)
      exact ⟨l, tendsto_dual_Iio_iff.mp hl⟩

theorem IsLdContinuous.dual (hf : T.IsLdContinuous f) :
    T.dual.IsRdContinuous (fun u ↦ f (-u)) :=
  isLdContinuous_iff_dual.mp hf

theorem IsLdContinuous.of_dual (hf : T.dual.IsRdContinuous (fun u ↦ f (-u))) :
    T.IsLdContinuous f :=
  isLdContinuous_iff_dual.mpr hf

/-- An rd-continuous function on `-T` gives an ld-continuous function on `T`. -/
theorem IsRdContinuous.ldContinuous_neg {g : ℝ → α} (hg : T.dual.IsRdContinuous g) :
    T.IsLdContinuous (fun t ↦ g (-t)) :=
  IsLdContinuous.of_dual (by simpa using hg)

theorem IsLdContinuous.of_continuous (h : Continuous f) : T.IsLdContinuous f :=
  IsLdContinuous.of_dual (IsRdContinuous.of_continuous (h.comp continuous_neg))

theorem IsLdContinuous.of_continuousOn (h : ContinuousOn f (T : Set ℝ)) :
    T.IsLdContinuous f :=
  IsLdContinuous.of_dual (IsRdContinuous.of_continuousOn
    (h.comp continuous_neg.continuousOn (fun u hu ↦ by simpa using hu)))

theorem isLdContinuous_const (T : TimeScale) (c : α) : T.IsLdContinuous (fun _ ↦ c) :=
  IsLdContinuous.of_continuous continuous_const

theorem isLdContinuous_id (T : TimeScale) : T.IsLdContinuous (fun t : ℝ ↦ t) :=
  IsLdContinuous.of_continuous continuous_id

theorem IsLdContinuous.congr (hf : T.IsLdContinuous f) (heq : ∀ t ∈ T, f t = g t) :
    T.IsLdContinuous g :=
  IsLdContinuous.of_dual (hf.dual.congr fun u hu ↦ heq (-u) hu)

theorem IsLdContinuous.comp_continuous {β : Type*} [TopologicalSpace β]
    (hf : T.IsLdContinuous f) {h : α → β} (hh : Continuous h) :
    T.IsLdContinuous (fun t ↦ h (f t)) :=
  IsLdContinuous.of_dual (hf.dual.comp_continuous hh)

theorem IsLdContinuous.add {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {f g : ℝ → E} (hf : T.IsLdContinuous f) (hg : T.IsLdContinuous g) :
    T.IsLdContinuous (fun t ↦ f t + g t) :=
  IsLdContinuous.of_dual (hf.dual.add hg.dual)

theorem IsLdContinuous.neg {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousNeg E]
    {f : ℝ → E} (hf : T.IsLdContinuous f) : T.IsLdContinuous (fun t ↦ -f t) :=
  IsLdContinuous.of_dual hf.dual.neg

theorem IsLdContinuous.sub {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousSub E]
    {f g : ℝ → E} (hf : T.IsLdContinuous f) (hg : T.IsLdContinuous g) :
    T.IsLdContinuous (fun t ↦ f t - g t) :=
  IsLdContinuous.of_dual (hf.dual.sub hg.dual)

theorem IsLdContinuous.mul {R : Type*} [Mul R] [TopologicalSpace R] [ContinuousMul R]
    {f g : ℝ → R} (hf : T.IsLdContinuous f) (hg : T.IsLdContinuous g) :
    T.IsLdContinuous (fun t ↦ f t * g t) :=
  IsLdContinuous.of_dual (hf.dual.mul hg.dual)

theorem IsLdContinuous.smul {R E : Type*} [SMul R E] [TopologicalSpace R] [TopologicalSpace E]
    [ContinuousSMul R E] {c : ℝ → R} {f : ℝ → E}
    (hc : T.IsLdContinuous c) (hf : T.IsLdContinuous f) :
    T.IsLdContinuous (fun t ↦ c t • f t) :=
  IsLdContinuous.of_dual (hc.dual.smul hf.dual)

theorem IsLdContinuous.const_mul {R : Type*} [Mul R] [TopologicalSpace R] [ContinuousMul R]
    {f : ℝ → R} (c : R) (hf : T.IsLdContinuous f) : T.IsLdContinuous (fun t ↦ c * f t) :=
  IsLdContinuous.of_dual (hf.dual.const_mul c)

theorem IsLdContinuous.norm {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} (hf : T.IsLdContinuous f) : T.IsLdContinuous (fun t ↦ ‖f t‖) :=
  IsLdContinuous.of_dual hf.dual.norm

/-- The backward graininess `ν` is ld-continuous. -/
theorem isLdContinuous_nu (T : TimeScale) : T.IsLdContinuous T.ν :=
  IsLdContinuous.of_dual (T.dual.isRdContinuous_mu.congr fun u _ ↦ mu_dual T u)

/-- The backward jump operator `ρ` is ld-continuous. -/
theorem isLdContinuous_rho (T : TimeScale) : T.IsLdContinuous T.ρ := by
  have h := (isLdContinuous_id T).sub (isLdContinuous_nu T)
  refine h.congr fun t _ ↦ ?_
  rw [rho_eq_sub_nu]

/-- If `f` is ld-continuous then so is the composition `f ∘ ρ`. -/
theorem IsLdContinuous.rhoComp {f : ℝ → α} (hf : T.IsLdContinuous f) :
    T.IsLdContinuous (fun t ↦ f (T.ρ t)) := by
  have := hf.dual.sigmaComp
  refine IsLdContinuous.of_dual ?_
  refine this.congr fun u _ ↦ ?_
  simp only [sigmaComp, sigma_dual, neg_neg]

end Defs

end TimeScale
