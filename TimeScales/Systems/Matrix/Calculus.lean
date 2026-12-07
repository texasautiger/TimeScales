/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.System.Existence
public import Mathlib.Analysis.Matrix.Normed

/-!
# Differentiation of matrix-valued functions (Bohner & Peterson, §5.1, first part)

Matrices have entries in `𝕂` (`ℝ` or `ℂ`, an `RCLike` field), and `A*` is the conjugate
transpose `Aᴴ`.

## Main definitions

* `TimeScale.Systems.HasMDerivAt T A A' t` (Definition 5.1): `A` is `Δ`-differentiable at `t` with
  derivative `A'`, entrywise.

## Main statements

* `TimeScale.Systems.isRdContinuous_matrix_iff` (Definition 5.1): a matrix-valued function is rd-continuous
  iff each entry is.
* `TimeScale.Systems.HasMDerivAt.sigma` (Theorem 5.2): `A^σ = A + μ A^Δ`.
* `TimeScale.Systems.HasMDerivAt.add`, `.const_smul`, `.mul`, `.mul'`, `.inv`, `.inv'`, `.mul_inv`,
  `.mul_inv'` (Theorem 5.3 and Exercise 5.4).
* `TimeScale.Systems.HasMDerivAt.conjTranspose` (Exercise 5.16).
* `TimeScale.Systems.hasMDerivAt_iff`: with the entrywise sup norm, `HasMDerivAt` is the `Δ`-derivative of
  `TimeScales` for the normed space of matrices.

## Implementation notes

The book states Theorem 5.3 (iv) and (v) "if `A A^σ` is invertible"; that `A⁻¹` is then
`Δ`-differentiable is part of the claim. We prove it from `A⁻¹ = (det A)⁻¹ adj A`, and obtain
the formulas from the product rule and uniqueness of the `Δ`-derivative, so (iv) and (v) are
stated at points of `T^κ`.
-/

@[expose] public section
open Set Filter Topology Matrix

namespace TimeScale.Systems

open TimeScale

/-! ### General facts about `Δ`-derivatives -/

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {T : TimeScale} {t : ℝ}

/-- `Δ`-derivatives commute with continuous linear maps. -/
theorem _root_.TimeScale.HasDeltaDerivAt.clm_comp {f : ℝ → E} {f' : E} (L : E →L[ℝ] F)
    (h : T.HasDeltaDerivAt f f' t) : T.HasDeltaDerivAt (fun s ↦ L (f s)) (L f') t := by
  intro ε hε
  have hL : 0 < ‖L‖ + 1 := by positivity
  filter_upwards [h (ε / (‖L‖ + 1)) (by positivity)] with s hs
  calc ‖(L (f (T.σ t)) - L (f s)) - (T.σ t - s) • L f'‖
      = ‖L ((f (T.σ t) - f s) - (T.σ t - s) • f')‖ := by simp only [map_sub, map_smul]
    _ ≤ ‖L‖ * ‖(f (T.σ t) - f s) - (T.σ t - s) • f'‖ := L.le_opNorm _
    _ ≤ (‖L‖ + 1) * (ε / (‖L‖ + 1) * |T.σ t - s|) :=
        mul_le_mul (by linarith) hs (norm_nonneg _) hL.le
    _ = ε * |T.σ t - s| := by field_simp

/-- The `Δ`-derivative of a finite sum. -/
theorem hasDeltaDerivAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} {f' : ι → E}
    (h : ∀ i ∈ s, T.HasDeltaDerivAt (f i) (f' i) t) :
    T.HasDeltaDerivAt (fun r ↦ ∑ i ∈ s, f i r) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hasDeltaDerivAt_const T (0 : E) t
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- A function into a finite product has a `Δ`-derivative iff each component has. -/
theorem hasDeltaDerivAt_pi {ι : Type*} [Fintype ι] {f : ℝ → ι → F} {f' : ι → F} :
    T.HasDeltaDerivAt f f' t ↔ ∀ i, T.HasDeltaDerivAt (fun s ↦ f s i) (f' i) t := by
  constructor
  · intro h i
    exact h.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ F) i)
  · intro h ε hε
    filter_upwards [Filter.eventually_all.mpr fun i ↦ h i ε hε] with s hs
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by simpa using hs i

end General

section Scalar

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale} {t : ℝ}

theorem deltaDifferentiableAt_const (c : 𝕂) : T.DeltaDifferentiableAt (fun _ ↦ c) t :=
  (hasDeltaDerivAt_const T c t).deltaDifferentiableAt

theorem _root_.TimeScale.DeltaDifferentiableAt.add' {f g : ℝ → 𝕂} (hf : T.DeltaDifferentiableAt f t)
    (hg : T.DeltaDifferentiableAt g t) : T.DeltaDifferentiableAt (fun s ↦ f s + g s) t :=
  (hf.hasDeltaDerivAt.add hg.hasDeltaDerivAt).deltaDifferentiableAt

theorem _root_.TimeScale.DeltaDifferentiableAt.mul' {f g : ℝ → 𝕂} (hf : T.DeltaDifferentiableAt f t)
    (hg : T.DeltaDifferentiableAt g t) (ht : t ∈ T) :
    T.DeltaDifferentiableAt (fun s ↦ f s * g s) t :=
  (hf.hasDeltaDerivAt.mul hg.hasDeltaDerivAt ht).deltaDifferentiableAt

theorem deltaDifferentiableAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → 𝕂}
    (h : ∀ i ∈ s, T.DeltaDifferentiableAt (f i) t) :
    T.DeltaDifferentiableAt (fun r ↦ ∑ i ∈ s, f i r) t :=
  (hasDeltaDerivAt_finset_sum s fun i hi ↦ (h i hi).hasDeltaDerivAt).deltaDifferentiableAt

theorem deltaDifferentiableAt_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → 𝕂}
    (ht : t ∈ T) (h : ∀ i ∈ s, T.DeltaDifferentiableAt (f i) t) :
    T.DeltaDifferentiableAt (fun r ↦ ∏ i ∈ s, f i r) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using deltaDifferentiableAt_const (T := T) (t := t) (1 : 𝕂)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul'
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) ht

end Scalar

/-! ### Matrix-valued functions -/

variable {𝕂 : Type*} [RCLike 𝕂] {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
variable {T : TimeScale} {t : ℝ}

/-- **Definition 5.1.** `A` has `Δ`-derivative `A'` at `t`: each entry `a_ij` of `A` has
`Δ`-derivative `a'_ij`. -/
def HasMDerivAt (T : TimeScale) (A : ℝ → Matrix m n 𝕂) (A' : Matrix m n 𝕂) (t : ℝ) : Prop :=
  ∀ i j, T.HasDeltaDerivAt (fun s ↦ A s i j) (A' i j) t

/-- **Definition 5.1.** A matrix-valued function is rd-continuous iff each entry is. -/
theorem isRdContinuous_matrix_iff {A : ℝ → Matrix m n 𝕂} :
    T.IsRdContinuous A ↔ ∀ i j, T.IsRdContinuous (fun s ↦ A s i j) := by
  constructor
  · intro h i j
    exact h.comp_continuous ((continuous_apply j).comp (continuous_apply i))
  · intro h
    refine ⟨fun s hs hσ ↦ ?_, fun s hld ↦ ?_⟩
    · exact continuousWithinAt_pi.mpr fun i ↦ continuousWithinAt_pi.mpr fun j ↦
        (h i j).continuousWithinAt_of_sigma_eq s hs hσ
    · choose l hl using fun i j ↦ (h i j).exists_left_limit s hld
      exact ⟨Matrix.of l, tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hl i j⟩

open scoped Matrix.Norms.Elementwise in
/-- With the entrywise sup norm, `HasMDerivAt` is the `Δ`-derivative in the normed space of
matrices. -/
theorem hasMDerivAt_iff {A : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂} :
    HasMDerivAt T A A' t ↔ T.HasDeltaDerivAt A A' t := by
  constructor
  · intro h ε hε
    filter_upwards [Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
      h i j ε hε] with s hs
    exact (Matrix.norm_le_iff (by positivity)).mpr fun i j ↦ by simpa using hs i j
  · intro h i j ε hε
    filter_upwards [h ε hε] with s hs
    refine le_trans ?_ hs
    have := Matrix.norm_apply_le_norm ((A (T.σ t) - A s) - (T.σ t - s) • A') (i := i) (j := j)
    simpa using this

theorem HasMDerivAt.continuousWithinAt {A : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂}
    (h : HasMDerivAt T A A' t) (ht : t ∈ T) : ContinuousWithinAt A (T : Set ℝ) t :=
  continuousWithinAt_pi.mpr fun i ↦ continuousWithinAt_pi.mpr fun j ↦
    (h i j).continuousWithinAt ht

/-- **Theorem 5.2.** `A(σ(t)) = A(t) + μ(t) A^Δ(t)`. -/
theorem HasMDerivAt.sigma {A : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂}
    (h : HasMDerivAt T A A' t) (ht : t ∈ T) : A (T.σ t) = A t + T.μ t • A' := by
  ext i j
  simpa only [Matrix.add_apply, Matrix.smul_apply] using (h i j).apply_sigma ht

/-- Uniqueness of the `Δ`-derivative on `T^κ`. -/
theorem HasMDerivAt.unique {A : ℝ → Matrix m n 𝕂} {A₁ A₂ : Matrix m n 𝕂}
    (h₁ : HasMDerivAt T A A₁ t) (h₂ : HasMDerivAt T A A₂ t) (ht : t ∈ T.kappa) : A₁ = A₂ := by
  ext i j
  exact (h₁ i j).unique (h₂ i j) ht

theorem hasMDerivAt_const (C : Matrix m n 𝕂) : HasMDerivAt T (fun _ ↦ C) 0 t := fun i j ↦
  hasDeltaDerivAt_const T (C i j) t

theorem HasMDerivAt.congr_of_eventuallyEq {A B : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂}
    (h : HasMDerivAt T A A' t) (heq : A =ᶠ[𝓝[(T : Set ℝ)] t] B) (hσ : A (T.σ t) = B (T.σ t)) :
    HasMDerivAt T B A' t := fun i j ↦
  (h i j).congr_of_eventuallyEq (heq.mono fun _ hs ↦ by simp only [hs]) (by simp only [hσ])

/-- **Theorem 5.3 (i).** `(A + B)^Δ = A^Δ + B^Δ`. -/
theorem HasMDerivAt.add {A B : ℝ → Matrix m n 𝕂} {A' B' : Matrix m n 𝕂}
    (hA : HasMDerivAt T A A' t) (hB : HasMDerivAt T B B' t) :
    HasMDerivAt T (fun s ↦ A s + B s) (A' + B') t := fun i j ↦ (hA i j).add (hB i j)

theorem HasMDerivAt.sub {A B : ℝ → Matrix m n 𝕂} {A' B' : Matrix m n 𝕂}
    (hA : HasMDerivAt T A A' t) (hB : HasMDerivAt T B B' t) :
    HasMDerivAt T (fun s ↦ A s - B s) (A' - B') t := fun i j ↦ (hA i j).sub (hB i j)

theorem HasMDerivAt.neg {A : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂}
    (hA : HasMDerivAt T A A' t) : HasMDerivAt T (fun s ↦ -A s) (-A') t := fun i j ↦
  (hA i j).neg

/-- **Theorem 5.3 (ii).** `(α A)^Δ = α A^Δ` for a constant `α`. -/
theorem HasMDerivAt.const_smul {A : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂} (α : 𝕂)
    (hA : HasMDerivAt T A A' t) : HasMDerivAt T (fun s ↦ α • A s) (α • A') t := fun i j ↦
  (hA i j).const_mul α

/-- **Theorem 5.3 (iii), second form.** `(A B)^Δ = A^Δ B + A^σ B^Δ`. -/
theorem HasMDerivAt.mul {A : ℝ → Matrix m n 𝕂} {B : ℝ → Matrix n p 𝕂} {A' : Matrix m n 𝕂}
    {B' : Matrix n p 𝕂} (hA : HasMDerivAt T A A' t) (hB : HasMDerivAt T B B' t) (ht : t ∈ T) :
    HasMDerivAt T (fun s ↦ A s * B s) (A' * B t + A (T.σ t) * B') t := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact hasDeltaDerivAt_finset_sum _ fun k _ ↦ (hA i k).mul (hB k j) ht

/-- **Theorem 5.3 (iii), first form.** `(A B)^Δ = A B^Δ + A^Δ B^σ`. -/
theorem HasMDerivAt.mul' {A : ℝ → Matrix m n 𝕂} {B : ℝ → Matrix n p 𝕂} {A' : Matrix m n 𝕂}
    {B' : Matrix n p 𝕂} (hA : HasMDerivAt T A A' t) (hB : HasMDerivAt T B B' t) (ht : t ∈ T) :
    HasMDerivAt T (fun s ↦ A s * B s) (A t * B' + A' * B (T.σ t)) t := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact hasDeltaDerivAt_finset_sum _ fun k _ ↦ (hA i k).mul' (hB k j) ht

/-- Product with a constant matrix on the left. -/
theorem HasMDerivAt.const_mul {B : ℝ → Matrix n p 𝕂} {B' : Matrix n p 𝕂} (C : Matrix m n 𝕂)
    (hB : HasMDerivAt T B B' t) (ht : t ∈ T) : HasMDerivAt T (fun s ↦ C * B s) (C * B') t := by
  have h := (hasMDerivAt_const (T := T) (t := t) C).mul hB ht
  simpa only [Matrix.zero_mul, zero_add] using h

/-- Product with a constant matrix on the right. -/
theorem HasMDerivAt.mul_const {A : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂} (C : Matrix n p 𝕂)
    (hA : HasMDerivAt T A A' t) (ht : t ∈ T) : HasMDerivAt T (fun s ↦ A s * C) (A' * C) t := by
  have h := hA.mul (hasMDerivAt_const (T := T) (t := t) C) ht
  simpa only [Matrix.mul_zero, add_zero] using h

/-- **Exercise 5.16.** `(A*)^Δ = (A^Δ)*`. -/
theorem HasMDerivAt.conjTranspose {A : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂}
    (hA : HasMDerivAt T A A' t) : HasMDerivAt T (fun s ↦ (A s)ᴴ) A'ᴴ t := by
  intro i j
  have h := (hA j i).clm_comp (RCLike.conjCLE (K := 𝕂)).toContinuousLinearMap
  simpa only [Matrix.conjTranspose_apply, ContinuousLinearEquiv.coe_coe, RCLike.conjCLE_apply,
    RCLike.star_def] using h

/-! ### Determinants and inverses -/

/-- The determinant of an entrywise `Δ`-differentiable matrix function is `Δ`-differentiable. -/
theorem deltaDifferentiableAt_det [DecidableEq n] {A : ℝ → Matrix n n 𝕂} (ht : t ∈ T)
    (h : ∀ i j, T.DeltaDifferentiableAt (fun s ↦ A s i j) t) :
    T.DeltaDifferentiableAt (fun s ↦ (A s).det) t := by
  simp only [Matrix.det_apply']
  exact deltaDifferentiableAt_finset_sum _ fun σ _ ↦
    (deltaDifferentiableAt_const _).mul'
      (deltaDifferentiableAt_finset_prod _ ht fun i _ ↦ h (σ i) i) ht

theorem deltaDifferentiableAt_adjugate [DecidableEq n] {A : ℝ → Matrix n n 𝕂} (ht : t ∈ T)
    (h : ∀ i j, T.DeltaDifferentiableAt (fun s ↦ A s i j) t) (i j : n) :
    T.DeltaDifferentiableAt (fun s ↦ (A s).adjugate i j) t := by
  simp only [Matrix.adjugate_apply]
  refine deltaDifferentiableAt_det ht fun k l ↦ ?_
  by_cases hk : k = j
  · simp only [Matrix.updateRow_apply, hk, ite_true]
    exact deltaDifferentiableAt_const _
  · simp only [Matrix.updateRow_apply, hk, ite_false]
    exact h k l

/-- The inverse of an entrywise `Δ`-differentiable matrix function that is invertible at `t`
and `σ(t)` is `Δ`-differentiable at `t`. -/
theorem deltaDifferentiableAt_inv [DecidableEq n] {A : ℝ → Matrix n n 𝕂} (ht : t ∈ T)
    (h : ∀ i j, T.DeltaDifferentiableAt (fun s ↦ A s i j) t) (h₁ : IsUnit (A t))
    (h₂ : IsUnit (A (T.σ t))) (i j : n) :
    T.DeltaDifferentiableAt (fun s ↦ (A s)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  have hd := (deltaDifferentiableAt_det ht h).hasDeltaDerivAt
  have h1 : (A t).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp h₁).ne_zero
  have h2 : (A (T.σ t)).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp h₂).ne_zero
  exact (hd.inv ht h1 h2).deltaDifferentiableAt.mul' (deltaDifferentiableAt_adjugate ht h i j) ht

theorem HasMDerivAt.exists_inv [DecidableEq n] {A : ℝ → Matrix n n 𝕂} {A' : Matrix n n 𝕂}
    (hA : HasMDerivAt T A A' t) (ht : t ∈ T) (h₁ : IsUnit (A t)) (h₂ : IsUnit (A (T.σ t))) :
    ∃ B', HasMDerivAt T (fun s ↦ (A s)⁻¹) B' t := by
  choose B' hB' using fun i j ↦ deltaDifferentiableAt_inv ht
    (fun k l ↦ (hA k l).deltaDifferentiableAt) h₁ h₂ i j
  exact ⟨Matrix.of B', fun i j ↦ hB' i j⟩

/-- `A(s) A(s)⁻¹ = I` for `s ∈ T` near `t`. -/
theorem HasMDerivAt.eventually_mul_inv [DecidableEq n] {A : ℝ → Matrix n n 𝕂}
    {A' : Matrix n n 𝕂} (hA : HasMDerivAt T A A' t) (ht : t ∈ T) (h₁ : IsUnit (A t)) :
    ∀ᶠ s in 𝓝[(T : Set ℝ)] t, A s * (A s)⁻¹ = 1 ∧ (A s)⁻¹ * A s = 1 := by
  have hc : ContinuousWithinAt (fun s ↦ (A s).det) (T : Set ℝ) t :=
    (deltaDifferentiableAt_det ht fun k l ↦ (hA k l).deltaDifferentiableAt).hasDeltaDerivAt
      |>.continuousWithinAt ht
  have h1 : (A t).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp h₁).ne_zero
  filter_upwards [hc.eventually_ne h1] with s hs
  have hu : IsUnit (A s).det := isUnit_iff_ne_zero.mpr hs
  exact ⟨Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩

/-- **Theorem 5.3 (iv), first form.** `(A⁻¹)^Δ = -(A^σ)⁻¹ A^Δ A⁻¹`. -/
theorem HasMDerivAt.inv [DecidableEq n] {A : ℝ → Matrix n n 𝕂} {A' : Matrix n n 𝕂}
    (hA : HasMDerivAt T A A' t) (ht : t ∈ T.kappa) (h₁ : IsUnit (A t))
    (h₂ : IsUnit (A (T.σ t))) :
    HasMDerivAt T (fun s ↦ (A s)⁻¹) (-(A (T.σ t))⁻¹ * A' * (A t)⁻¹) t := by
  have htT := T.kappa_subset ht
  obtain ⟨B', hB'⟩ := hA.exists_inv htT h₁ h₂
  have hprod := hA.mul hB' htT
  have hone : HasMDerivAt T (fun s ↦ A s * (A s)⁻¹) 0 t :=
    (hasMDerivAt_const (T := T) (t := t) (1 : Matrix n n 𝕂)).congr_of_eventuallyEq
      ((hA.eventually_mul_inv htT h₁).mono fun s hs ↦ hs.1.symm)
      (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h₂)).symm
  have heq := hprod.unique hone ht
  have hB : B' = -(A (T.σ t))⁻¹ * A' * (A t)⁻¹ := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp h₂
    have : A (T.σ t) * B' = -(A' * (A t)⁻¹) := eq_neg_of_add_eq_zero_right heq
    calc B' = (A (T.σ t))⁻¹ * (A (T.σ t) * B') := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = -(A (T.σ t))⁻¹ * A' * (A t)⁻¹ := by
          rw [this, Matrix.mul_neg]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
  rwa [hB] at hB'

/-- **Theorem 5.3 (iv), second form.** `(A⁻¹)^Δ = -A⁻¹ A^Δ (A^σ)⁻¹`. -/
theorem HasMDerivAt.inv' [DecidableEq n] {A : ℝ → Matrix n n 𝕂} {A' : Matrix n n 𝕂}
    (hA : HasMDerivAt T A A' t) (ht : t ∈ T.kappa) (h₁ : IsUnit (A t))
    (h₂ : IsUnit (A (T.σ t))) :
    HasMDerivAt T (fun s ↦ (A s)⁻¹) (-(A t)⁻¹ * A' * (A (T.σ t))⁻¹) t := by
  have htT := T.kappa_subset ht
  obtain ⟨B', hB'⟩ := hA.exists_inv htT h₁ h₂
  have hprod := hA.mul' hB' htT
  have hone : HasMDerivAt T (fun s ↦ A s * (A s)⁻¹) 0 t :=
    (hasMDerivAt_const (T := T) (t := t) (1 : Matrix n n 𝕂)).congr_of_eventuallyEq
      ((hA.eventually_mul_inv htT h₁).mono fun s hs ↦ hs.1.symm)
      (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h₂)).symm
  have heq := hprod.unique hone ht
  have hB : B' = -(A t)⁻¹ * A' * (A (T.σ t))⁻¹ := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp h₁
    have : A t * B' = -(A' * (A (T.σ t))⁻¹) := eq_neg_of_add_eq_zero_left heq
    calc B' = (A t)⁻¹ * (A t * B') := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = -(A t)⁻¹ * A' * (A (T.σ t))⁻¹ := by
          rw [this, Matrix.mul_neg]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
  rwa [hB] at hB'

/-- **Theorem 5.3 (v), first form.** `(A B⁻¹)^Δ = (A^Δ - A B⁻¹ B^Δ)(B^σ)⁻¹`. -/
theorem HasMDerivAt.mul_inv [DecidableEq n] {A : ℝ → Matrix m n 𝕂} {B : ℝ → Matrix n n 𝕂}
    {A' : Matrix m n 𝕂} {B' : Matrix n n 𝕂} (hA : HasMDerivAt T A A' t)
    (hB : HasMDerivAt T B B' t) (ht : t ∈ T.kappa) (h₁ : IsUnit (B t))
    (h₂ : IsUnit (B (T.σ t))) :
    HasMDerivAt T (fun s ↦ A s * (B s)⁻¹) ((A' - A t * (B t)⁻¹ * B') * (B (T.σ t))⁻¹) t := by
  have h := hA.mul' (hB.inv' ht h₁ h₂) (T.kappa_subset ht)
  convert h using 1
  simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

/-- **Theorem 5.3 (v), second form.** `(A B⁻¹)^Δ = (A^Δ - (A B⁻¹)^σ B^Δ) B⁻¹`. -/
theorem HasMDerivAt.mul_inv' [DecidableEq n] {A : ℝ → Matrix m n 𝕂} {B : ℝ → Matrix n n 𝕂}
    {A' : Matrix m n 𝕂} {B' : Matrix n n 𝕂} (hA : HasMDerivAt T A A' t)
    (hB : HasMDerivAt T B B' t) (ht : t ∈ T.kappa) (h₁ : IsUnit (B t))
    (h₂ : IsUnit (B (T.σ t))) :
    HasMDerivAt T (fun s ↦ A s * (B s)⁻¹)
      ((A' - A (T.σ t) * (B (T.σ t))⁻¹ * B') * (B t)⁻¹) t := by
  have h := hA.mul (hB.inv ht h₁ h₂) (T.kappa_subset ht)
  convert h using 1
  simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

end TimeScale.Systems
