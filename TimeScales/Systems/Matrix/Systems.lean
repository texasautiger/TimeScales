/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Matrix.Regressive

/-!
# Vector and matrix linear systems (Bohner & Peterson, (5.1), (5.3), Theorem 5.8)

## Main definitions

* `TimeScale.Systems.IsVSolution T A f y`: `y : ℝ → (n → 𝕂)` solves `y^Δ = A(t) y + f(t)` on `T^κ`.
* `TimeScale.Systems.IsMSolution T A Y`: `Y : ℝ → Matrix n m 𝕂` solves `Y^Δ = A(t) Y` on `T^κ`.

## Main statements

* `TimeScale.Systems.existsUnique_vSolution` (Theorem 5.8).
* `TimeScale.Systems.existsUnique_mSolution` (the matrix initial value problem (5.3)).
* `TimeScale.Systems.HasMDerivAt.mulVec`: the product rule for `M(t) v(t)`.

Both are obtained from the abstract `TimeScale.Systems.existsUnique_isSolution`, with `E = n → 𝕂` and the
operator `v ↦ A(t) v`, and with `E = Matrix n m 𝕂` (entrywise sup norm) and `Y ↦ A(t) Y`.
-/

@[expose] public section
open Set Filter Topology Matrix

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
variable {T : TimeScale} {t : ℝ}

/-! ### The vector equation -/

/-- `v ↦ M v` as a continuous `ℝ`-linear map. -/
noncomputable def mulVecCLM (M : Matrix n n 𝕂) : (n → 𝕂) →L[ℝ] (n → 𝕂) :=
  LinearMap.toContinuousLinearMap ((Matrix.mulVecLin M).restrictScalars ℝ)

@[simp]
theorem mulVecCLM_apply (M : Matrix n n 𝕂) (v : n → 𝕂) : mulVecCLM M v = M *ᵥ v := rfl

/-- `M ↦ (v ↦ M v)` is continuous. -/
theorem continuous_mulVecCLM : Continuous (mulVecCLM : Matrix n n 𝕂 → _) := by
  let L : Matrix n n 𝕂 →ₗ[ℝ] ((n → 𝕂) →L[ℝ] (n → 𝕂)) :=
    { toFun := mulVecCLM
      map_add' := fun M N ↦ by ext v i; simp [Matrix.add_mulVec]
      map_smul' := fun c M ↦ by
        ext v i
        simp [Matrix.smul_mulVec, RCLike.real_smul_eq_coe_mul] }
  exact L.continuous_of_finiteDimensional

/-- `y` solves `y^Δ = A(t) y + f(t)` on `T` ((5.1) and (5.4)). -/
def IsVSolution (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (f : ℝ → n → 𝕂) (y : ℝ → n → 𝕂) :
    Prop :=
  ∀ t ∈ T.kappa, T.HasDeltaDerivAt y (A t *ᵥ y t + f t) t

theorem isVSolution_iff {A : ℝ → Matrix n n 𝕂} {f y : ℝ → n → 𝕂} :
    IsVSolution T A f y ↔ IsSolution T (fun t ↦ mulVecCLM (A t)) f y := Iff.rfl

theorem IsMRegressive.isRegressiveOp {A : ℝ → Matrix n n 𝕂} (hA : IsMRegressive T A) :
    IsRegressiveOp T (fun t ↦ mulVecCLM (A t)) where
  rdContinuous := hA.1.comp_continuous continuous_mulVecCLM
  injective t ht := by
    have h := Matrix.mulVec_injective_iff_isUnit.mpr (hA.2 t ht)
    intro v w hvw
    apply h
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smul_apply, mulVecCLM_apply] at hvw
    simpa only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using hvw

/-- **Theorem 5.8 (Existence and Uniqueness Theorem).** For regressive `A` and rd-continuous
`f`, the initial value problem `y^Δ = A(t) y + f(t)`, `y(t₀) = y₀` has a unique solution. -/
theorem existsUnique_vSolution {A : ℝ → Matrix n n 𝕂} {f : ℝ → n → 𝕂}
    (hA : IsMRegressive T A) (hf : T.IsRdContinuous f) {t₀ : ℝ} (ht₀ : t₀ ∈ T) (y₀ : n → 𝕂) :
    (∃ y, IsVSolution T A f y ∧ y t₀ = y₀) ∧
      ∀ y z, IsVSolution T A f y → y t₀ = y₀ → IsVSolution T A f z → z t₀ = y₀ →
        ∀ t ∈ T, y t = z t := by
  letI : MeasurableSpace (n → 𝕂) := borel _
  haveI : BorelSpace (n → 𝕂) := ⟨rfl⟩
  exact existsUnique_isSolution hA.isRegressiveOp hf ht₀ y₀

theorem IsVSolution.eq_of_eq {A : ℝ → Matrix n n 𝕂} {f : ℝ → n → 𝕂}
    (hA : IsMRegressive T A) (hf : T.IsRdContinuous f) {y z : ℝ → n → 𝕂}
    (hy : IsVSolution T A f y) (hz : IsVSolution T A f z) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (h₀ : y t₀ = z t₀) : ∀ t ∈ T, y t = z t :=
  (existsUnique_vSolution hA hf ht₀ (y t₀)).2 y z hy rfl hz h₀.symm

theorem IsVSolution.continuousOn {A : ℝ → Matrix n n 𝕂} {f y : ℝ → n → 𝕂}
    (hy : IsVSolution T A f y) : ContinuousOn y (T : Set ℝ) :=
  T.continuousOn_of_hasDeltaDerivAt hy

/-! ### The matrix equation -/

/-- `Y` solves `Y^Δ = A(t) Y` on `T` ((5.3)). -/
def IsMSolution (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (Y : ℝ → Matrix n m 𝕂) : Prop :=
  ∀ t ∈ T.kappa, HasMDerivAt T Y (A t * Y t) t

section MatrixNorm

open scoped Matrix.Norms.Elementwise

/-- `Y ↦ M Y` as a continuous `ℝ`-linear map (entrywise sup norm). -/
noncomputable def mulLeftCLM (M : Matrix n n 𝕂) : Matrix n m 𝕂 →L[ℝ] Matrix n m 𝕂 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ M * Y
      map_add' := Matrix.mul_add M
      map_smul' := fun c Y ↦ Matrix.mul_smul M c Y }

theorem mulLeftCLM_apply (M : Matrix n n 𝕂) (Y : Matrix n m 𝕂) :
    mulLeftCLM M Y = M * Y := rfl

theorem continuous_mulLeftCLM : Continuous (mulLeftCLM : Matrix n n 𝕂 → Matrix n m 𝕂 →L[ℝ] _) := by
  let L : Matrix n n 𝕂 →ₗ[ℝ] (Matrix n m 𝕂 →L[ℝ] Matrix n m 𝕂) :=
    { toFun := mulLeftCLM
      map_add' := fun M N ↦ by ext Y : 1; simp [mulLeftCLM_apply, Matrix.add_mul]
      map_smul' := fun c M ↦ by ext Y : 1; simp [mulLeftCLM_apply, Matrix.smul_mul] }
  exact L.continuous_of_finiteDimensional

theorem isMSolution_iff {A : ℝ → Matrix n n 𝕂} {Y : ℝ → Matrix n m 𝕂} :
    IsMSolution T A Y ↔ IsSolution T (fun t ↦ mulLeftCLM (m := m) (A t)) (fun _ ↦ 0) Y := by
  simp only [IsMSolution, IsSolution, hasMDerivAt_iff, add_zero]
  exact Iff.rfl

theorem IsMRegressive.isRegressiveOp_left {A : ℝ → Matrix n n 𝕂} (hA : IsMRegressive T A) :
    IsRegressiveOp T (fun t ↦ mulLeftCLM (m := m) (A t)) where
  rdContinuous := hA.1.comp_continuous continuous_mulLeftCLM
  injective t ht := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (hA.2 t ht)
    intro Y Z hYZ
    change Y + T.μ t • (A t * Y) = Z + T.μ t • (A t * Z) at hYZ
    have : (1 + T.μ t • A t) * Y = (1 + T.μ t • A t) * Z := by
      simpa only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] using hYZ
    calc Y = (1 + T.μ t • A t)⁻¹ * ((1 + T.μ t • A t) * Y) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = Z := by rw [this, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

end MatrixNorm

/-- **(5.3).** For regressive `A`, the matrix initial value problem `Y^Δ = A(t) Y`, `Y(t₀) = Y₀`
has a unique solution. -/
theorem existsUnique_mSolution {A : ℝ → Matrix n n 𝕂} (hA : IsMRegressive T A) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) (Y₀ : Matrix n m 𝕂) :
    (∃ Y, IsMSolution T A Y ∧ Y t₀ = Y₀) ∧
      ∀ Y Z, IsMSolution T A Y → Y t₀ = Y₀ → IsMSolution T A Z → Z t₀ = Y₀ →
        ∀ t ∈ T, Y t = Z t := by
  letI inst : NormedAddCommGroup (Matrix n m 𝕂) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (Matrix n m 𝕂) := Matrix.normedSpace
  letI : MeasurableSpace (Matrix n m 𝕂) := @borel _ inst.toUniformSpace.toTopologicalSpace
  haveI : @BorelSpace _ inst.toUniformSpace.toTopologicalSpace _ := ⟨rfl⟩
  simp only [isMSolution_iff]
  exact existsUnique_isSolution hA.isRegressiveOp_left (isRdContinuous_const T 0) ht₀ Y₀

theorem IsMSolution.eq_of_eq {A : ℝ → Matrix n n 𝕂} (hA : IsMRegressive T A)
    {Y Z : ℝ → Matrix n m 𝕂} (hY : IsMSolution T A Y) (hZ : IsMSolution T A Z) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) (h₀ : Y t₀ = Z t₀) : ∀ t ∈ T, Y t = Z t :=
  (existsUnique_mSolution hA ht₀ (Y t₀)).2 Y Z hY rfl hZ h₀.symm

theorem IsMSolution.continuousOn {A : ℝ → Matrix n n 𝕂} {Y : ℝ → Matrix n m 𝕂}
    (hY : IsMSolution T A Y) : ContinuousOn Y (T : Set ℝ) := by
  intro t ht
  refine continuousWithinAt_pi.mpr fun i ↦ continuousWithinAt_pi.mpr fun j ↦ ?_
  exact (T.continuousOn_of_hasDeltaDerivAt (fun s hs ↦ hY s hs i j)) t ht

/-- Product rule for `M(t) v(t)`: `(M v)^Δ = M^Δ v + M^σ v^Δ`. -/
theorem HasMDerivAt.mulVec {M : ℝ → Matrix n m 𝕂} {M' : Matrix n m 𝕂} {v : ℝ → m → 𝕂}
    {v' : m → 𝕂} (hM : HasMDerivAt T M M' t) (hv : T.HasDeltaDerivAt v v' t) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ M s *ᵥ v s) (M' *ᵥ v t + M (T.σ t) *ᵥ v') t := by
  rw [hasDeltaDerivAt_pi] at hv ⊢
  intro i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  exact hasDeltaDerivAt_finset_sum _ fun j _ ↦ (hM i j).mul (hv j) ht

/-- Product rule for `M(t) v(t)`: `(M v)^Δ = M v^Δ + M^Δ v^σ`. -/
theorem HasMDerivAt.mulVec' {M : ℝ → Matrix n m 𝕂} {M' : Matrix n m 𝕂} {v : ℝ → m → 𝕂}
    {v' : m → 𝕂} (hM : HasMDerivAt T M M' t) (hv : T.HasDeltaDerivAt v v' t) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ M s *ᵥ v s) (M t *ᵥ v' + M' *ᵥ v (T.σ t)) t := by
  rw [hasDeltaDerivAt_pi] at hv ⊢
  intro i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  exact hasDeltaDerivAt_finset_sum _ fun j _ ↦ (hM i j).mul' (hv j) ht

/-- Columns of matrix solutions are vector solutions. -/
theorem IsMSolution.mulVec {A : ℝ → Matrix n n 𝕂} {Y : ℝ → Matrix n m 𝕂}
    (hY : IsMSolution T A Y) (v : m → 𝕂) : IsVSolution T A 0 (fun t ↦ Y t *ᵥ v) := by
  intro t ht
  have h := (hY t ht).mulVec (hasDeltaDerivAt_const T v t) (T.kappa_subset ht)
  simpa only [Matrix.mulVec_zero, add_zero, Pi.zero_apply, Matrix.mulVec_mulVec] using h

end TimeScale.Systems
