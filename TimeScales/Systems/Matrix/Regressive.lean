/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Matrix.Calculus
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Regressive matrices (Bohner & Peterson, §5.1, second part)

## Main definitions

* `TimeScale.Systems.IsMRegressive T A` (Definition 5.5): `A` is rd-continuous and `I + μ(t) A(t)` is
  invertible for all `t ∈ T^κ`.
* `TimeScale.Systems.mCirclePlus`, `TimeScale.Systems.mCircleMinus`, `TimeScale.Systems.mCircleSub` (Definitions 5.10, 5.14):
  `A ⊕ B = A + B + μ A B`, `⊖A = -(I + μ A)⁻¹ A`, `A ⊖ B = A ⊕ (⊖B)`.

## Main statements

* `TimeScale.Systems.isUnit_one_add_smul_iff` (Exercise 5.6): `I + c M` is invertible iff `1 + c λ ≠ 0`
  for every eigenvalue `λ` of `M`.
* `TimeScale.Systems.det_one_add_smul_fin_two`, `TimeScale.Systems.isMRegressive_fin_two_iff` (Exercise 5.7).
* `TimeScale.Systems.mCircleMinus_eq` (Exercise 5.11).
* Lemma 5.12, Exercise 5.13 (`TimeScale.Systems.IsMRegressive.mCirclePlus`, `.mCircleMinus`,
  `TimeScale.Systems.mCirclePlus_mCircleMinus`, `TimeScale.Systems.mCirclePlus_assoc`, …).
* Exercise 5.15 (`TimeScale.Systems.mCircleMinus_mCircleMinus`, `TimeScale.Systems.mCircleMinus_mCirclePlus`,
  `TimeScale.Systems.mCircleSub_eq`, …).
* Exercise 5.17 (`TimeScale.Systems.IsMRegressive.conjTranspose`, `TimeScale.Systems.mCircleMinus_conjTranspose`,
  `TimeScale.Systems.mCirclePlus_conjTranspose`).

## Implementation notes

Matrix multiplication is not commutative, so `⊕` is not either. Exercise 5.17 (iii) reads
`A* ⊕ B* = (A ⊕ B)*`; this holds iff `A` and `B` commute where `μ ≠ 0`. What is true in general
is `A* ⊕ B* = (B ⊕ A)*` (`TimeScale.Systems.mCirclePlus_conjTranspose`); similarly
`⊖(A ⊕ B) = (⊖B) ⊕ (⊖A)`.
-/

@[expose] public section
open Set Filter Topology Matrix

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n]
variable {T : TimeScale}

/-- **Definition 5.5 (Regressivity).** An `n × n`-matrix-valued function `A` is regressive if it
is rd-continuous and `I + μ(t) A(t)` is invertible for all `t ∈ T^κ`. -/
structure IsMRegressive (T : TimeScale) (A : ℝ → Matrix n n 𝕂) : Prop where
  rdContinuous : T.IsRdContinuous A
  isUnit : ∀ t ∈ T.kappa, IsUnit (1 + T.μ t • A t)

theorem real_smul_eq (c : ℝ) (M : Matrix n n 𝕂) : c • M = (c : 𝕂) • M := by
  ext i j; simp [RCLike.real_smul_eq_coe_mul]

/-- **Exercise 5.6** (pointwise). `I + c M` is invertible iff `1 + c λ ≠ 0` for every
eigenvalue `λ` of `M`. -/
theorem isUnit_one_add_smul_iff (c : ℝ) (M : Matrix n n 𝕂) :
    IsUnit (1 + c • M) ↔
      ∀ l : 𝕂, Module.End.HasEigenvalue (Matrix.toLin' M) l → 1 + (c : 𝕂) * l ≠ 0 := by
  rw [real_smul_eq]
  constructor
  · intro hu l hl heq
    obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
    have hMv : M *ᵥ v = l • v := by
      rw [← Matrix.toLin'_apply]; exact hv.apply_eq_smul
    have h0 : (1 + (c : 𝕂) • M) *ᵥ v = 0 := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hMv, smul_smul]
      calc v + ((c : 𝕂) * l) • v = (1 + (c : 𝕂) * l) • v := by rw [add_smul, one_smul]
        _ = 0 := by rw [heq, zero_smul]
    have := (Matrix.mulVec_injective_iff_isUnit.mpr hu) (h0.trans (Matrix.mulVec_zero _).symm)
    exact hv.2 this
  · intro h
    by_contra hnu
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnu
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hnu
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hv
    by_cases hc : (c : 𝕂) = 0
    · rw [hc, zero_smul, add_zero] at hv
      exact hv0 hv
    · have hMv : M *ᵥ v = (-(c : 𝕂)⁻¹) • v := by
        have : (c : 𝕂) • M *ᵥ v = -v := eq_neg_of_add_eq_zero_right hv
        calc M *ᵥ v = (c : 𝕂)⁻¹ • ((c : 𝕂) • M *ᵥ v) := by rw [smul_smul, inv_mul_cancel₀ hc,
              one_smul]
          _ = (-(c : 𝕂)⁻¹) • v := by rw [this, smul_neg, neg_smul]
      have hl : Module.End.HasEigenvalue (Matrix.toLin' M) (-(c : 𝕂)⁻¹) :=
        Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact hMv), hv0⟩
      exact h _ hl (by field_simp; ring)

/-- **Exercise 5.6.** `A` is regressive iff it is rd-continuous and all eigenvalues `λ(t)` of
`A(t)` satisfy `1 + μ(t) λ(t) ≠ 0` on `T^κ`. -/
theorem isMRegressive_iff_eigenvalues {A : ℝ → Matrix n n 𝕂} :
    IsMRegressive T A ↔ T.IsRdContinuous A ∧ ∀ t ∈ T.kappa, ∀ l : 𝕂,
      Module.End.HasEigenvalue (Matrix.toLin' (A t)) l → 1 + (T.μ t : 𝕂) * l ≠ 0 :=
  ⟨fun h ↦ ⟨h.1, fun t ht ↦ (isUnit_one_add_smul_iff _ _).mp (h.2 t ht)⟩,
    fun h ↦ ⟨h.1, fun t ht ↦ (isUnit_one_add_smul_iff _ _).mpr (h.2 t ht)⟩⟩

/-- **Exercise 5.7** (`2 × 2`). `det (I + c A) = 1 + c (tr A + c det A)`. -/
theorem det_one_add_smul_fin_two (c : 𝕂) (A : Matrix (Fin 2) (Fin 2) 𝕂) :
    (1 + c • A).det = 1 + c * (A.trace + c * A.det) := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp
  ring

theorem rdContinuous_trace_add_mu_det {A : ℝ → Matrix (Fin 2) (Fin 2) 𝕂}
    (hA : T.IsRdContinuous A) :
    T.IsRdContinuous (fun t ↦ (A t).trace + (T.μ t : 𝕂) * (A t).det) :=
  (hA.comp_continuous (continuous_id.matrix_trace)).add
    (((T.isRdContinuous_mu).comp_continuous RCLike.continuous_ofReal).mul
      (hA.comp_continuous (continuous_id.matrix_det)))

/-- **Exercise 5.7.** A `2 × 2`-matrix-valued function `A` is regressive iff the scalar function
`tr A + μ det A` is regressive. -/
theorem isMRegressive_fin_two_iff {A : ℝ → Matrix (Fin 2) (Fin 2) 𝕂} :
    IsMRegressive T A ↔ T.IsRdContinuous A ∧
      T.IsRegressive (fun t ↦ (A t).trace + (T.μ t : 𝕂) * (A t).det) := by
  have key : ∀ t, IsUnit (1 + T.μ t • A t) ↔
      1 + T.μ t • ((A t).trace + (T.μ t : 𝕂) * (A t).det) ≠ 0 := fun t ↦ by
    rw [real_smul_eq, Matrix.isUnit_iff_isUnit_det, det_one_add_smul_fin_two, isUnit_iff_ne_zero,
      RCLike.real_smul_eq_coe_mul]
  exact ⟨fun h ↦ ⟨h.1, ⟨rdContinuous_trace_add_mu_det h.1, fun t ht ↦ (key t).mp (h.2 t ht)⟩⟩,
    fun h ↦ ⟨h.1, fun t ht ↦ (key t).mpr (h.2.2 t ht)⟩⟩

/-! ### Circle plus and circle minus -/

/-- **Definition 5.10.** `(A ⊕ B)(t) = A(t) + B(t) + μ(t) A(t) B(t)`. -/
noncomputable def mCirclePlus (T : TimeScale) (A B : ℝ → Matrix n n 𝕂) : ℝ → Matrix n n 𝕂 :=
  fun t ↦ A t + B t + T.μ t • (A t * B t)

/-- **Definition 5.10.** `(⊖A)(t) = -[I + μ(t) A(t)]⁻¹ A(t)`. -/
noncomputable def mCircleMinus (T : TimeScale) (A : ℝ → Matrix n n 𝕂) : ℝ → Matrix n n 𝕂 :=
  fun t ↦ -((1 + T.μ t • A t)⁻¹ * A t)

/-- **Definition 5.14.** `A ⊖ B = A ⊕ (⊖B)`. -/
noncomputable def mCircleSub (T : TimeScale) (A B : ℝ → Matrix n n 𝕂) : ℝ → Matrix n n 𝕂 :=
  mCirclePlus T A (mCircleMinus T B)

/-- A matrix commutes with the inverse of a matrix it commutes with. -/
theorem mul_inv_comm_of_comm {A B : Matrix n n 𝕂} (h : A * B = B * A) :
    A * B⁻¹ = B⁻¹ * A := by
  by_cases hB : IsUnit B.det
  · calc A * B⁻¹ = B⁻¹ * (B * A) * B⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]
      _ = B⁻¹ * (A * B) * B⁻¹ := by rw [h]
      _ = B⁻¹ * A := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB, Matrix.mul_one]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hB, Matrix.mul_zero, Matrix.zero_mul]

theorem one_add_smul_comm (c : ℝ) (A : Matrix n n 𝕂) :
    A * (1 + c • A) = (1 + c • A) * A := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- **Exercise 5.11.** `(⊖A)(t) = -A(t)[I + μ(t) A(t)]⁻¹`. -/
theorem mCircleMinus_eq (A : ℝ → Matrix n n 𝕂) (t : ℝ) :
    mCircleMinus T A t = -(A t * (1 + T.μ t • A t)⁻¹) := by
  rw [mCircleMinus, mul_inv_comm_of_comm (one_add_smul_comm _ _)]

/-- `I + μ (A ⊕ B) = (I + μ A)(I + μ B)`. -/
theorem one_add_mu_smul_mCirclePlus (A B : ℝ → Matrix n n 𝕂) (t : ℝ) :
    1 + T.μ t • mCirclePlus T A B t = (1 + T.μ t • A t) * (1 + T.μ t • B t) := by
  simp only [mCirclePlus, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
  abel

/-- `I + μ (⊖A) = (I + μ A)⁻¹` where `I + μ A` is invertible. -/
theorem one_add_mu_smul_mCircleMinus (A : ℝ → Matrix n n 𝕂) {t : ℝ}
    (h : IsUnit (1 + T.μ t • A t)) :
    1 + T.μ t • mCircleMinus T A t = (1 + T.μ t • A t)⁻¹ := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp h
  set G := (1 + T.μ t • A t)⁻¹
  have hG : G * (1 + T.μ t • A t) = 1 := Matrix.nonsing_inv_mul _ hu
  rw [mCircleMinus, smul_neg, ← Matrix.mul_smul]
  calc 1 + -(G * (T.μ t • A t)) = G * (1 + T.μ t • A t) - G * (T.μ t • A t) := by
        rw [hG]; abel
    _ = G := by rw [Matrix.mul_add, Matrix.mul_one]; abel

/-- The inverse `t ↦ (I + μ(t) A(t))⁻¹` of a regressive `A` is rd-continuous. -/
theorem IsMRegressive.rdContinuous_inv {A : ℝ → Matrix n n 𝕂} (hA : IsMRegressive T A) :
    T.IsRdContinuous (fun t ↦ (1 + T.μ t • A t)⁻¹) := by
  have hcinv : ContinuousAt Inv.inv (1 : Matrix n n 𝕂) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Matrix.det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  refine ⟨fun t ht hσ ↦ ?_, fun t hld ↦ ?_⟩
  · have hμ : T.μ t = 0 := (T.mu_eq_zero_iff t).mpr hσ
    have hg : ContinuousWithinAt (fun s ↦ 1 + T.μ s • A s) (T : Set ℝ) t :=
      continuousWithinAt_const.add ((T.continuousWithinAt_mu_of_sigma_eq ht hσ).smul
        (hA.rdContinuous.continuousWithinAt_of_sigma_eq t ht hσ))
    have h1 : 1 + T.μ t • A t = 1 := by rw [hμ, zero_smul, add_zero]
    rw [ContinuousWithinAt, h1] at hg
    have := hcinv.tendsto.comp hg
    rw [ContinuousWithinAt, h1]
    exact this
  · obtain ⟨l, hl⟩ := hA.rdContinuous.exists_left_limit t hld
    have h1 : Tendsto (fun s ↦ T.μ s • A s) (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 ((0 : ℝ) • l)) :=
      (T.tendsto_mu_left_zero hld).smul hl
    rw [zero_smul] at h1
    have h2 : Tendsto (fun s ↦ 1 + T.μ s • A s) (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add h1
    exact ⟨(1 : Matrix n n 𝕂)⁻¹, hcinv.tendsto.comp h2⟩

/-- **Lemma 5.12.** `A ⊕ B` is regressive. -/
theorem IsMRegressive.mCirclePlus {A B : ℝ → Matrix n n 𝕂} (hA : IsMRegressive T A)
    (hB : IsMRegressive T B) : IsMRegressive T (mCirclePlus T A B) where
  rdContinuous := (hA.1.add hB.1).add (T.isRdContinuous_mu.smul (hA.1.mul hB.1))
  isUnit t ht := by rw [one_add_mu_smul_mCirclePlus]; exact (hA.2 t ht).mul (hB.2 t ht)

/-- **Lemma 5.12.** `⊖A` is regressive. -/
theorem IsMRegressive.mCircleMinus {A : ℝ → Matrix n n 𝕂} (hA : IsMRegressive T A) :
    IsMRegressive T (mCircleMinus T A) where
  rdContinuous := (hA.rdContinuous_inv.mul hA.1).neg
  isUnit t ht := by
    rw [one_add_mu_smul_mCircleMinus A (hA.2 t ht)]
    exact Matrix.isUnit_nonsing_inv_iff.mpr (hA.2 t ht)

/-- **Lemma 5.12.** `A ⊕ (⊖A) = 0` on `T^κ`. -/
theorem mCirclePlus_mCircleMinus {A : ℝ → Matrix n n 𝕂} (hA : IsMRegressive T A) {t : ℝ}
    (ht : t ∈ T.kappa) : mCirclePlus T A (mCircleMinus T A) t = 0 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (hA.2 t ht)
  set G := (1 + T.μ t • A t)⁻¹
  have hG : (1 + T.μ t • A t) * G = 1 := Matrix.mul_nonsing_inv _ hu
  simp only [TimeScale.Systems.mCirclePlus, TimeScale.Systems.mCircleMinus]
  calc A t + -(G * A t) + T.μ t • (A t * -(G * A t))
      = A t - (1 + T.μ t • A t) * G * A t := by
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_neg, smul_neg,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
        abel
    _ = 0 := by rw [hG, Matrix.one_mul, sub_self]

/-- **Lemma 5.12.** `(⊖A) ⊕ A = 0` on `T^κ`. -/
theorem mCircleMinus_mCirclePlus_self {A : ℝ → Matrix n n 𝕂} (hA : IsMRegressive T A) {t : ℝ}
    (ht : t ∈ T.kappa) : mCirclePlus T (mCircleMinus T A) A t = 0 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (hA.2 t ht)
  set G := (1 + T.μ t • A t)⁻¹
  have hG : G * (1 + T.μ t • A t) = 1 := Matrix.nonsing_inv_mul _ hu
  simp only [TimeScale.Systems.mCirclePlus, TimeScale.Systems.mCircleMinus]
  calc -(G * A t) + A t + T.μ t • (-(G * A t) * A t)
      = A t - G * (1 + T.μ t • A t) * A t := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.neg_mul, smul_neg,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        abel
    _ = 0 := by rw [hG, Matrix.one_mul, sub_self]

/-- **Lemma 5.12.** `0` is the neutral element. -/
theorem zero_mCirclePlus (A : ℝ → Matrix n n 𝕂) : mCirclePlus T 0 A = A := by
  funext t; simp [TimeScale.Systems.mCirclePlus]

theorem mCirclePlus_zero (A : ℝ → Matrix n n 𝕂) : mCirclePlus T A 0 = A := by
  funext t; simp [TimeScale.Systems.mCirclePlus]

theorem isMRegressive_zero : IsMRegressive T (0 : ℝ → Matrix n n 𝕂) where
  rdContinuous := isRdContinuous_const T 0
  isUnit _ _ := by simp

/-- **Exercise 5.13.** `⊕` is associative. -/
theorem mCirclePlus_assoc (A B C : ℝ → Matrix n n 𝕂) :
    mCirclePlus T A (mCirclePlus T B C) = mCirclePlus T (mCirclePlus T A B) C := by
  funext t
  simp only [TimeScale.Systems.mCirclePlus, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_add, smul_smul, Matrix.mul_assoc]
  abel

/-! ### Exercise 5.15: analogues of Exercise 2.28 -/

/-- `A ⊖ A = 0`. -/
theorem mCircleSub_self {A : ℝ → Matrix n n 𝕂} (hA : IsMRegressive T A) {t : ℝ}
    (ht : t ∈ T.kappa) : mCircleSub T A A t = 0 :=
  mCirclePlus_mCircleMinus hA ht

/-- `A ⊖ B = (A - B)(I + μ B)⁻¹` where `I + μ B` is invertible. -/
theorem mCircleSub_eq (A B : ℝ → Matrix n n 𝕂) {t : ℝ} (h : IsUnit (1 + T.μ t • B t)) :
    mCircleSub T A B t = (A t - B t) * (1 + T.μ t • B t)⁻¹ := by
  simp only [mCircleSub, TimeScale.Systems.mCirclePlus]
  rw [mCircleMinus_eq]
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp h
  set G := (1 + T.μ t • B t)⁻¹
  have hG : (1 + T.μ t • B t) * G = 1 := Matrix.mul_nonsing_inv _ hu
  have hG' : T.μ t • (B t * G) = 1 - G := by
    rw [← hG, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]; abel
  rw [Matrix.mul_neg, smul_neg, ← Matrix.mul_smul, hG', Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_one]
  abel

/-- `A ⊖ B` is regressive. -/
theorem IsMRegressive.mCircleSub {A B : ℝ → Matrix n n 𝕂} (hA : IsMRegressive T A)
    (hB : IsMRegressive T B) : IsMRegressive T (mCircleSub T A B) :=
  hA.mCirclePlus hB.mCircleMinus

/-- `⊖(⊖A) = A` on `T^κ`. -/
theorem mCircleMinus_mCircleMinus {A : ℝ → Matrix n n 𝕂} (hA : IsMRegressive T A) {t : ℝ}
    (ht : t ∈ T.kappa) : mCircleMinus T (mCircleMinus T A) t = A t := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (hA.2 t ht)
  rw [TimeScale.Systems.mCircleMinus, one_add_mu_smul_mCircleMinus A (hA.2 t ht), Matrix.nonsing_inv_nonsing_inv _ hu,
    TimeScale.Systems.mCircleMinus, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
    Matrix.one_mul]

/-- `⊖(A ⊕ B) = (⊖B) ⊕ (⊖A)` on `T^κ` (the order is reversed: `⊕` is not commutative). -/
theorem mCircleMinus_mCirclePlus {A B : ℝ → Matrix n n 𝕂} (hA : IsMRegressive T A)
    (hB : IsMRegressive T B) {t : ℝ} (ht : t ∈ T.kappa) :
    mCircleMinus T (mCirclePlus T A B) t =
      mCirclePlus T (mCircleMinus T B) (mCircleMinus T A) t := by
  -- Both sides `X` satisfy `I + μ X = (I + μ B)⁻¹ (I + μ A)⁻¹` and, when `μ(t) = 0`,
  -- `X = -(A + B)`.
  have huA := (Matrix.isUnit_iff_isUnit_det _).mp (hA.2 t ht)
  have huB := (Matrix.isUnit_iff_isUnit_det _).mp (hB.2 t ht)
  have hP := (hA.mCirclePlus hB).2 t ht
  have hL : 1 + T.μ t • mCircleMinus T (mCirclePlus T A B) t =
      (1 + T.μ t • B t)⁻¹ * (1 + T.μ t • A t)⁻¹ := by
    rw [one_add_mu_smul_mCircleMinus _ hP, one_add_mu_smul_mCirclePlus,
      Matrix.mul_inv_rev]
  have hR : 1 + T.μ t • mCirclePlus T (mCircleMinus T B) (mCircleMinus T A) t =
      (1 + T.μ t • B t)⁻¹ * (1 + T.μ t • A t)⁻¹ := by
    rw [one_add_mu_smul_mCirclePlus, one_add_mu_smul_mCircleMinus B (hB.2 t ht),
      one_add_mu_smul_mCircleMinus A (hA.2 t ht)]
  rcases eq_or_ne (T.μ t) 0 with hμ | hμ
  · simp only [TimeScale.Systems.mCircleMinus, TimeScale.Systems.mCirclePlus, hμ, zero_smul, add_zero, inv_one,
      Matrix.one_mul, Matrix.mul_neg, smul_zero]
    abel
  · have := hL.trans hR.symm
    rw [add_right_inj] at this
    exact smul_right_injective _ hμ this

/-! ### Exercise 5.17: conjugate transposes -/

theorem conjTranspose_one_add_smul (c : ℝ) (A : Matrix n n 𝕂) :
    (1 + c • A)ᴴ = 1 + c • Aᴴ := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    star_trivial]

/-- **Exercise 5.17 (i).** `A*` is regressive. -/
theorem IsMRegressive.conjTranspose {A : ℝ → Matrix n n 𝕂} (hA : IsMRegressive T A) :
    IsMRegressive T (fun t ↦ (A t)ᴴ) where
  rdContinuous := hA.1.comp_continuous continuous_id.matrix_conjTranspose
  isUnit t ht := by
    rw [← conjTranspose_one_add_smul, Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (hA.2 t ht)).star

/-- **Exercise 5.17 (ii).** `⊖(A*) = (⊖A)*`. -/
theorem mCircleMinus_conjTranspose (A : ℝ → Matrix n n 𝕂) (t : ℝ) :
    mCircleMinus T (fun s ↦ (A s)ᴴ) t = (mCircleMinus T A t)ᴴ := by
  rw [mCircleMinus_eq, TimeScale.Systems.mCircleMinus, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_nonsing_inv, conjTranspose_one_add_smul]

/-- **Exercise 5.17 (iii), corrected.** `A* ⊕ B* = (B ⊕ A)*`. (The book has `(A ⊕ B)*`, which
needs `A B = B A` where `μ ≠ 0`.) -/
theorem mCirclePlus_conjTranspose (A B : ℝ → Matrix n n 𝕂) :
    mCirclePlus T (fun s ↦ (A s)ᴴ) (fun s ↦ (B s)ᴴ) =
      fun t ↦ (mCirclePlus T B A t)ᴴ := by
  funext t
  simp only [TimeScale.Systems.mCirclePlus, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, star_trivial]
  abel

end TimeScale.Systems
