/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.ConstantCoeff
public import TimeScales.SelfAdjoint.Existence
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Self-adjoint matrix equations (Bohner & Peterson, §5.3, first part)

Let `P` and `Q` be Hermitian `n × n`-matrix-valued functions with `P(t)` invertible. We study
the self-adjoint matrix equation (5.17) `LX = 0`, `LX(t) = (P X^Δ)^Δ(t) + Q(t) X^σ(t)`.

## Main definitions

* `TimeScale.Systems.mDeriv T X t`: the entrywise `Δ`-derivative `X^Δ(t)` of a matrix-valued function.
* `TimeScale.Systems.SAHyp T P Q`: the standing hypotheses on `P` and `Q`.
* `TimeScale.Systems.IsInMD T P X` (Definition 5.38): `X ∈ 𝔻`.
* `TimeScale.Systems.LM T P Q X`: the operator `L`.
* `TimeScale.Systems.IsSASolution T P Q X` (Definition 5.38): `X` solves (5.17).
* `TimeScale.Systems.saSystem T P Q`: the matrix `S` of the first order system (5.18).
* `TimeScale.Systems.principalSol`, `TimeScale.Systems.associatedSol` (Definition 5.39).

## Main statements

* `TimeScale.Systems.isMRegressive_saSystem`: `S` is regressive (`det (I + μ S) = 1`).
* `TimeScale.Systems.exists_isSASolution`, `TimeScale.Systems.IsSASolution.eq_of_eq`: every initial value problem
  `LX = 0`, `X(a) = X_a`, `X^Δ(a) = X_a'` (`a ∈ T^κ`) has a unique solution on `T`.

## Implementation notes

Solutions may be `n × m`-matrix-valued for any `m` (`m = n` in the book; `m = 1` gives the vector
equation). As in Chapter 4, `𝔻` asks that the quasi-derivative `P X^Δ` be continuous on `T^κ`
(the book asks for `X^Δ` continuous; for continuous `P` these agree). The standing hypotheses
include rd-continuity of `P⁻¹`, which the book leaves implicit (it is needed for `S ∈ C_rd`,
see Chapter 4, note 28).
-/

@[expose] public section
open Set Filter Topology Matrix

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale} {t : ℝ}

/-! ### Entrywise derivatives -/

section MDeriv

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The entrywise `Δ`-derivative `X^Δ(t)` (`0` entries where it does not exist). -/
noncomputable def mDeriv (T : TimeScale) (X : ℝ → Matrix m n 𝕂) (t : ℝ) : Matrix m n 𝕂 :=
  Matrix.of fun i j ↦ T.deltaDeriv (fun s ↦ X s i j) t

/-- `X` is `Δ`-differentiable at `t`. -/
def MDiffAt (T : TimeScale) (X : ℝ → Matrix m n 𝕂) (t : ℝ) : Prop :=
  ∃ A, HasMDerivAt T X A t

theorem continuousWithinAt_entry {F : ℝ → Matrix m n 𝕂} {s : Set ℝ}
    (h : ContinuousWithinAt F s t) (i : m) (j : n) :
    ContinuousWithinAt (fun r ↦ F r i j) s t :=
  ((continuous_apply j).comp (continuous_apply i) : Continuous fun M : Matrix m n 𝕂 ↦ M i j)
    |>.continuousAt.comp_continuousWithinAt h

theorem HasMDerivAt.mdiffAt {X : ℝ → Matrix m n 𝕂} {A : Matrix m n 𝕂}
    (h : HasMDerivAt T X A t) : MDiffAt T X t := ⟨A, h⟩

theorem HasMDerivAt.hasMDerivAt_mDeriv {X : ℝ → Matrix m n 𝕂} {A : Matrix m n 𝕂}
    (h : HasMDerivAt T X A t) : HasMDerivAt T X (mDeriv T X t) t := fun i j ↦ by
  simpa [mDeriv] using (h i j).deltaDifferentiableAt.hasDeltaDerivAt

theorem MDiffAt.hasMDerivAt {X : ℝ → Matrix m n 𝕂} (h : MDiffAt T X t) :
    HasMDerivAt T X (mDeriv T X t) t :=
  h.choose_spec.hasMDerivAt_mDeriv

theorem HasMDerivAt.mDeriv_eq {X : ℝ → Matrix m n 𝕂} {A : Matrix m n 𝕂}
    (h : HasMDerivAt T X A t) (ht : t ∈ T.kappa) : mDeriv T X t = A := by
  ext i j
  simp only [mDeriv, Matrix.of_apply]
  exact (h i j).deltaDeriv_eq ht

/-- A `Δ`-derivative at `t ∈ T^{κ²}` only depends on the values on `T^κ`. -/
theorem HasMDerivAt.congr_kappa2 {X Y : ℝ → Matrix m n 𝕂} {A : Matrix m n 𝕂}
    (h : HasMDerivAt T X A t) (ht : t ∈ kappa2 T) (heq : ∀ s ∈ T.kappa, X s = Y s) :
    HasMDerivAt T Y A t :=
  h.congr_of_eventuallyEq
    (by filter_upwards [eventually_mem_kappa ht.1] with s hs using heq s hs) (heq _ ht.2)

/-- Every function is continuous within `T` at a point outside `T^κ` (an isolated maximum). -/
theorem continuousWithinAt_of_not_mem_kappa' {α : Type*} [TopologicalSpace α] {f : ℝ → α}
    (ht : t ∈ T) (hk : t ∉ T.kappa) : ContinuousWithinAt f (T : Set ℝ) t := by
  have h : IsGreatest (T : Set ℝ) t ∧ ¬T.IsLeftDense t := by
    by_contra h
    exact hk ⟨ht, h⟩
  have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, s = t := by
    filter_upwards [self_mem_nhdsWithin, T.eventually_ge_of_not_isLeftDense ht h.2] with s hs h2
    exact le_antisymm (h.1.2 hs) h2
  exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by rw [hs])

/-- A function continuous on `T^κ` is continuous within `T` at every point of `T`. -/
theorem continuousWithinAt_of_continuousOn_kappa {α : Type*} [TopologicalSpace α] {f : ℝ → α}
    (hf : ContinuousOn f T.kappa) (ht : t ∈ T) : ContinuousWithinAt f (T : Set ℝ) t := by
  by_cases hk : t ∈ T.kappa
  · exact (hf t hk).mono_of_mem_nhdsWithin (eventually_mem_kappa hk)
  · exact continuousWithinAt_of_not_mem_kappa' ht hk

theorem continuousOn_of_continuousOn_kappa {α : Type*} [TopologicalSpace α] {f : ℝ → α}
    (hf : ContinuousOn f T.kappa) : ContinuousOn f (T : Set ℝ) := fun _ ht ↦
  continuousWithinAt_of_continuousOn_kappa hf ht

/-- The derivative at a right-scattered point is the difference quotient. -/
theorem hasMDerivAt_of_isRightScattered {X : ℝ → Matrix m n 𝕂} (hrs : T.IsRightScattered t)
    (hc : ContinuousWithinAt X (T : Set ℝ) t) :
    HasMDerivAt T X ((T.μ t)⁻¹ • (X (T.σ t) - X t)) t := fun i j ↦ by
  exact (T.hasDeltaDerivAt_iff_of_isRightScattered hrs).mpr
    ⟨continuousWithinAt_entry hc i j, by simp⟩

/-- A matrix function with zero `Δ`-derivative on `T^{κ²}`, continuous within `T` at the points
of `T^κ`, is constant on `T^κ`. -/
theorem eq_of_hasMDerivAt_zero_kappa2 {F : ℝ → Matrix m n 𝕂}
    (hF : ∀ r ∈ kappa2 T, HasMDerivAt T F 0 r)
    (hc : ∀ r ∈ T.kappa, ContinuousWithinAt F (T : Set ℝ) r) {s t : ℝ} (hs : s ∈ T.kappa)
    (ht : t ∈ T.kappa) : F s = F t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  ext i j
  have h := T.norm_sub_le_of_hasDeltaDerivAt (f := fun r ↦ F r i j) (M := 0)
    (T.kappa_subset hs) (T.kappa_subset ht) hst
    (fun r hr _ hrt ↦ ⟨0, hF r (TimeScale.SelfAdjoint.mem_kappa2_of_lt hr ht hrt) i j, by simp⟩)
    (fun _ ↦ continuousWithinAt_entry (hc t ht) i j)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h.symm

theorem _root_.TimeScale.IsRdContinuous.prodMk' {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : ℝ → α} {g : ℝ → β} (hf : T.IsRdContinuous f)
    (hg : T.IsRdContinuous g) : T.IsRdContinuous (fun t ↦ (f t, g t)) where
  continuousWithinAt_of_sigma_eq t ht hσ :=
    (hf.continuousWithinAt_of_sigma_eq t ht hσ).prodMk (hg.continuousWithinAt_of_sigma_eq t ht hσ)
  exists_left_limit t hld := by
    obtain ⟨l₁, h₁⟩ := hf.exists_left_limit t hld
    obtain ⟨l₂, h₂⟩ := hg.exists_left_limit t hld
    exact ⟨(l₁, l₂), h₁.prodMk_nhds h₂⟩

/-- Rd-continuity of `t ↦ A(t) B(t)` for rectangular matrices. -/
theorem _root_.TimeScale.IsRdContinuous.matrix_mul {l : Type*} {A : ℝ → Matrix l m 𝕂}
    {B : ℝ → Matrix m n 𝕂} (hA : T.IsRdContinuous A) (hB : T.IsRdContinuous B) :
    T.IsRdContinuous (fun t ↦ A t * B t) :=
  (hA.prodMk' hB).comp_continuous (h := fun p : Matrix l m 𝕂 × Matrix m n 𝕂 ↦ p.1 * p.2)
    (continuous_fst.matrix_mul continuous_snd)

end MDeriv

/-! ### The self-adjoint equation -/

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The standing hypotheses of §5.3: `P, Q ∈ C_rd` Hermitian, `P(t)` invertible on `T`, and
`P⁻¹ ∈ C_rd`. -/
structure SAHyp (T : TimeScale) (P Q : ℝ → Matrix n n 𝕂) : Prop where
  rdContinuous_P : T.IsRdContinuous P
  rdContinuous_Q : T.IsRdContinuous Q
  rdContinuous_inv_P : T.IsRdContinuous (fun t ↦ (P t)⁻¹)
  hermitian_P : ∀ t ∈ T, (P t).IsHermitian
  hermitian_Q : ∀ t ∈ T, (Q t).IsHermitian
  isUnit_P : ∀ t ∈ T, IsUnit (P t)

/-- The quasi-derivative `P X^Δ`. -/
noncomputable def quasi (T : TimeScale) (P : ℝ → Matrix n n 𝕂) (X : ℝ → Matrix n m 𝕂) (t : ℝ) :
    Matrix n m 𝕂 :=
  P t * mDeriv T X t

/-- **Definition 5.38.** `X ∈ 𝔻`: `X^Δ` exists on `T^κ`, `P X^Δ` is continuous on `T^κ`, and
`(P X^Δ)^Δ` exists on `T^{κ²}` and agrees there with an rd-continuous function. -/
structure IsInMD (T : TimeScale) (P : ℝ → Matrix n n 𝕂) (X : ℝ → Matrix n m 𝕂) : Prop where
  mdiff : ∀ t ∈ T.kappa, MDiffAt T X t
  continuousOn_quasi : ContinuousOn (quasi T P X) T.kappa
  mdiff_quasi : ∀ t ∈ kappa2 T, MDiffAt T (quasi T P X) t
  rdContinuous : ∃ g : ℝ → Matrix n m 𝕂, T.IsRdContinuous g ∧
    ∀ t ∈ kappa2 T, mDeriv T (quasi T P X) t = g t

/-- The operator `LX = (P X^Δ)^Δ + Q X^σ` of (5.17). -/
noncomputable def LM (T : TimeScale) (P Q : ℝ → Matrix n n 𝕂) (X : ℝ → Matrix n m 𝕂) (t : ℝ) :
    Matrix n m 𝕂 :=
  mDeriv T (quasi T P X) t + Q t * X (T.σ t)

/-- **Definition 5.38.** `X` is a solution of (5.17) on `T`: `X ∈ 𝔻` and `LX = 0` on
`T^{κ²}`. -/
def IsSASolution (T : TimeScale) (P Q : ℝ → Matrix n n 𝕂) (X : ℝ → Matrix n m 𝕂) : Prop :=
  IsInMD T P X ∧ ∀ t ∈ kappa2 T, LM T P Q X t = 0

section Basic

variable {P Q : ℝ → Matrix n n 𝕂}

theorem IsInMD.continuousOn {X : ℝ → Matrix n m 𝕂} (hX : IsInMD T P X) :
    ContinuousOn X (T : Set ℝ) := by
  intro t ht
  refine continuousWithinAt_pi.mpr fun i ↦ continuousWithinAt_pi.mpr fun j ↦ ?_
  exact T.continuousOn_of_hasDeltaDerivAt (fun s hs ↦ (hX.mdiff s hs).hasMDerivAt i j) t ht

theorem IsInMD.hasMDerivAt {X : ℝ → Matrix n m 𝕂} (hX : IsInMD T P X) (ht : t ∈ T.kappa) :
    HasMDerivAt T X (mDeriv T X t) t :=
  (hX.mdiff t ht).hasMDerivAt

/-- For a solution, `(P X^Δ)^Δ = -Q X^σ` on `T^{κ²}`. -/
theorem IsSASolution.hasMDerivAt_quasi {X : ℝ → Matrix n m 𝕂} (hX : IsSASolution T P Q X)
    (ht : t ∈ kappa2 T) : HasMDerivAt T (quasi T P X) (-(Q t * X (T.σ t))) t := by
  have h := (hX.1.mdiff_quasi t ht).hasMDerivAt
  have hL := hX.2 t ht
  rw [LM, add_eq_zero_iff_eq_neg] at hL
  rwa [hL] at h

/-- `X^σ = X + μ X^Δ` on `T^κ`. -/
theorem IsInMD.sigma {X : ℝ → Matrix n m 𝕂} (hX : IsInMD T P X) (ht : t ∈ T.kappa) :
    X (T.σ t) = X t + T.μ t • mDeriv T X t :=
  (hX.hasMDerivAt ht).sigma (T.kappa_subset ht)

/-- `P⁻¹ (P X^Δ) = X^Δ`. -/
theorem inv_mul_quasi (hyp : SAHyp T P Q) {X : ℝ → Matrix n m 𝕂} (ht : t ∈ T) :
    (P t)⁻¹ * quasi T P X t = mDeriv T X t := by
  rw [quasi, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hyp.isUnit_P t ht)), Matrix.one_mul]

end Basic

/-! ### The first order system (5.18) -/

/-- The matrix `S = [[0, P⁻¹], [-Q, -μ Q P⁻¹]]` of (5.18). -/
noncomputable def saSystem (T : TimeScale) (P Q : ℝ → Matrix n n 𝕂) (t : ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) 𝕂 :=
  fromBlocks 0 (P t)⁻¹ (-Q t) (-(T.μ t • (Q t * (P t)⁻¹)))

section System

variable {P Q : ℝ → Matrix n n 𝕂}

theorem isRdContinuous_saSystem (hyp : SAHyp T P Q) : T.IsRdContinuous (saSystem T P Q) := by
  rw [isRdContinuous_matrix_iff]
  have hD : T.IsRdContinuous (fun t ↦ -(T.μ t • (Q t * (P t)⁻¹))) :=
    (T.isRdContinuous_mu.smul (hyp.rdContinuous_Q.mul hyp.rdContinuous_inv_P)).neg
  rintro (i | i) (j | j)
  · simpa [saSystem] using isRdContinuous_const T (0 : 𝕂)
  · simpa [saSystem] using isRdContinuous_matrix_iff.mp hyp.rdContinuous_inv_P i j
  · simpa [saSystem] using isRdContinuous_matrix_iff.mp hyp.rdContinuous_Q.neg i j
  · simpa [saSystem] using isRdContinuous_matrix_iff.mp hD i j

/-- `det (I + μ S) = 1`. -/
theorem det_one_add_smul_saSystem (c : ℝ) (P Q : Matrix n n 𝕂) :
    (1 + c • fromBlocks 0 P⁻¹ (-Q) (-(c • (Q * P⁻¹)))).det = 1 := by
  rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_add, smul_zero, add_zero,
    det_fromBlocks_one₁₁]
  simp only [zero_add]
  have : (1 : Matrix n n 𝕂) + c • -(c • (Q * P⁻¹)) - c • -Q * c • P⁻¹ = 1 := by
    simp only [smul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      sub_neg_eq_add]
    abel
  rw [this, det_one]

/-- **(5.18).** `S` is regressive. -/
theorem isMRegressive_saSystem (hyp : SAHyp T P Q) : IsMRegressive T (saSystem T P Q) where
  rdContinuous := isRdContinuous_saSystem hyp
  isUnit t _ := by
    rw [Matrix.isUnit_iff_isUnit_det, saSystem, det_one_add_smul_saSystem]
    exact isUnit_one

theorem saSystem_mul_fromRows (t : ℝ) (A B : Matrix n m 𝕂) :
    saSystem T P Q t * fromRows A B =
      fromRows ((P t)⁻¹ * B) (-(Q t * A) - T.μ t • (Q t * (P t)⁻¹ * B)) := by
  rw [saSystem, fromBlocks_mul_fromRows, Matrix.zero_mul, zero_add, Matrix.neg_mul,
    Matrix.neg_mul, Matrix.smul_mul, sub_eq_add_neg]

theorem hasMDerivAt_fromRows_iff {X Y : ℝ → Matrix n m 𝕂} {A B : Matrix n m 𝕂} :
    HasMDerivAt T (fun s ↦ fromRows (X s) (Y s)) (fromRows A B) t ↔
      HasMDerivAt T X A t ∧ HasMDerivAt T Y B t := by
  constructor
  · intro h
    exact ⟨fun i j ↦ by simpa using h (Sum.inl i) j, fun i j ↦ by simpa using h (Sum.inr i) j⟩
  · rintro ⟨hX, hY⟩ (i | i) j
    · simpa using hX i j
    · simpa using hY i j

/-- The rows of a solution of (5.18). -/
theorem rows_of_isMSolution {Z : ℝ → Matrix (n ⊕ n) m 𝕂}
    (hZ : IsMSolution T (saSystem T P Q) Z) (ht : t ∈ T.kappa) :
    HasMDerivAt T (fun s ↦ (Z s).toRows₁) ((P t)⁻¹ * (Z t).toRows₂) t ∧
      HasMDerivAt T (fun s ↦ (Z s).toRows₂)
        (-(Q t * (Z t).toRows₁) - T.μ t • (Q t * (P t)⁻¹ * (Z t).toRows₂)) t := by
  have h := hZ t ht
  rw [← fromRows_toRows (Z t), saSystem_mul_fromRows] at h
  have h' : HasMDerivAt T (fun s ↦ fromRows (Z s).toRows₁ (Z s).toRows₂)
      (fromRows ((P t)⁻¹ * (Z t).toRows₂)
        (-(Q t * (Z t).toRows₁) - T.μ t • (Q t * (P t)⁻¹ * (Z t).toRows₂))) t := by
    simpa only [fromRows_toRows] using h
  exact hasMDerivAt_fromRows_iff.mp h'

/-- The first block row of a solution of (5.18) solves (5.17). -/
theorem isSASolution_of_isMSolution (hyp : SAHyp T P Q) {Z : ℝ → Matrix (n ⊕ n) m 𝕂}
    (hZ : IsMSolution T (saSystem T P Q) Z) :
    IsSASolution T P Q (fun s ↦ (Z s).toRows₁) ∧
      ∀ t ∈ T.kappa, quasi T P (fun s ↦ (Z s).toRows₁) t = (Z t).toRows₂ := by
  set X : ℝ → Matrix n m 𝕂 := fun s ↦ (Z s).toRows₁
  set Y : ℝ → Matrix n m 𝕂 := fun s ↦ (Z s).toRows₂
  have hcZ := hZ.continuousOn
  have hcX : ContinuousOn X (T : Set ℝ) := fun t ht ↦ continuousWithinAt_pi.mpr fun i ↦
    continuousWithinAt_pi.mpr fun j ↦ continuousWithinAt_entry (hcZ t ht) (Sum.inl i) j
  have hcY : ContinuousOn Y (T : Set ℝ) := fun t ht ↦ continuousWithinAt_pi.mpr fun i ↦
    continuousWithinAt_pi.mpr fun j ↦ continuousWithinAt_entry (hcZ t ht) (Sum.inr i) j
  have hd : ∀ t ∈ T.kappa, mDeriv T X t = (P t)⁻¹ * Y t := fun t ht ↦
    (rows_of_isMSolution hZ ht).1.mDeriv_eq ht
  have hq : ∀ t ∈ T.kappa, quasi T P X t = Y t := fun t ht ↦ by
    rw [quasi, hd t ht, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hyp.isUnit_P t (T.kappa_subset ht))), Matrix.one_mul]
  have hdq : ∀ t ∈ kappa2 T, HasMDerivAt T (quasi T P X)
      (-(Q t * X t) - T.μ t • (Q t * (P t)⁻¹ * Y t)) t := fun t ht ↦
    (rows_of_isMSolution hZ ht.1).2.congr_kappa2 ht fun s hs ↦ (hq s hs).symm
  refine ⟨⟨⟨fun t ht ↦ (rows_of_isMSolution hZ ht).1.mdiffAt,
    (hcY.mono T.kappa_subset).congr fun t ht ↦ hq t ht,
    fun t ht ↦ (hdq t ht).mdiffAt,
    ⟨fun t ↦ -(Q t * X t) - T.μ t • (Q t * (P t)⁻¹ * Y t), ?_,
      fun t ht ↦ (hdq t ht).mDeriv_eq ht.1⟩⟩, fun t ht ↦ ?_⟩, hq⟩
  · exact (hyp.rdContinuous_Q.matrix_mul (IsRdContinuous.of_continuousOn hcX)).neg.sub
      (T.isRdContinuous_mu.smul ((hyp.rdContinuous_Q.mul hyp.rdContinuous_inv_P).matrix_mul
        (IsRdContinuous.of_continuousOn hcY)))
  · have hs : X (T.σ t) = X t + T.μ t • ((P t)⁻¹ * Y t) :=
      (rows_of_isMSolution hZ ht.1).1.sigma (T.kappa_subset ht.1)
    rw [LM, (hdq t ht).mDeriv_eq ht.1, hs]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
    abel

/-- **Existence.** For `a ∈ T^κ` the initial value problem `LX = 0`, `X(a) = X₀`,
`X^Δ(a) = X₁` has a solution on `T`. -/
theorem exists_isSASolution (hyp : SAHyp T P Q) {a : ℝ} (ha : a ∈ T.kappa)
    (X₀ X₁ : Matrix n m 𝕂) :
    ∃ X, IsSASolution T P Q X ∧ X a = X₀ ∧ mDeriv T X a = X₁ := by
  obtain ⟨Z, hZ, hZa⟩ := (existsUnique_mSolution (isMRegressive_saSystem hyp)
    (T.kappa_subset ha) (fromRows X₀ (P a * X₁))).1
  obtain ⟨hX, hq⟩ := isSASolution_of_isMSolution hyp hZ
  refine ⟨_, hX, by simp [hZa], ?_⟩
  rw [← inv_mul_quasi hyp (T.kappa_subset ha), hq a ha, hZa, toRows₂_fromRows,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hyp.isUnit_P a (T.kappa_subset ha))),
    Matrix.one_mul]

/-- The second block row of the lift of a solution to (5.18): `P X^Δ` on `T^κ`, extended at a
left-scattered maximum `M` so that (5.18) holds at `ρ(M)`. -/
noncomputable def liftY (T : TimeScale) (P Q : ℝ → Matrix n n 𝕂) (X : ℝ → Matrix n m 𝕂)
    (t : ℝ) : Matrix n m 𝕂 :=
  open scoped Classical in
  if t ∈ T.kappa then quasi T P X t else
    quasi T P X (T.ρ t) - T.μ (T.ρ t) • (Q (T.ρ t) * X t)

/-- A solution of (5.17) lifts to a solution of (5.18). -/
theorem IsSASolution.isMSolution_lift (hyp : SAHyp T P Q) {X : ℝ → Matrix n m 𝕂}
    (hX : IsSASolution T P Q X) :
    IsMSolution T (saSystem T P Q) (fun s ↦ fromRows (X s) (liftY T P Q X s)) := by
  intro t ht
  have htT := T.kappa_subset ht
  have hYt : liftY T P Q X t = quasi T P X t := if_pos ht
  rw [saSystem_mul_fromRows, hYt, inv_mul_quasi hyp htT]
  refine hasMDerivAt_fromRows_iff.mpr ⟨hX.1.hasMDerivAt ht, ?_⟩
  -- The derivative of the second row is `-Q X^σ`.
  have e : -(Q t * X t) - T.μ t • (Q t * (P t)⁻¹ * quasi T P X t) = -(Q t * X (T.σ t)) := by
    rw [Matrix.mul_assoc, inv_mul_quasi hyp htT, hX.1.sigma ht, Matrix.mul_add,
      Matrix.mul_smul]
    abel
  rw [e]
  by_cases hσ : T.σ t ∈ T.kappa
  · exact (hX.hasMDerivAt_quasi ⟨ht, hσ⟩).congr_kappa2 ⟨ht, hσ⟩ fun s hs ↦ (if_pos hs).symm
  · -- `σ(t)` is a left-scattered maximum, so `t` is right-scattered.
    have hrs : T.IsRightScattered t := by
      refine ⟨htT, lt_of_le_of_ne (T.le_sigma t) fun h ↦ hσ ?_⟩
      rw [← h]; exact ht
    have hc : ContinuousWithinAt (liftY T P Q X) (T : Set ℝ) t := by
      refine (continuousWithinAt_of_continuousOn_kappa hX.1.continuousOn_quasi htT).congr_of_eventuallyEq
        ?_ hYt
      filter_upwards [eventually_mem_kappa ht] with s hs using if_pos hs
    have h := hasMDerivAt_of_isRightScattered hrs hc
    convert h using 1
    have hρ : T.ρ (T.σ t) = t := T.rho_sigma_of_isRightScattered hrs
    have hμ : T.μ t ≠ 0 := hrs.mu_pos.ne'
    rw [liftY, if_neg hσ, hρ, hYt, sub_sub_cancel_left, smul_neg, smul_smul,
      inv_mul_cancel₀ hμ, one_smul]

/-- **Uniqueness.** Two solutions of (5.17) with the same initial values at `a ∈ T^κ` agree on
`T`. -/
theorem IsSASolution.eq_of_eq (hyp : SAHyp T P Q) {X₁ X₂ : ℝ → Matrix n m 𝕂}
    (h₁ : IsSASolution T P Q X₁) (h₂ : IsSASolution T P Q X₂) {a : ℝ} (ha : a ∈ T.kappa)
    (h0 : X₁ a = X₂ a) (hd : mDeriv T X₁ a = mDeriv T X₂ a) : ∀ t ∈ T, X₁ t = X₂ t := by
  have h := (h₁.isMSolution_lift hyp).eq_of_eq (isMRegressive_saSystem hyp)
    (h₂.isMSolution_lift hyp) (T.kappa_subset ha)
    (by simp only [liftY, if_pos ha, quasi, h0, hd])
  intro t ht
  have := congrArg Matrix.toRows₁ (h t ht)
  simpa using this

/-- **Existence and uniqueness** (§5.3, from Theorem 5.8). -/
theorem existsUnique_isSASolution (hyp : SAHyp T P Q) {a : ℝ} (ha : a ∈ T.kappa)
    (X₀ X₁ : Matrix n m 𝕂) :
    (∃ X, IsSASolution T P Q X ∧ X a = X₀ ∧ mDeriv T X a = X₁) ∧
      ∀ X Y, IsSASolution T P Q X → X a = X₀ → mDeriv T X a = X₁ →
        IsSASolution T P Q Y → Y a = X₀ → mDeriv T Y a = X₁ → ∀ t ∈ T, X t = Y t :=
  ⟨exists_isSASolution hyp ha X₀ X₁, fun _ _ hX hX0 hX1 hY hY0 hY1 ↦
    hX.eq_of_eq hyp hY ha (hX0.trans hY0.symm) (hX1.trans hY1.symm)⟩

end System

/-! ### Principal and associated solutions -/

section Principal

variable {P Q : ℝ → Matrix n n 𝕂}

/-- **Definition 5.39.** The principal solution at `a`: `X(a) = 0`, `X^Δ(a) = P⁻¹(a)`. -/
noncomputable def principalSol (T : TimeScale) (P Q : ℝ → Matrix n n 𝕂) (a : ℝ) :
    ℝ → Matrix n n 𝕂 :=
  open scoped Classical in
  if h : ∃ X, IsSASolution T P Q X ∧ X a = 0 ∧ mDeriv T X a = (P a)⁻¹ then h.choose else 0

/-- **Definition 5.39.** The associated solution at `a`: `X(a) = -I`, `X^Δ(a) = 0`. -/
noncomputable def associatedSol (T : TimeScale) (P Q : ℝ → Matrix n n 𝕂) (a : ℝ) :
    ℝ → Matrix n n 𝕂 :=
  open scoped Classical in
  if h : ∃ X, IsSASolution T P Q X ∧ X a = -1 ∧ mDeriv T X a = 0 then h.choose else 0

theorem principalSol_spec (hyp : SAHyp T P Q) {a : ℝ} (ha : a ∈ T.kappa) :
    IsSASolution T P Q (principalSol T P Q a) ∧ principalSol T P Q a a = 0 ∧
      mDeriv T (principalSol T P Q a) a = (P a)⁻¹ := by
  have h := exists_isSASolution hyp ha (0 : Matrix n n 𝕂) (P a)⁻¹
  simp only [principalSol, dif_pos h]
  exact h.choose_spec

theorem associatedSol_spec (hyp : SAHyp T P Q) {a : ℝ} (ha : a ∈ T.kappa) :
    IsSASolution T P Q (associatedSol T P Q a) ∧ associatedSol T P Q a a = -1 ∧
      mDeriv T (associatedSol T P Q a) a = 0 := by
  have h := exists_isSASolution hyp ha (-1 : Matrix n n 𝕂) 0
  simp only [associatedSol, dif_pos h]
  exact h.choose_spec

end Principal

end TimeScale.Systems
