/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Matrix.LiouvilleN
public import TimeScales.Examples
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Regressivity and matrix exponentials on particular time scales (Bohner & Peterson, §5.1,
Exercise 5.7, Example 5.9, Example 5.19, Exercise 5.20)

## Main statements

* Exercise 5.7 (`n × n`): an rd-continuous `A` is regressive iff the scalar function
  `p = ∑_k det M_k` of Liouville's formula is (`TimeScale.Systems.isMRegressive_iff_liouvilleCoeff`); for
  `n = 2`, `p = tr A + μ det A`.
* Example 5.9: on `ℝ` every rd-continuous `A` is regressive (`TimeScale.Systems.isMRegressive_reals_iff`);
  on `ℤ`, `A` is regressive iff `-1` is never an eigenvalue of `A(t)`
  (`TimeScale.Systems.isMRegressive_integers_iff`).
* Example 5.19 (`T = ℤ`): `e_A(t₀ + k, t₀) = (I + A)^k` for constant `A`
  (`TimeScale.Systems.mExp_integers_const`); (`T = ℝ`): `e_A(t, t₀) = exp(A (t - t₀))`
  (`TimeScale.Systems.mExp_reals_const`, with Mathlib's `NormedSpace.exp`).
* Exercise 5.20 (`T = q^ℕ₀`, the book's `q = 2`):
  `e_A(q^k, 1) = (I + (q - 1) q^{k-1} A) ⋯ (I + (q - 1) A)` for constant `A`
  (`TimeScale.Systems.mExp_qNumbers_const`).
-/

@[expose] public section
open Set Filter Topology Matrix

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {m : ℕ}

/-- **Exercise 5.7** (`n × n`). An rd-continuous `A` is regressive iff the scalar function `p` of
Liouville's formula is regressive, since `1 + μ p = det(I + μ A)`. -/
theorem isMRegressive_iff_liouvilleCoeff {T : TimeScale} {A : ℝ → Matrix (Fin m) (Fin m) 𝕂}
    (hA : T.IsRdContinuous A) :
    IsMRegressive T A ↔ T.IsRegressive (liouvilleCoeff T A) := by
  refine ⟨fun h ↦ h.liouvilleCoeff, fun h ↦ ⟨hA, fun t ht ↦ ?_⟩⟩
  have := h.regressive t ht
  rw [RCLike.real_smul_eq_coe_mul, liouvilleCoeff, one_add_smul_liouvilleCoeff,
    ← real_smul_eq] at this
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact this

/-- **Example 5.9** (`T = ℝ`). Every rd-continuous (that is, continuous) `A` is regressive. -/
theorem isMRegressive_reals_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n 𝕂} : IsMRegressive reals A ↔ reals.IsRdContinuous A :=
  ⟨fun h ↦ h.rdContinuous, fun h ↦ ⟨h, fun t _ ↦ by simp [mu_reals]⟩⟩

/-- Every function is rd-continuous on `ℤ`. -/
theorem isRdContinuous_integers {α : Type*} [TopologicalSpace α] (f : ℝ → α) :
    integers.IsRdContinuous f := by
  refine ⟨fun t ⟨k, hk⟩ _ ↦ ?_, fun t hld ↦ ?_⟩
  · subst hk
    exact continuousWithinAt_integers f k
  · obtain ⟨k, rfl⟩ := hld.mem
    exact absurd hld.rho_eq (ne_of_lt (isLeftScattered_integers k).rho_lt)

/-- **Example 5.9** (`T = ℤ`). `A` is regressive iff `I + A(t)` is invertible for every `t ∈ ℤ`,
that is, iff `-1` is never an eigenvalue of `A(t)`. -/
theorem isMRegressive_integers_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n 𝕂} :
    IsMRegressive integers A ↔ ∀ k : ℤ, ∀ v : n → 𝕂, A k *ᵥ v = -v → v = 0 := by
  have hunit : ∀ k : ℤ, IsUnit (1 + integers.μ k • A k) ↔
      ∀ v : n → 𝕂, A k *ᵥ v = -v → v = 0 := by
    intro k
    rw [mu_integers, one_smul, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ne_eq,
      ← Matrix.exists_mulVec_eq_zero_iff]
    constructor
    · intro h v hv
      by_contra hv0
      exact h ⟨v, hv0, by rw [Matrix.add_mulVec, Matrix.one_mulVec, hv, add_neg_cancel]⟩
    · rintro h ⟨v, hv0, hv⟩
      rw [Matrix.add_mulVec, Matrix.one_mulVec] at hv
      exact hv0 (h v (eq_neg_of_add_eq_zero_right hv))
  constructor
  · intro h k
    exact (hunit k).mp (h.isUnit k (by rw [kappa_integers]; exact intCast_mem_integers k))
  · intro h
    refine ⟨isRdContinuous_integers A, fun t ht ↦ ?_⟩
    rw [kappa_integers] at ht
    obtain ⟨k, rfl⟩ := ht
    exact (hunit k).mpr (h k)

/-- **Example 5.19** (`T = ℤ`). For a constant `A` with `I + A` invertible,
`e_A(t₀ + k, t₀) = (I + A)^k`. -/
theorem mExp_integers_const {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n 𝕂}
    (hA : IsUnit (1 + A)) (t₀ : ℤ) (k : ℕ) :
    mExp integers (fun _ ↦ A) ((t₀ + k : ℤ) : ℝ) t₀ = (1 + A) ^ k := by
  have hreg : IsMRegressive integers (fun _ ↦ A) :=
    ⟨isRdContinuous_const _ _, fun t ht ↦ by
      rw [kappa_integers] at ht
      obtain ⟨j, rfl⟩ := ht
      simpa [mu_integers] using hA⟩
  induction k with
  | zero => simpa using mExp_self hreg (intCast_mem_integers t₀)
  | succ k ih =>
    have h := mExp_sigma hreg (intCast_mem_integers t₀) (intCast_mem_integers (t₀ + k))
    rw [sigma_integers, mu_integers, one_smul, ih] at h
    rw [show ((t₀ + (k + 1 : ℕ) : ℤ) : ℝ) = ((t₀ + k : ℤ) : ℝ) + 1 by push_cast; ring, h,
      pow_succ']

/-- The product `(I + μ(q^{k-1}) A) ⋯ (I + μ(q^0) A)` of Exercise 5.20, where
`μ(q^j) = (q - 1) q^j`. -/
noncomputable def qProdMat {n : Type*} [Fintype n] [DecidableEq n] (q : ℝ) (A : Matrix n n 𝕂) :
    ℕ → Matrix n n 𝕂
  | 0 => 1
  | k + 1 => (1 + ((q - 1) * q ^ k) • A) * qProdMat q A k

/-- **Exercise 5.20** (`T = q^ℕ₀`; the book has `q = 2`). For a constant regressive `A`,
`e_A(q^k, 1) = (I + (q - 1) q^{k-1} A) ⋯ (I + (q - 1) A)`. For `q = 2` the factors are
`I + 2^j A`. -/
theorem mExp_qNumbers_const {n : Type*} [Fintype n] [DecidableEq n] {q : ℝ} (hq : 1 < q)
    {A : Matrix n n 𝕂} (hA : IsMRegressive (qNumbers q hq) (fun _ ↦ A)) (k : ℕ) :
    mExp (qNumbers q hq) (fun _ ↦ A) (q ^ k) 1 = qProdMat q A k := by
  have h1 : (1 : ℝ) ∈ qNumbers q hq := by simpa using pow_mem_qNumbers hq 0
  induction k with
  | zero => simpa [qProdMat] using mExp_self hA h1
  | succ k ih =>
    have h := mExp_sigma hA h1 (pow_mem_qNumbers hq k)
    rw [sigma_qNumbers, mu_qNumbers, ih] at h
    rw [h, qProdMat]

section ExpReals

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The entry `M ↦ M i j` as a continuous linear map for the `L^∞` operator norm. -/
noncomputable def entryCLM {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    Matrix n n 𝕂 →L[ℝ] 𝕂 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

theorem hasDerivAt_exp_entry {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n 𝕂)
    (t₀ t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s - t₀) • A) i j)
      ((A * NormedSpace.exp ((t - t₀) • A)) i j) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A (t - t₀)
  have h2 := h.scomp t ((hasDerivAt_id' t).sub_const t₀)
  simp only [one_smul] at h2
  exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt t h2

end ExpReals

/-- **Example 5.19** (`T = ℝ`). For a constant `A`, `e_A(t, t₀) = exp(A (t - t₀))`. -/
theorem mExp_reals_const {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n 𝕂) (t₀ t : ℝ) :
    mExp reals (fun _ ↦ A) t t₀ = NormedSpace.exp ((t - t₀) • A) := by
  have hreg : IsMRegressive reals (fun _ ↦ A) :=
    isMRegressive_reals_iff.mpr (isRdContinuous_const _ _)
  refine (eq_mExp hreg (Y := fun s ↦ NormedSpace.exp ((s - t₀) • A)) (fun s _ i j ↦ ?_)
    (mem_reals t₀) ?_ t (mem_reals t)).symm
  · rw [hasDeltaDerivAt_reals_iff]
    exact hasDerivAt_exp_entry A t₀ s i j
  · simp [NormedSpace.exp_zero]

end TimeScale.Systems
