/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Extreme eigenvalues of Hermitian matrices (Bohner & Peterson, §5.3, Exercise 5.62)

The oscillation criteria 5.63–5.71 are phrased in terms of `λ_max` and `λ_min`. We define both for
an arbitrary square matrix `M` as the largest and smallest eigenvalue of its Hermitian part
`(M + M*)/2`; for Hermitian `M` these are the usual largest and smallest eigenvalues. This choice
lets us write `λ_max(∫ Q)` without first proving that the integral is Hermitian, and all the
estimates are stated through the quadratic form `x ↦ Re x* M x`, which only sees the Hermitian
part.

## Main definitions

* `TimeScale.Systems.hermPart M`: the Hermitian part `(M + M*)/2`.
* `TimeScale.Systems.lamMax M`, `TimeScale.Systems.lamMin M`: the largest and smallest eigenvalue of `hermPart M`.

## Main statements

* `TimeScale.Systems.re_dotProduct_le_lamMax`, `TimeScale.Systems.lamMin_le_re_dotProduct`: the Rayleigh bounds
  `λ_min |v|² ≤ Re v* M v ≤ λ_max |v|²`.
* `TimeScale.Systems.exists_re_dotProduct_eq_lamMax`, `TimeScale.Systems.exists_re_dotProduct_eq_lamMin`: the bounds are
  attained at unit eigenvectors.
* `TimeScale.Systems.lamMax_add_le`, `TimeScale.Systems.add_lamMin_le_lamMax_add`, `TimeScale.Systems.le_lamMin_add`,
  `TimeScale.Systems.lamMin_add_le`, `TimeScale.Systems.lamMin_sub_le` (**Exercise 5.62**, the extreme cases of Weyl's
  inequalities (5.25)).
-/

@[expose] public section
open Matrix
open scoped ComplexOrder

namespace TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n]

/-- The Hermitian part `(M + M*)/2` of a square matrix. -/
noncomputable def hermPart (M : Matrix n n 𝕂) : Matrix n n 𝕂 := (2⁻¹ : ℝ) • (M + Mᴴ)

omit [Fintype n] [DecidableEq n] in
theorem isHermitian_hermPart (M : Matrix n n 𝕂) : (hermPart M).IsHermitian := by
  simp [hermPart, IsHermitian, conjTranspose_smul, conjTranspose_add, add_comm]

omit [Fintype n] [DecidableEq n] in
theorem hermPart_of_isHermitian {M : Matrix n n 𝕂} (h : M.IsHermitian) : hermPart M = M := by
  rw [hermPart, h.eq, ← two_smul ℝ M, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

omit [DecidableEq n] in
theorem re_dotProduct_conjTranspose (M : Matrix n n 𝕂) (v : n → 𝕂) :
    RCLike.re (star v ⬝ᵥ Mᴴ *ᵥ v) = RCLike.re (star v ⬝ᵥ M *ᵥ v) := by
  rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
    RCLike.star_def, RCLike.conj_re]

omit [DecidableEq n] in
/-- The quadratic form `Re v* M v` only sees the Hermitian part of `M`. -/
theorem re_dotProduct_hermPart (M : Matrix n n 𝕂) (v : n → 𝕂) :
    RCLike.re (star v ⬝ᵥ hermPart M *ᵥ v) = RCLike.re (star v ⬝ᵥ M *ᵥ v) := by
  rw [hermPart, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, RCLike.smul_re,
    map_add, re_dotProduct_conjTranspose]
  ring

/-- The spectral decomposition of the quadratic form of a Hermitian matrix. -/
theorem _root_.Matrix.IsHermitian.re_dotProduct_eq_sum {A : Matrix n n 𝕂} (hA : A.IsHermitian)
    (v : n → 𝕂) :
    RCLike.re (star v ⬝ᵥ A *ᵥ v) = ∑ j, hA.eigenvalues j *
      ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕂) *ᵥ v) j‖ ^ 2 := by
  set U : Matrix n n 𝕂 := (hA.eigenvectorUnitary : Matrix n n 𝕂)
  have hA' : A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := hA.spectral_theorem
  have key : star v ⬝ᵥ A *ᵥ v = star (star U *ᵥ v) ⬝ᵥ
      (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ (star U *ᵥ v)) := by
    conv_lhs => rw [hA']
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, star_eq_conjTranspose,
      conjTranspose_conjTranspose]
  rw [key]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Function.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
    RCLike.ofReal_re]

theorem _root_.Matrix.IsHermitian.re_dotProduct_self_eq_sum {A : Matrix n n 𝕂} (hA : A.IsHermitian)
    (v : n → 𝕂) :
    RCLike.re (star v ⬝ᵥ v) = ∑ j, ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕂) *ᵥ v) j‖ ^ 2 := by
  set U : Matrix n n 𝕂 := (hA.eigenvectorUnitary : Matrix n n 𝕂)
  have hv : v = U *ᵥ (star U *ᵥ v) := by
    rw [mulVec_mulVec, mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2, one_mulVec]
  have key : star v ⬝ᵥ v = star (star U *ᵥ v) ⬝ᵥ (star U *ᵥ v) := by
    conv_lhs => rw [hv]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2, one_mulVec]
  rw [key]
  simp only [dotProduct, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

omit [DecidableEq n] in
/-- For Hermitian `M` the quadratic form `v* M v` is real. -/
theorem _root_.Matrix.IsHermitian.dotProduct_eq_re {M : Matrix n n 𝕂} (hM : M.IsHermitian)
    (v : n → 𝕂) :
    star v ⬝ᵥ M *ᵥ v = (RCLike.re (star v ⬝ᵥ M *ᵥ v) : 𝕂) := by
  have hs : star (star v ⬝ᵥ M *ᵥ v) = star v ⬝ᵥ M *ᵥ v := by
    rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec, hM.eq]
  exact (RCLike.conj_eq_iff_re.mp hs).symm

omit [DecidableEq n] in
theorem posDef_of_re_pos {M : Matrix n n 𝕂} (hM : M.IsHermitian)
    (h : ∀ v : n → 𝕂, v ≠ 0 → 0 < RCLike.re (star v ⬝ᵥ M *ᵥ v)) : M.PosDef :=
  PosDef.of_dotProduct_mulVec_pos hM fun v hv ↦ by
    rw [hM.dotProduct_eq_re]
    exact RCLike.ofReal_pos.mpr (h v hv)

omit [DecidableEq n] in
theorem posSemidef_of_re_nonneg {M : Matrix n n 𝕂} (hM : M.IsHermitian)
    (h : ∀ v : n → 𝕂, 0 ≤ RCLike.re (star v ⬝ᵥ M *ᵥ v)) : M.PosSemidef :=
  posSemidef_iff_dotProduct_mulVec.mpr ⟨hM, fun v ↦ by
    rw [hM.dotProduct_eq_re]
    exact RCLike.ofReal_nonneg.mpr (h v)⟩

/-- For `A ≥ 0`, `Re v* A v ≤ Re tr(A) |v|²`. -/
theorem _root_.Matrix.PosSemidef.re_dotProduct_le_trace {A : Matrix n n 𝕂} (hA : A.PosSemidef)
    (v : n → 𝕂) :
    RCLike.re (star v ⬝ᵥ A *ᵥ v) ≤ RCLike.re (trace A) * RCLike.re (star v ⬝ᵥ v) := by
  rw [hA.1.re_dotProduct_eq_sum, hA.1.re_dotProduct_self_eq_sum, hA.1.trace_eq_sum_eigenvalues,
    map_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [RCLike.ofReal_re]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i ↦
    ‖(star (hA.1.eigenvectorUnitary : Matrix n n 𝕂) *ᵥ v) i‖ ^ 2) (fun i _ ↦ by positivity)
    (Finset.mem_univ j)) (hA.eigenvalues_nonneg j)

/-! ### `λ_max` and `λ_min` -/

variable [Nonempty n]

/-- `λ_max(M)`: the largest eigenvalue of the Hermitian part of `M`. -/
noncomputable def lamMax (M : Matrix n n 𝕂) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (isHermitian_hermPart M).eigenvalues

/-- `λ_min(M)`: the smallest eigenvalue of the Hermitian part of `M`. -/
noncomputable def lamMin (M : Matrix n n 𝕂) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (isHermitian_hermPart M).eigenvalues

/-- Rayleigh bound: `Re v* M v ≤ λ_max(M) |v|²`. -/
theorem re_dotProduct_le_lamMax (M : Matrix n n 𝕂) (v : n → 𝕂) :
    RCLike.re (star v ⬝ᵥ M *ᵥ v) ≤ lamMax M * RCLike.re (star v ⬝ᵥ v) := by
  have h := isHermitian_hermPart M
  rw [← re_dotProduct_hermPart, h.re_dotProduct_eq_sum, h.re_dotProduct_self_eq_sum,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ j)) (by positivity)

/-- Rayleigh bound: `λ_min(M) |v|² ≤ Re v* M v`. -/
theorem lamMin_le_re_dotProduct (M : Matrix n n 𝕂) (v : n → 𝕂) :
    lamMin M * RCLike.re (star v ⬝ᵥ v) ≤ RCLike.re (star v ⬝ᵥ M *ᵥ v) := by
  have h := isHermitian_hermPart M
  rw [← re_dotProduct_hermPart, h.re_dotProduct_eq_sum, h.re_dotProduct_self_eq_sum,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (by positivity)

omit [Nonempty n] in
theorem _root_.Matrix.IsHermitian.re_dotProduct_eigenvectorBasis {A : Matrix n n 𝕂}
    (hA : A.IsHermitian)
    (j : n) :
    RCLike.re (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ ⇑(hA.eigenvectorBasis j)) = 1 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
    hA.eigenvectorBasis.orthonormal.1 j]
  simp

/-- `λ_max(M)` is attained at a unit vector. -/
theorem exists_re_dotProduct_eq_lamMax (M : Matrix n n 𝕂) :
    ∃ v : n → 𝕂, RCLike.re (star v ⬝ᵥ v) = 1 ∧ RCLike.re (star v ⬝ᵥ M *ᵥ v) = lamMax M := by
  have h := isHermitian_hermPart M
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h.eigenvalues
  refine ⟨h.eigenvectorBasis j, h.re_dotProduct_eigenvectorBasis j, ?_⟩
  rw [← re_dotProduct_hermPart, ← h.eigenvalues_eq, lamMax, hj]

/-- `λ_min(M)` is attained at a unit vector. -/
theorem exists_re_dotProduct_eq_lamMin (M : Matrix n n 𝕂) :
    ∃ v : n → 𝕂, RCLike.re (star v ⬝ᵥ v) = 1 ∧ RCLike.re (star v ⬝ᵥ M *ᵥ v) = lamMin M := by
  have h := isHermitian_hermPart M
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h.eigenvalues
  refine ⟨h.eigenvectorBasis j, h.re_dotProduct_eigenvectorBasis j, ?_⟩
  rw [← re_dotProduct_hermPart, ← h.eigenvalues_eq, lamMin, hj]

/-- For Hermitian `M`, `λ_min(M)` is an eigenvalue with a unit eigenvector. -/
theorem exists_mulVec_eq_lamMin {M : Matrix n n 𝕂} (hM : M.IsHermitian) :
    ∃ v : n → 𝕂, RCLike.re (star v ⬝ᵥ v) = 1 ∧ M *ᵥ v = (lamMin M : 𝕂) • v := by
  have h := isHermitian_hermPart M
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h.eigenvalues
  refine ⟨h.eigenvectorBasis j, h.re_dotProduct_eigenvectorBasis j, ?_⟩
  have e := (congrArg (fun A ↦ A *ᵥ ⇑(h.eigenvectorBasis j)) (hermPart_of_isHermitian hM)).symm
  simp only at e
  rw [e, h.mulVec_eigenvectorBasis j, RCLike.real_smul_eq_coe_smul (K := 𝕂), lamMin, hj]

theorem lamMin_le_lamMax (M : Matrix n n 𝕂) : lamMin M ≤ lamMax M :=
  (Finset.inf'_le _ (Finset.mem_univ (Classical.arbitrary n))).trans
    (Finset.le_sup' _ (Finset.mem_univ _))

theorem lamMax_le_of_forall {M : Matrix n n 𝕂} {c : ℝ}
    (h : ∀ v : n → 𝕂, RCLike.re (star v ⬝ᵥ M *ᵥ v) ≤ c * RCLike.re (star v ⬝ᵥ v)) :
    lamMax M ≤ c := by
  obtain ⟨v, hv, hM⟩ := exists_re_dotProduct_eq_lamMax M
  simpa [hv, hM] using h v

theorem le_lamMin_of_forall {M : Matrix n n 𝕂} {c : ℝ}
    (h : ∀ v : n → 𝕂, c * RCLike.re (star v ⬝ᵥ v) ≤ RCLike.re (star v ⬝ᵥ M *ᵥ v)) :
    c ≤ lamMin M := by
  obtain ⟨v, hv, hM⟩ := exists_re_dotProduct_eq_lamMin M
  simpa [hv, hM] using h v

/-! ### Weyl-type inequalities (Exercise 5.62) -/

omit [DecidableEq n] [Nonempty n] in
private theorem re_add (A B : Matrix n n 𝕂) (v : n → 𝕂) :
    RCLike.re (star v ⬝ᵥ (A + B) *ᵥ v) =
      RCLike.re (star v ⬝ᵥ A *ᵥ v) + RCLike.re (star v ⬝ᵥ B *ᵥ v) := by
  rw [add_mulVec, dotProduct_add, map_add]

/-- `λ_max(A + B) ≤ λ_max(A) + λ_max(B)`. -/
theorem lamMax_add_le (A B : Matrix n n 𝕂) : lamMax (A + B) ≤ lamMax A + lamMax B :=
  lamMax_le_of_forall fun v ↦ by
    rw [re_add, add_mul]
    exact add_le_add (re_dotProduct_le_lamMax A v) (re_dotProduct_le_lamMax B v)

/-- `λ_max(A) + λ_min(B) ≤ λ_max(A + B)`; this is the form of (5.25) used in Theorem 5.63. -/
theorem lamMax_add_lamMin_le (A B : Matrix n n 𝕂) : lamMax A + lamMin B ≤ lamMax (A + B) := by
  obtain ⟨v, hv, hA⟩ := exists_re_dotProduct_eq_lamMax A
  have h1 := re_dotProduct_le_lamMax (A + B) v
  have h2 := lamMin_le_re_dotProduct B v
  rw [re_add, hA, hv] at h1
  rw [hv] at h2
  linarith

/-- `λ_min(A) + λ_min(B) ≤ λ_min(A + B)`. -/
theorem lamMin_add_lamMin_le (A B : Matrix n n 𝕂) : lamMin A + lamMin B ≤ lamMin (A + B) :=
  le_lamMin_of_forall fun v ↦ by
    rw [re_add, add_mul]
    exact add_le_add (lamMin_le_re_dotProduct A v) (lamMin_le_re_dotProduct B v)

/-- `λ_min(A + B) ≤ λ_min(A) + λ_max(B)`. -/
theorem lamMin_add_le (A B : Matrix n n 𝕂) : lamMin (A + B) ≤ lamMin A + lamMax B := by
  obtain ⟨v, hv, hA⟩ := exists_re_dotProduct_eq_lamMin A
  have h1 := lamMin_le_re_dotProduct (A + B) v
  have h2 := re_dotProduct_le_lamMax B v
  rw [re_add, hA, hv] at h1
  rw [hv] at h2
  linarith

/-- `λ_min(A - B) ≤ λ_min(A) - λ_min(B)`, used in Corollary 5.69. -/
theorem lamMin_sub_le (A B : Matrix n n 𝕂) : lamMin (A - B) ≤ lamMin A - lamMin B := by
  have h := lamMin_add_le (A - B) B
  have h' := lamMin_add_lamMin_le (A - B) B
  rw [sub_add_cancel] at h h'
  linarith

/-- A Hermitian matrix with `λ_min > 0` is positive definite. -/
theorem posDef_of_lamMin_pos {M : Matrix n n 𝕂} (hM : M.IsHermitian) (h : 0 < lamMin M) :
    M.PosDef :=
  posDef_of_re_pos hM fun v hv ↦ lt_of_lt_of_le
    (mul_pos h (RCLike.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1)
    (lamMin_le_re_dotProduct M v)

/-- A Hermitian matrix with `λ_min ≥ 0` is positive semidefinite. -/
theorem posSemidef_of_lamMin_nonneg {M : Matrix n n 𝕂} (hM : M.IsHermitian) (h : 0 ≤ lamMin M) :
    M.PosSemidef :=
  posSemidef_of_re_nonneg hM fun v ↦ le_trans
    (mul_nonneg h (RCLike.nonneg_iff.mp (dotProduct_star_self_nonneg v)).1)
    (lamMin_le_re_dotProduct M v)

theorem lamMin_nonneg_of_posSemidef {M : Matrix n n 𝕂} (hM : M.PosSemidef) : 0 ≤ lamMin M := by
  obtain ⟨v, -, hv⟩ := exists_re_dotProduct_eq_lamMin M
  exact hv ▸ hM.re_dotProduct_nonneg v

theorem lamMin_pos_of_posDef {M : Matrix n n 𝕂} (hM : M.PosDef) : 0 < lamMin M := by
  obtain ⟨v, h1, hv⟩ := exists_re_dotProduct_eq_lamMin M
  have hv0 : v ≠ 0 := by rintro rfl; simp at h1
  exact hv ▸ hM.re_dotProduct_pos hv0

end TimeScale.Systems
