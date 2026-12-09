/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Nabla.Exponential
public import TimeScales.Systems.Matrix.Liouville

/-!
# ν-regressive matrices and the nabla matrix exponential (Anderson et al., §10)

Everything is transferred from the delta theory of `TimeScales.Systems.Matrix` through the
dual time scale `T.dual = -T`: the nabla derivative of `A` at `t` is minus the delta
derivative of `u ↦ A(-u)` at `-t`, and `Y^∇ = A(t) Y` on `T` corresponds to
`Ỹ^Δ = -A(-u) Ỹ` on `T.dual`.

## Main definitions

* `TimeScale.Nabla.HasMNablaDerivAt`: entrywise nabla derivative (**Definition 76**).
* `TimeScale.Nabla.IsMNuRegressive`: **Definition 79**.
* `TimeScale.Nabla.mNuCirclePlus`, `TimeScale.Nabla.mNuCircleMinus`, `TimeScale.Nabla.mNuCircleSub`:
  **Definitions 83 and 87**.
* `TimeScale.Nabla.IsMNablaSolution`: solutions of `Y^∇ = A(t) Y` (equation (43)).
* `TimeScale.Nabla.nablaMExp`: the nabla matrix exponential `ê_A(t, s)` (**Definition 90**).

## Main results

* **Theorem 77** (`HasMNablaDerivAt.apply_rho`), **Theorem 78** (`HasMNablaDerivAt.add`,
  `.const_smul`, `.mul`, `.mul'`, `.inv`), **Exercise 88** (`HasMNablaDerivAt.conjTranspose`).
* **Exercise 80** (`isUnit_one_sub_nu_smul_iff`), **Exercise 81** (`det_one_sub_nu_smul_fin_two`,
  `isMNuRegressive_fin_two_iff`).
* **Exercise 84** (`mNuCircleMinus_eq`), **Lemma 85** (`one_sub_nu_smul_mNuCirclePlus`,
  `IsMNuRegressive.mNuCirclePlus`, `IsMNuRegressive.mNuCircleMinus`,
  `mNuCirclePlus_mNuCircleMinus`, `one_sub_nu_smul_mNuCircleMinus`), **Exercise 86**
  (`mNuCirclePlus_assoc`), **Exercise 89** (`IsMNuRegressive.conjTranspose`,
  `mNuCircleMinus_conjTranspose`, `mNuCirclePlus_conjTranspose`).
* **Theorem 82** (uniqueness for the homogeneous matrix equation, `eq_nablaMExp`,
  `eq_nablaMExp_mul`), and the defining properties `isMNablaSolution_nablaMExp`,
  `hasMNablaDerivAt_nablaMExp`.
* **Theorem 91**: `nablaMExp_zero`, `nablaMExp_self` (i), `nablaMExp_rho` (ii), `nablaMExp_inv_eq`
  (iii), `nablaMExp_eq_inv`, `nablaMExp_swap` (iv), `nablaMExp_mul_nablaMExp` (v),
  `nablaMExp_mNuCirclePlus` (vi).
* **Theorem 95** (`nablaMExp_comm_of_hasMNablaDerivAt`) and **Corollary 96**
  (`nablaMExp_comm_const`).
* **Theorem 98** (Liouville's formula, `liouville`).
-/

@[expose] public section

open Matrix

namespace TimeScale

namespace Nabla

open TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {m n p : Type*}
variable {T : TimeScale} {t : ℝ}

/-! ### Nabla derivatives of matrix-valued functions -/

/-- **Definition 76.** `A` has nabla derivative `A'` at `t`: each entry does. -/
def HasMNablaDerivAt (T : TimeScale) (A : ℝ → Matrix m n 𝕂) (A' : Matrix m n 𝕂) (t : ℝ) :
    Prop :=
  ∀ i j, T.HasNablaDerivAt (fun s ↦ A s i j) (A' i j) t

theorem hasMNablaDerivAt_iff_dual {A : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂} :
    HasMNablaDerivAt T A A' t ↔ HasMDerivAt T.dual (fun u ↦ A (-u)) (-A') (-t) := by
  unfold HasMNablaDerivAt HasMDerivAt
  simp only [hasNablaDerivAt_iff_dual, Matrix.neg_apply]

theorem HasMNablaDerivAt.dual {A : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂}
    (h : HasMNablaDerivAt T A A' t) : HasMDerivAt T.dual (fun u ↦ A (-u)) (-A') (-t) :=
  hasMNablaDerivAt_iff_dual.mp h

theorem HasMNablaDerivAt.of_dual {A : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂} {u : ℝ}
    (h : HasMDerivAt T.dual A A' u) : HasMNablaDerivAt T (fun s ↦ A (-s)) (-A') (-u) := by
  rw [hasMNablaDerivAt_iff_dual]
  simpa only [neg_neg] using h

/-- **Theorem 77.** `A^ρ(t) = A(t) - ν(t) A^∇(t)`. -/
theorem HasMNablaDerivAt.apply_rho {A : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂}
    (h : HasMNablaDerivAt T A A' t) (ht : t ∈ T) : A (T.ρ t) = A t - T.ν t • A' := by
  ext i j
  simpa only [Matrix.sub_apply, Matrix.smul_apply] using (h i j).apply_rho ht

theorem HasMNablaDerivAt.unique {A : ℝ → Matrix m n 𝕂} {A₁ A₂ : Matrix m n 𝕂}
    (h₁ : HasMNablaDerivAt T A A₁ t) (h₂ : HasMNablaDerivAt T A A₂ t) (ht : t ∈ T.kappaNabla) :
    A₁ = A₂ := by
  ext i j
  exact (h₁ i j).unique (h₂ i j) ht

theorem hasMNablaDerivAt_const (C : Matrix m n 𝕂) : HasMNablaDerivAt T (fun _ ↦ C) 0 t :=
  fun i j ↦ by simpa using T.hasNablaDerivAt_const (C i j) (t := t)

/-- **Theorem 78 (i).** `(A + B)^∇ = A^∇ + B^∇`. -/
theorem HasMNablaDerivAt.add {A B : ℝ → Matrix m n 𝕂} {A' B' : Matrix m n 𝕂}
    (hA : HasMNablaDerivAt T A A' t) (hB : HasMNablaDerivAt T B B' t) :
    HasMNablaDerivAt T (fun s ↦ A s + B s) (A' + B') t := fun i j ↦ (hA i j).add (hB i j)

theorem HasMNablaDerivAt.sub {A B : ℝ → Matrix m n 𝕂} {A' B' : Matrix m n 𝕂}
    (hA : HasMNablaDerivAt T A A' t) (hB : HasMNablaDerivAt T B B' t) :
    HasMNablaDerivAt T (fun s ↦ A s - B s) (A' - B') t := fun i j ↦ (hA i j).sub (hB i j)

/-- **Theorem 78 (ii).** `(α A)^∇ = α A^∇`. -/
theorem HasMNablaDerivAt.const_smul {A : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂} (α : 𝕂)
    (hA : HasMNablaDerivAt T A A' t) : HasMNablaDerivAt T (fun s ↦ α • A s) (α • A') t :=
  fun i j ↦ by simpa only [Matrix.smul_apply, smul_eq_mul] using (hA i j).const_mul α

variable [Fintype m] [Fintype n] [Fintype p]

/-- **Theorem 78 (iii)**, second form: `(AB)^∇ = A^∇ B + A^ρ B^∇`. -/
theorem HasMNablaDerivAt.mul {A : ℝ → Matrix m n 𝕂} {B : ℝ → Matrix n p 𝕂}
    {A' : Matrix m n 𝕂} {B' : Matrix n p 𝕂} (hA : HasMNablaDerivAt T A A' t)
    (hB : HasMNablaDerivAt T B B' t) (ht : t ∈ T) :
    HasMNablaDerivAt T (fun s ↦ A s * B s) (A' * B t + A (T.ρ t) * B') t := by
  have h := hA.dual.mul hB.dual (by simpa using ht)
  have := HasMNablaDerivAt.of_dual h
  simp only [neg_neg, sigma_neg_dual, Matrix.neg_mul, Matrix.mul_neg, neg_add_rev] at this
  convert this using 1
  abel

/-- **Theorem 78 (iii)**, first form: `(AB)^∇ = A^∇ B^ρ + A B^∇`. -/
theorem HasMNablaDerivAt.mul' {A : ℝ → Matrix m n 𝕂} {B : ℝ → Matrix n p 𝕂}
    {A' : Matrix m n 𝕂} {B' : Matrix n p 𝕂} (hA : HasMNablaDerivAt T A A' t)
    (hB : HasMNablaDerivAt T B B' t) (ht : t ∈ T) :
    HasMNablaDerivAt T (fun s ↦ A s * B s) (A' * B (T.ρ t) + A t * B') t := by
  have h := hA.dual.mul' hB.dual (by simpa using ht)
  have := HasMNablaDerivAt.of_dual h
  simp only [neg_neg, sigma_neg_dual, Matrix.neg_mul, Matrix.mul_neg, neg_add_rev] at this
  convert this using 1

theorem HasMNablaDerivAt.const_mul {B : ℝ → Matrix n p 𝕂} {B' : Matrix n p 𝕂}
    (C : Matrix m n 𝕂) (hB : HasMNablaDerivAt T B B' t) (ht : t ∈ T) :
    HasMNablaDerivAt T (fun s ↦ C * B s) (C * B') t := by
  simpa using (hasMNablaDerivAt_const C).mul hB ht

theorem HasMNablaDerivAt.mul_const {A : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂}
    (C : Matrix n p 𝕂) (hA : HasMNablaDerivAt T A A' t) (ht : t ∈ T) :
    HasMNablaDerivAt T (fun s ↦ A s * C) (A' * C) t := by
  simpa using hA.mul (hasMNablaDerivAt_const C) ht

/-- **Theorem 78 (iv).** `(A⁻¹)^∇ = -(A^ρ)⁻¹ A^∇ A⁻¹` if `A A^ρ` is invertible. -/
theorem HasMNablaDerivAt.inv [DecidableEq n] {A : ℝ → Matrix n n 𝕂} {A' : Matrix n n 𝕂}
    (hA : HasMNablaDerivAt T A A' t) (ht : t ∈ T.kappaNabla) (h₁ : IsUnit (A t))
    (h₂ : IsUnit (A (T.ρ t))) :
    HasMNablaDerivAt T (fun s ↦ (A s)⁻¹) (-(A (T.ρ t))⁻¹ * A' * (A t)⁻¹) t := by
  have h := hA.dual.inv (T.neg_mem_kappa_dual_iff.mpr ht) (by simpa using h₁)
    (by simpa [sigma_neg_dual] using h₂)
  have := HasMNablaDerivAt.of_dual h
  simpa only [neg_neg, sigma_neg_dual, Matrix.neg_mul, Matrix.mul_neg] using this

/-- **Exercise 88.** `(A*)^∇ = (A^∇)*`. -/
theorem HasMNablaDerivAt.conjTranspose {A : ℝ → Matrix m n 𝕂} {A' : Matrix m n 𝕂}
    (hA : HasMNablaDerivAt T A A' t) : HasMNablaDerivAt T (fun s ↦ (A s)ᴴ) A'ᴴ t := by
  have := HasMNablaDerivAt.of_dual hA.dual.conjTranspose
  simpa only [neg_neg, Matrix.conjTranspose_neg] using this

/-! ### ν-regressive matrices -/

variable [DecidableEq n]

/-- **Definition 79.** `A` is ν-regressive: ld-continuous with `I - ν(t) A(t)` invertible on
`T_κ`. -/
structure IsMNuRegressive (T : TimeScale) (A : ℝ → Matrix n n 𝕂) : Prop where
  ldContinuous : T.IsLdContinuous A
  isUnit : ∀ t ∈ T.kappaNabla, IsUnit (1 - T.ν t • A t)

theorem isMNuRegressive_iff_dual {A : ℝ → Matrix n n 𝕂} :
    IsMNuRegressive T A ↔ IsMRegressive T.dual (fun u ↦ -A (-u)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁.dual.neg, fun u hu ↦ ?_⟩
    rw [mu_dual, smul_neg, ← sub_eq_add_neg]
    exact h₂ _ (T.mem_kappa_dual_iff.mp hu)
  · rintro ⟨h₁, h₂⟩
    refine ⟨IsLdContinuous.of_dual (by simpa using h₁.neg), fun s hs ↦ ?_⟩
    have := h₂ (-s) (T.neg_mem_kappa_dual_iff.mpr hs)
    rwa [mu_neg_dual, neg_neg, smul_neg, ← sub_eq_add_neg] at this

theorem IsMNuRegressive.dual {A : ℝ → Matrix n n 𝕂} (hA : IsMNuRegressive T A) :
    IsMRegressive T.dual (fun u ↦ -A (-u)) :=
  isMNuRegressive_iff_dual.mp hA

/-- **Exercise 80** (pointwise): `I - ν A` is invertible iff `1 - ν λ ≠ 0` for every
eigenvalue `λ` of `A`. -/
theorem isUnit_one_sub_nu_smul_iff (c : ℝ) (M : Matrix n n 𝕂) :
    IsUnit (1 - c • M) ↔
      ∀ l : 𝕂, Module.End.HasEigenvalue (Matrix.toLin' M) l → 1 - (c : 𝕂) * l ≠ 0 := by
  have h := isUnit_one_add_smul_iff (-c) M
  simp only [neg_smul, ← sub_eq_add_neg, RCLike.ofReal_neg, neg_mul] at h
  exact h

/-- **Exercise 80.** `A ∈ ℛ_ν` iff `A` is ld-continuous and its eigenvalues are ν-regressive. -/
theorem isMNuRegressive_iff_eigenvalues {A : ℝ → Matrix n n 𝕂} :
    IsMNuRegressive T A ↔ T.IsLdContinuous A ∧ ∀ t ∈ T.kappaNabla, ∀ l : 𝕂,
      Module.End.HasEigenvalue (Matrix.toLin' (A t)) l → 1 - (T.ν t : 𝕂) * l ≠ 0 :=
  ⟨fun h ↦ ⟨h.1, fun t ht ↦ (isUnit_one_sub_nu_smul_iff _ _).mp (h.2 t ht)⟩,
    fun h ↦ ⟨h.1, fun t ht ↦ (isUnit_one_sub_nu_smul_iff _ _).mpr (h.2 t ht)⟩⟩

/-- **Exercise 81** (determinant identity): `det(I - ν A) = 1 - ν (tr A - ν det A)`. -/
theorem det_one_sub_nu_smul_fin_two (c : ℝ) (A : Matrix (Fin 2) (Fin 2) 𝕂) :
    (1 - c • A).det = 1 - (c : 𝕂) * (A.trace - (c : 𝕂) * A.det) := by
  have h := det_one_add_smul_fin_two (-(c : 𝕂)) A
  rw [neg_smul, ← sub_eq_add_neg, ← RCLike.real_smul_eq_coe_smul (K := 𝕂)] at h
  rw [h]
  ring

/-- **Exercise 81.** A `2 × 2` matrix function is ν-regressive iff it is ld-continuous and
`tr A - ν det A` is ν-regressive (pointwise condition). -/
theorem isMNuRegressive_fin_two_iff {A : ℝ → Matrix (Fin 2) (Fin 2) 𝕂} :
    IsMNuRegressive T A ↔ T.IsLdContinuous A ∧ ∀ t ∈ T.kappaNabla,
      1 - T.ν t • ((A t).trace - (T.ν t : 𝕂) * (A t).det) ≠ 0 := by
  have key : ∀ t, IsUnit (1 - T.ν t • A t) ↔
      1 - T.ν t • ((A t).trace - (T.ν t : 𝕂) * (A t).det) ≠ 0 := fun t ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, det_one_sub_nu_smul_fin_two, isUnit_iff_ne_zero,
      RCLike.real_smul_eq_coe_mul]
  exact ⟨fun h ↦ ⟨h.1, fun t ht ↦ (key t).mp (h.2 t ht)⟩,
    fun h ↦ ⟨h.1, fun t ht ↦ (key t).mpr (h.2 t ht)⟩⟩

/-- **Definition 83.** `(A ⊕_ν B)(t) = A(t) + B(t) - ν(t) A(t) B(t)`. -/
noncomputable def mNuCirclePlus (T : TimeScale) (A B : ℝ → Matrix n n 𝕂) :
    ℝ → Matrix n n 𝕂 :=
  fun t ↦ A t + B t - T.ν t • (A t * B t)

/-- **Definition 83.** `(⊖_ν A)(t) = -[I - ν(t) A(t)]⁻¹ A(t)`. -/
noncomputable def mNuCircleMinus (T : TimeScale) (A : ℝ → Matrix n n 𝕂) : ℝ → Matrix n n 𝕂 :=
  fun t ↦ -((1 - T.ν t • A t)⁻¹ * A t)

/-- **Definition 87.** `A ⊖_ν B = A ⊕_ν (⊖_ν B)`. -/
noncomputable def mNuCircleSub (T : TimeScale) (A B : ℝ → Matrix n n 𝕂) : ℝ → Matrix n n 𝕂 :=
  mNuCirclePlus T A (mNuCircleMinus T B)

omit [DecidableEq n] in
theorem mNuCirclePlus_dual (A B : ℝ → Matrix n n 𝕂) :
    mCirclePlus T.dual (fun u ↦ -A (-u)) (fun u ↦ -B (-u)) =
      fun u ↦ -mNuCirclePlus T A B (-u) := by
  funext u
  simp only [mCirclePlus, mNuCirclePlus, mu_dual, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  abel

theorem mNuCircleMinus_dual (A : ℝ → Matrix n n 𝕂) :
    mCircleMinus T.dual (fun u ↦ -A (-u)) = fun u ↦ -mNuCircleMinus T A (-u) := by
  funext u
  simp only [mCircleMinus, mNuCircleMinus, mu_dual, smul_neg, ← sub_eq_add_neg,
    Matrix.mul_neg, neg_neg]

theorem one_sub_nu_smul_comm (c : ℝ) (A : Matrix n n 𝕂) :
    A * (1 - c • A) = (1 - c • A) * A := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- **Exercise 84.** `(⊖_ν A)(t) = -A(t) [I - ν(t) A(t)]⁻¹`. -/
theorem mNuCircleMinus_eq (A : ℝ → Matrix n n 𝕂) (t : ℝ) :
    mNuCircleMinus T A t = -(A t * (1 - T.ν t • A t)⁻¹) := by
  rw [mNuCircleMinus, mul_inv_comm_of_comm (one_sub_nu_smul_comm _ _)]

/-- **Lemma 85** (key identity): `I - ν(A ⊕_ν B) = (I - ν A)(I - ν B)`. -/
theorem one_sub_nu_smul_mNuCirclePlus (A B : ℝ → Matrix n n 𝕂) (t : ℝ) :
    1 - T.ν t • mNuCirclePlus T A B t = (1 - T.ν t • A t) * (1 - T.ν t • B t) := by
  simp only [mNuCirclePlus, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, smul_smul]
  abel

/-- **Lemma 85.** `I - ν (⊖_ν A) = (I - ν A)⁻¹`. -/
theorem one_sub_nu_smul_mNuCircleMinus (A : ℝ → Matrix n n 𝕂) {t : ℝ}
    (h : IsUnit (1 - T.ν t • A t)) :
    1 - T.ν t • mNuCircleMinus T A t = (1 - T.ν t • A t)⁻¹ := by
  have h' : IsUnit (1 + T.dual.μ (-t) • (-A t)) := by
    rwa [mu_neg_dual, smul_neg, ← sub_eq_add_neg]
  have := one_add_mu_smul_mCircleMinus (T := T.dual) (fun u ↦ -A (-u)) (t := -t)
    (by simpa using h')
  rw [mNuCircleMinus_dual] at this
  simpa only [neg_neg, mu_neg_dual, smul_neg, ← sub_eq_add_neg] using this

/-- **Lemma 85** (closure under `⊕_ν`). -/
theorem IsMNuRegressive.mNuCirclePlus {A B : ℝ → Matrix n n 𝕂} (hA : IsMNuRegressive T A)
    (hB : IsMNuRegressive T B) : IsMNuRegressive T (mNuCirclePlus T A B) := by
  rw [isMNuRegressive_iff_dual, ← mNuCirclePlus_dual]
  exact hA.dual.mCirclePlus hB.dual

/-- **Lemma 85** (closure under `⊖_ν`). -/
theorem IsMNuRegressive.mNuCircleMinus {A : ℝ → Matrix n n 𝕂} (hA : IsMNuRegressive T A) :
    IsMNuRegressive T (mNuCircleMinus T A) := by
  rw [isMNuRegressive_iff_dual, ← mNuCircleMinus_dual]
  exact hA.dual.mCircleMinus

/-- **Lemma 85** (inverses): `A ⊕_ν (⊖_ν A) = 0` on `T_κ`. -/
theorem mNuCirclePlus_mNuCircleMinus {A : ℝ → Matrix n n 𝕂} (hA : IsMNuRegressive T A)
    {t : ℝ} (ht : t ∈ T.kappaNabla) : mNuCirclePlus T A (mNuCircleMinus T A) t = 0 := by
  have h := mCirclePlus_mCircleMinus hA.dual (T.neg_mem_kappa_dual_iff.mpr ht)
  rw [mNuCircleMinus_dual] at h
  have h2 := congrFun (mNuCirclePlus_dual (T := T) A (mNuCircleMinus T A)) (-t)
  simp only [neg_neg] at h2
  rw [h2, neg_eq_zero] at h
  exact h

theorem isMNuRegressive_zero : IsMNuRegressive T (0 : ℝ → Matrix n n 𝕂) :=
  ⟨isLdContinuous_const T 0, fun _ _ ↦ by simp⟩

omit [DecidableEq n] in
theorem zero_mNuCirclePlus (A : ℝ → Matrix n n 𝕂) : mNuCirclePlus T 0 A = A := by
  funext t; simp [mNuCirclePlus]

omit [DecidableEq n] in
theorem mNuCirclePlus_zero (A : ℝ → Matrix n n 𝕂) : mNuCirclePlus T A 0 = A := by
  funext t; simp [mNuCirclePlus]

omit [DecidableEq n] in
/-- **Exercise 86.** `⊕_ν` is associative. -/
theorem mNuCirclePlus_assoc (A B C : ℝ → Matrix n n 𝕂) :
    mNuCirclePlus T A (mNuCirclePlus T B C) = mNuCirclePlus T (mNuCirclePlus T A B) C := by
  funext t
  simp only [mNuCirclePlus, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, smul_smul, Matrix.mul_assoc]
  abel

/-- **Exercise 89 (i).** `A* ∈ ℛ_ν` if `A ∈ ℛ_ν`. -/
theorem IsMNuRegressive.conjTranspose {A : ℝ → Matrix n n 𝕂} (hA : IsMNuRegressive T A) :
    IsMNuRegressive T (fun t ↦ (A t)ᴴ) := by
  rw [isMNuRegressive_iff_dual]
  simpa only [Matrix.conjTranspose_neg] using hA.dual.conjTranspose

/-- **Exercise 89 (ii).** `⊖_ν A* = (⊖_ν A)*`. -/
theorem mNuCircleMinus_conjTranspose (A : ℝ → Matrix n n 𝕂) (t : ℝ) :
    mNuCircleMinus T (fun s ↦ (A s)ᴴ) t = (mNuCircleMinus T A t)ᴴ := by
  have h := mCircleMinus_conjTranspose (T := T.dual) (fun u ↦ -A (-u)) (-t)
  simp only [Matrix.conjTranspose_neg] at h
  have h1 := congrFun (mNuCircleMinus_dual (T := T) A) (-t)
  have h2 := congrFun (mNuCircleMinus_dual (T := T) (fun s ↦ (A s)ᴴ)) (-t)
  simp only [neg_neg] at h1 h2
  rw [h1, h2, Matrix.conjTranspose_neg, neg_inj] at h
  exact h

omit [DecidableEq n] in
/-- **Exercise 89 (iii).** `(A ⊕_ν B)* = B* ⊕_ν A*`. -/
theorem mNuCirclePlus_conjTranspose (A B : ℝ → Matrix n n 𝕂) (t : ℝ) :
    (mNuCirclePlus T A B t)ᴴ = mNuCirclePlus T (fun s ↦ (B s)ᴴ) (fun s ↦ (A s)ᴴ) t := by
  simp only [mNuCirclePlus, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, star_trivial]
  abel

/-! ### The nabla matrix exponential -/

/-- Solutions of `Y^∇ = A(t) Y` (equation (43), matrix form) on `T_κ`. -/
def IsMNablaSolution {m : Type*} [Fintype m] (T : TimeScale) (A : ℝ → Matrix n n 𝕂)
    (Y : ℝ → Matrix n m 𝕂) : Prop :=
  ∀ t ∈ T.kappaNabla, HasMNablaDerivAt T Y (A t * Y t) t

omit [DecidableEq n] in
theorem isMNablaSolution_iff_dual {m : Type*} [Fintype m] {A : ℝ → Matrix n n 𝕂}
    {Y : ℝ → Matrix n m 𝕂} :
    IsMNablaSolution T A Y ↔ IsMSolution T.dual (fun u ↦ -A (-u)) (fun u ↦ Y (-u)) := by
  constructor
  · intro h u hu
    have := (h (-u) (T.mem_kappa_dual_iff.mp hu)).dual
    simpa only [neg_neg, Matrix.neg_mul] using this
  · intro h t ht
    have := HasMNablaDerivAt.of_dual (h (-t) (T.neg_mem_kappa_dual_iff.mpr ht))
    simpa only [neg_neg, Matrix.neg_mul] using this

/-- **Definition 90.** The nabla matrix exponential `ê_A(t, s)`, defined through the dual time
scale: `ê_A(t, s) = e_{-A(-·)}(-t, -s)` on `T.dual`. -/
noncomputable def nablaMExp (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (t s : ℝ) : Matrix n n 𝕂 :=
  mExp T.dual (fun u ↦ -A (-u)) (-t) (-s)

variable {A B : ℝ → Matrix n n 𝕂}

/-- **Definition 90.** `ê_A(·, s)` solves `Y^∇ = A(t) Y`. -/
theorem isMNablaSolution_nablaMExp (hA : IsMNuRegressive T A) {s : ℝ} (hs : s ∈ T) :
    IsMNablaSolution T A (fun t ↦ nablaMExp T A t s) := by
  rw [isMNablaSolution_iff_dual]
  simpa only [nablaMExp, neg_neg] using isMSolution_mExp hA.dual (s := -s) (by simpa using hs)

theorem hasMNablaDerivAt_nablaMExp (hA : IsMNuRegressive T A) {s t : ℝ} (hs : s ∈ T)
    (ht : t ∈ T.kappaNabla) :
    HasMNablaDerivAt T (fun r ↦ nablaMExp T A r s) (A t * nablaMExp T A t s) t :=
  isMNablaSolution_nablaMExp hA hs t ht

/-- **Theorem 91 (i).** `ê_A(t, t) = I`. -/
theorem nablaMExp_self (hA : IsMNuRegressive T A) {s : ℝ} (hs : s ∈ T) :
    nablaMExp T A s s = 1 :=
  mExp_self hA.dual (by simpa using hs)

/-- **Theorem 82** (uniqueness, homogeneous matrix case): a solution of `Y^∇ = A Y`,
`Y(s) = I` is `ê_A(·, s)`. -/
theorem eq_nablaMExp (hA : IsMNuRegressive T A) {Y : ℝ → Matrix n n 𝕂}
    (hY : IsMNablaSolution T A Y) {s : ℝ} (hs : s ∈ T) (h₀ : Y s = 1) :
    ∀ t ∈ T, Y t = nablaMExp T A t s := by
  intro t ht
  have := eq_mExp hA.dual (isMNablaSolution_iff_dual.mp hY) (s := -s) (by simpa using hs)
    (by simpa using h₀) (-t) (by simpa using ht)
  simpa only [neg_neg, nablaMExp] using this

/-- **Theorem 82** (uniqueness): solutions of `Y^∇ = A Y` are `ê_A(·, s) Y(s)`. -/
theorem eq_nablaMExp_mul {m : Type*} [Fintype m] (hA : IsMNuRegressive T A)
    {Y : ℝ → Matrix n m 𝕂} (hY : IsMNablaSolution T A Y) {s : ℝ} (hs : s ∈ T) :
    ∀ t ∈ T, Y t = nablaMExp T A t s * Y s := by
  intro t ht
  have := eq_mExp_mul hA.dual (isMNablaSolution_iff_dual.mp hY) (s := -s) (by simpa using hs)
    (-t) (by simpa using ht)
  simpa only [neg_neg, nablaMExp] using this

/-- **Theorem 91 (i).** `ê_0(t, s) = I`. -/
theorem nablaMExp_zero {s : ℝ} (hs : s ∈ T) :
    ∀ t ∈ T, nablaMExp T (0 : ℝ → Matrix n n 𝕂) t s = 1 := by
  intro t ht
  have := mExp_zero (T := T.dual) (n := n) (𝕂 := 𝕂) (s := -s) (by simpa using hs) (-t)
    (by simpa using ht)
  unfold nablaMExp
  convert this using 2
  funext u; simp

/-- **Theorem 91 (ii).** `ê_A(ρ(t), s) = (I - ν(t) A(t)) ê_A(t, s)`. -/
theorem nablaMExp_rho (hA : IsMNuRegressive T A) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    nablaMExp T A (T.ρ t) s = (1 - T.ν t • A t) * nablaMExp T A t s := by
  have := mExp_sigma hA.dual (s := -s) (t := -t) (by simpa using hs) (by simpa using ht)
  simp only [sigma_neg_dual, mu_neg_dual, neg_neg, smul_neg, ← sub_eq_add_neg] at this
  exact this

/-- **Theorem 91 (v).** `ê_A(t, τ) ê_A(τ, s) = ê_A(t, s)`. -/
theorem nablaMExp_mul_nablaMExp (hA : IsMNuRegressive T A) {r s t : ℝ} (hr : r ∈ T)
    (hs : s ∈ T) (ht : t ∈ T) : nablaMExp T A t s * nablaMExp T A s r = nablaMExp T A t r :=
  mExp_mul_mExp hA.dual (by simpa using hr) (by simpa using hs) (by simpa using ht)

theorem isUnit_nablaMExp (hA : IsMNuRegressive T A) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    IsUnit (nablaMExp T A t s) :=
  isUnit_mExp hA.dual (by simpa using hs) (by simpa using ht)

/-- **Theorem 91 (iv)**, first part: `ê_A(t, s) = ê_A(s, t)⁻¹`. -/
theorem nablaMExp_eq_inv (hA : IsMNuRegressive T A) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    nablaMExp T A t s = (nablaMExp T A s t)⁻¹ :=
  mExp_eq_inv hA.dual (by simpa using hs) (by simpa using ht)

theorem conjTranspose_mNuCircleMinus_dual (A : ℝ → Matrix n n 𝕂) :
    mCircleMinus T.dual (fun r ↦ (-A (-r))ᴴ) =
      fun u ↦ -mNuCircleMinus T (fun s ↦ (A s)ᴴ) (-u) := by
  rw [← mNuCircleMinus_dual]
  simp only [Matrix.conjTranspose_neg]

/-- **Theorem 91 (iii).** `ê_A⁻¹(t, s) = ê*_{⊖_ν A*}(t, s)`. -/
theorem nablaMExp_inv_eq (hA : IsMNuRegressive T A) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    (nablaMExp T A t s)⁻¹ = (nablaMExp T (mNuCircleMinus T (fun r ↦ (A r)ᴴ)) t s)ᴴ := by
  have := mExp_inv_eq hA.dual (s := -s) (t := -t) (by simpa using hs) (by simpa using ht)
  rw [conjTranspose_mNuCircleMinus_dual] at this
  exact this

/-- **Theorem 91 (iv).** `ê_A(t, s) = ê_A⁻¹(s, t) = ê*_{⊖_ν A*}(s, t)`. -/
theorem nablaMExp_swap (hA : IsMNuRegressive T A) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    nablaMExp T A t s = (nablaMExp T A s t)⁻¹ ∧
      nablaMExp T A t s = (nablaMExp T (mNuCircleMinus T (fun r ↦ (A r)ᴴ)) s t)ᴴ :=
  ⟨nablaMExp_eq_inv hA hs ht, (nablaMExp_eq_inv hA hs ht).trans (nablaMExp_inv_eq hA ht hs)⟩

/-- **Theorem 91 (vi).** `ê_A(t, s) ê_B(t, s) = ê_{A ⊕_ν B}(t, s)` if `ê_A(t, s)` and `B(t)`
commute. -/
theorem nablaMExp_mNuCirclePlus (hA : IsMNuRegressive T A) (hB : IsMNuRegressive T B) {s : ℝ}
    (hs : s ∈ T) (hcomm : ∀ t ∈ T, nablaMExp T A t s * B t = B t * nablaMExp T A t s) :
    ∀ t ∈ T, nablaMExp T A t s * nablaMExp T B t s = nablaMExp T (mNuCirclePlus T A B) t s := by
  intro t ht
  have := mExp_mCirclePlus hA.dual hB.dual (s := -s) (by simpa using hs)
    (fun u hu ↦ by
      have := hcomm (-u) (by simpa using hu)
      simp only [nablaMExp, neg_neg] at this
      simp only [Matrix.mul_neg, Matrix.neg_mul, this]) (-t) (by simpa using ht)
  rw [mNuCirclePlus_dual] at this
  exact this

/-- **Theorem 95.** If `C^∇ = A C - C^ρ A`, then `C(t) ê_A(t, s) = ê_A(t, s) C(s)`. -/
theorem nablaMExp_comm_of_hasMNablaDerivAt (hA : IsMNuRegressive T A) {C : ℝ → Matrix n n 𝕂}
    (hC : ∀ t ∈ T.kappaNabla, HasMNablaDerivAt T C (A t * C t - C (T.ρ t) * A t) t) {s : ℝ}
    (hs : s ∈ T) : ∀ t ∈ T, C t * nablaMExp T A t s = nablaMExp T A t s * C s := by
  intro t ht
  have := mExp_comm_of_hasMDerivAt hA.dual (C := fun u ↦ C (-u)) (fun u hu ↦ by
      have := (hC (-u) (T.mem_kappa_dual_iff.mp hu)).dual
      simp only [neg_neg] at this
      convert this using 1
      rw [show T.dual.σ u = -T.ρ (-u) by rw [← sigma_neg_dual, neg_neg]]
      simp only [neg_neg, Matrix.neg_mul, Matrix.mul_neg, neg_sub]
      abel) (s := -s) (by simpa using hs) (-t) (by simpa using ht)
  simpa only [neg_neg, nablaMExp] using this

/-- **Corollary 96.** A constant matrix commuting with `A` commutes with `ê_A`. -/
theorem nablaMExp_comm_const (hA : IsMNuRegressive T A) (C : Matrix n n 𝕂)
    (hC : ∀ t ∈ T, C * A t = A t * C) {s : ℝ} (hs : s ∈ T) :
    ∀ t ∈ T, C * nablaMExp T A t s = nablaMExp T A t s * C := by
  refine nablaMExp_comm_of_hasMNablaDerivAt hA (C := fun _ ↦ C) (fun t ht ↦ ?_) hs
  rw [hC t (T.kappaNabla_subset ht), sub_self]
  exact hasMNablaDerivAt_const C

/-! ### Liouville's formula (Theorem 98) -/

/-- **Theorem 98 (Liouville's formula).** If `X^∇ = A(t) X` with `A ∈ ℛ_ν` (`2 × 2`), then
`det X(t) = ê_{tr A - ν det A}(t, t₀) det X(t₀)`. -/
theorem liouville {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hA : IsMNuRegressive T A)
    {X : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hX : IsMNablaSolution T A X) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ∀ t ∈ T, (X t).det =
      T.nablaExp (fun s ↦ (A s).trace - (T.ν s : ℂ) * (A s).det) t t₀ * (X t₀).det := by
  intro t ht
  have := Systems.liouville hA.dual (isMNablaSolution_iff_dual.mp hX) (t₀ := -t₀)
    (by simpa using ht₀) (-t) (by simpa using ht)
  simp only [neg_neg] at this
  rw [this, nablaExp_eq_dual]
  congr 2
  funext u
  simp only [Matrix.trace_neg, Matrix.det_neg, Fintype.card_fin, mu_dual]
  ring

end Nabla

end TimeScale
