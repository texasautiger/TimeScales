/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.SelfAdjoint.Wronskian

/-!
# The matrix Riccati equation (Bohner & Peterson, §5.3, 5.49–5.50)

## Main definitions

* `TimeScale.Systems.RM T P Q Z`: the Riccati operator `RZ = Z^Δ + Q + Z* (P + μ Z)⁻¹ Z` of (5.21).
* `TimeScale.Systems.IsRiccatiSol T P Q Z`: `Z` is a Hermitian solution of (5.21) on `T^κ`.

## Main statements

* `TimeScale.Systems.IsPrepared.isRiccatiSol`, `TimeScale.Systems.exists_isPrepared_of_isRiccatiSol` (Theorem 5.49).
* `TimeScale.Systems.exists_isPrepared_posDef_iff` (Theorem 5.50).
-/

@[expose] public section
open Set Filter Topology Matrix
open scoped ComplexOrder

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale} {t : ℝ}
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {P Q : ℝ → Matrix n n 𝕂}

/-- The Riccati operator `RZ = Z^Δ + Q + Z* (P + μ Z)⁻¹ Z` of (5.21). -/
noncomputable def RM (T : TimeScale) (P Q Z : ℝ → Matrix n n 𝕂) (t : ℝ) : Matrix n n 𝕂 :=
  mDeriv T Z t + Q t + (Z t)ᴴ * (P t + T.μ t • Z t)⁻¹ * Z t

/-- `Z` is a Hermitian solution of the Riccati equation (5.21) on `T^κ`: `Z(t)` is Hermitian and
`P(t) + μ(t) Z(t)` is invertible on `T^κ`, `Z` is continuous on `T^κ`, and `Z^Δ` exists and
`RZ = 0` on `T^{κ²}`. -/
structure IsRiccatiSol (T : TimeScale) (P Q Z : ℝ → Matrix n n 𝕂) : Prop where
  hermitian : ∀ t ∈ T.kappa, (Z t).IsHermitian
  isUnit : ∀ t ∈ T.kappa, IsUnit (P t + T.μ t • Z t)
  continuousOn : ContinuousOn Z T.kappa
  mdiff : ∀ t ∈ kappa2 T, MDiffAt T Z t
  riccati : ∀ t ∈ kappa2 T, RM T P Q Z t = 0

/-- (5.23): `P + μ P X^Δ X⁻¹ = P X^σ X⁻¹`. -/
theorem IsInMD.add_smul_quasi_mul_inv {X : ℝ → Matrix n n 𝕂} (hX : IsInMD T P X)
    (ht : t ∈ T.kappa) (hU : IsUnit (X t)) :
    P t + T.μ t • (quasi T P X t * (X t)⁻¹) = P t * X (T.σ t) * (X t)⁻¹ := by
  rw [hX.sigma ht, quasi, Matrix.mul_add, Matrix.add_mul, Matrix.mul_nonsing_inv_cancel_right
    (h := (isUnit_iff_isUnit_det _).mp hU), Matrix.mul_smul, Matrix.smul_mul]

/-- `X⁻¹ D (X^σ)⁻¹ = (X^σ)⁻¹ D X⁻¹` when `X^σ = X + μ D`. -/
theorem inv_mul_mul_inv_comm {X Xs D : Matrix n n 𝕂} {c : ℝ} (hX : IsUnit X) (hXs : IsUnit Xs)
    (e : Xs = X + c • D) : X⁻¹ * D * Xs⁻¹ = Xs⁻¹ * D * X⁻¹ := by
  have hX' := (isUnit_iff_isUnit_det _).mp hX
  have hXs' := (isUnit_iff_isUnit_det _).mp hXs
  have key : Xs * (X⁻¹ * D) = D * X⁻¹ * Xs := by
    rw [e]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hX', Matrix.one_mul,
      Matrix.nonsing_inv_mul_cancel_right (h := hX')]
  calc X⁻¹ * D * Xs⁻¹ = Xs⁻¹ * (Xs * (X⁻¹ * D)) * Xs⁻¹ := by
        rw [← Matrix.mul_assoc Xs⁻¹, Matrix.nonsing_inv_mul _ hXs', Matrix.one_mul,
          Matrix.mul_assoc]
    _ = Xs⁻¹ * D * X⁻¹ := by
        rw [key, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hXs',
          Matrix.mul_one, ← Matrix.mul_assoc]

/-- The quotient rule for the Riccati substitution `Z = P X^Δ X⁻¹` at `t ∈ T^{κ²}`. -/
theorem IsPrepared.hasMDerivAt_quasi_mul_inv {X : ℝ → Matrix n n 𝕂} (hX : IsPrepared T P Q X)
    (ht : t ∈ kappa2 T) (hU₁ : IsUnit (X t)) (hU₂ : IsUnit (X (T.σ t))) :
    HasMDerivAt T (fun s ↦ quasi T P X s * (X s)⁻¹)
      ((-(Q t * X (T.σ t)) - quasi T P X t * (X t)⁻¹ * mDeriv T X t) * (X (T.σ t))⁻¹) t :=
  (hX.1.hasMDerivAt_quasi ht).mul_inv (hX.1.1.hasMDerivAt ht.1) ht.1 hU₁ hU₂

/-- The Riccati equation for `Z = P X^Δ X⁻¹` at a single point `t ∈ T^{κ²}` where `X(t)` and
`X(σ(t))` are invertible. -/
theorem IsPrepared.RM_eq_zero (hyp : SAHyp T P Q) {X : ℝ → Matrix n n 𝕂}
    (hX : IsPrepared T P Q X) (ht : t ∈ kappa2 T) (hU₁ : IsUnit (X t))
    (hU₂ : IsUnit (X (T.σ t))) : RM T P Q (fun s ↦ quasi T P X s * (X s)⁻¹) t = 0 := by
  have hD := hX.1.1
  have htk := ht.1
  have htT := T.kappa_subset htk
  have hU₁' := (isUnit_iff_isUnit_det _).mp hU₁
  have hU₂' := (isUnit_iff_isUnit_det _).mp hU₂
  have hH : (quasi T P X t * (X t)⁻¹)ᴴ = quasi T P X t * (X t)⁻¹ :=
    (isHermitian_mul_inv_of hU₁ (hX.isHermitian htk)).eq
  have hW : (P t * X (T.σ t) * (X t)⁻¹)⁻¹ = X t * (X (T.σ t))⁻¹ * (P t)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hU₁',
      Matrix.mul_assoc]
  have hcomm := inv_mul_mul_inv_comm hU₁ hU₂ (hD.sigma htk)
  simp only [RM]
  rw [(hX.hasMDerivAt_quasi_mul_inv ht hU₁ hU₂).mDeriv_eq htk, hH,
    hD.add_smul_quasi_mul_inv htk hU₁, hW]
  have hq : (P t)⁻¹ * quasi T P X t = mDeriv T X t := inv_mul_quasi hyp htT
  calc _ = -(Q t * X (T.σ t) * (X (T.σ t))⁻¹) + Q t
          - quasi T P X t * ((X t)⁻¹ * mDeriv T X t * (X (T.σ t))⁻¹)
          + quasi T P X t * ((X (T.σ t))⁻¹ * ((P t)⁻¹ * quasi T P X t) * (X t)⁻¹) := by
        simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul_cancel_left (h := hU₁')]
        abel
    _ = 0 := by
        rw [hq, ← hcomm, Matrix.mul_nonsing_inv_cancel_right (h := hU₂')]
        abel

/-- **Theorem 5.49**, first part: if `X` is a prepared solution of (5.17) with `X(t)` and
`X(σ(t))` invertible for `t ∈ T^κ` (in particular, if `X` is invertible on `T`), then the
Riccati substitution `Z = P X^Δ X⁻¹` (5.22) is a Hermitian solution of (5.21) on `T^κ`. -/
theorem IsPrepared.isRiccatiSol (hyp : SAHyp T P Q) {X : ℝ → Matrix n n 𝕂}
    (hX : IsPrepared T P Q X) (hU : ∀ t ∈ T.kappa, IsUnit (X t) ∧ IsUnit (X (T.σ t))) :
    IsRiccatiSol T P Q (fun t ↦ quasi T P X t * (X t)⁻¹) := by
  have hD := hX.1.1
  have hinv : ∀ t ∈ T.kappa,
      HasMDerivAt T (fun s ↦ (X s)⁻¹) (-(X (T.σ t))⁻¹ * mDeriv T X t * (X t)⁻¹) t :=
    fun t ht ↦ (hD.hasMDerivAt ht).inv ht (hU t ht).1 (hU t ht).2
  refine ⟨fun t ht ↦ isHermitian_mul_inv_of (hU t ht).1 (hX.isHermitian ht), fun t ht ↦ ?_,
    fun t ht ↦ ?_, fun t ht ↦ (hX.hasMDerivAt_quasi_mul_inv ht (hU t ht.1).1 (hU t ht.1).2).mdiffAt,
    fun t ht ↦ hX.RM_eq_zero hyp ht (hU t ht.1).1 (hU t ht.1).2⟩
  · rw [hD.add_smul_quasi_mul_inv ht (hU t ht).1]
    have hP := hyp.isUnit_P t (T.kappa_subset ht)
    exact (hP.mul (hU t ht).2).mul ((isUnit_nonsing_inv_iff).mpr (hU t ht).1)
  · exact (hD.continuousOn_quasi t ht).matrix_mul'
      (((hinv t ht).continuousWithinAt (T.kappa_subset ht)).mono T.kappa_subset)

/-- **Theorem 5.49**, second part: if (5.21) has a Hermitian solution `Z` on `T^κ`, then (5.17) has
a prepared solution `X`, invertible on `T`, with `Z = P X^Δ X⁻¹` on `T^κ`. It is
`X = e_{P⁻¹ Z}(·, t₀)` for any `t₀ ∈ T`. -/
theorem exists_isPrepared_of_isRiccatiSol (hyp : SAHyp T P Q) {Z : ℝ → Matrix n n 𝕂}
    (hZ : IsRiccatiSol T P Q Z) :
    ∃ X : ℝ → Matrix n n 𝕂, IsPrepared T P Q X ∧ (∀ t ∈ T, IsUnit (X t)) ∧
      ∀ t ∈ T.kappa, Z t = quasi T P X t * (X t)⁻¹ := by
  obtain ⟨t₀, ht₀⟩ := T.nonempty
  set A : ℝ → Matrix n n 𝕂 := fun t ↦ (P t)⁻¹ * Z t with hA_def
  have hZrd : T.IsRdContinuous Z :=
    IsRdContinuous.of_continuousOn (continuousOn_of_continuousOn_kappa hZ.continuousOn)
  have hPu : ∀ t ∈ T, IsUnit (P t).det := fun t ht ↦
    (isUnit_iff_isUnit_det _).mp (hyp.isUnit_P t ht)
  have hA : IsMRegressive T A := by
    refine ⟨hyp.rdContinuous_inv_P.matrix_mul hZrd, fun t ht ↦ ?_⟩
    have e : 1 + T.μ t • A t = (P t)⁻¹ * (P t + T.μ t • Z t) := by
      rw [Matrix.mul_add, Matrix.nonsing_inv_mul _ (hPu t (T.kappa_subset ht)), Matrix.mul_smul]
    rw [e]
    exact ((isUnit_nonsing_inv_iff).mpr (hyp.isUnit_P t (T.kappa_subset ht))).mul (hZ.isUnit t ht)
  set X : ℝ → Matrix n n 𝕂 := fun t ↦ mExp T A t t₀ with hX_def
  have hXs : IsMSolution T A X := isMSolution_mExp hA ht₀
  have hXu : ∀ t ∈ T, IsUnit (X t) := fun t ht ↦ isUnit_mExp hA ht₀ ht
  have hXc : ContinuousOn X (T : Set ℝ) := hXs.continuousOn
  have hmD : ∀ t ∈ T.kappa, mDeriv T X t = A t * X t := fun t ht ↦ (hXs t ht).mDeriv_eq ht
  have hq : ∀ t ∈ T.kappa, quasi T P X t = Z t * X t := fun t ht ↦ by
    rw [quasi, hmD t ht, hA_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (hPu t (T.kappa_subset ht)), Matrix.one_mul]
  have hqd : ∀ t ∈ kappa2 T, HasMDerivAt T (quasi T P X)
      (Z t * (A t * X t) + mDeriv T Z t * X (T.σ t)) t := fun t ht ↦
    ((hZ.mdiff t ht).hasMDerivAt.mul' (hXs t ht.1) (T.kappa_subset ht.1)).congr_kappa2 ht
      fun s hs ↦ (hq s hs).symm
  -- the key computation: `(P X^Δ)^Δ = -Q X^σ` on `T^{κ²}`
  have hkey : ∀ t ∈ kappa2 T,
      Z t * (A t * X t) + mDeriv T Z t * X (T.σ t) = -(Q t * X (T.σ t)) := by
    intro t ht
    have htT := T.kappa_subset ht.1
    have hR := hZ.riccati t ht
    rw [RM, (hZ.hermitian t ht.1).eq, add_assoc, add_eq_zero_iff_eq_neg] at hR
    have hσ : X (T.σ t) = X t + T.μ t • (A t * X t) := (hXs t ht.1).sigma htT
    set W := P t + T.μ t • Z t
    have hWu := (isUnit_iff_isUnit_det _).mp (hZ.isUnit t ht.1)
    have hWX : W * (A t * X t) = Z t * X (T.σ t) := by
      rw [hσ, hA_def]
      simp only [W, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hPu t htT), Matrix.one_mul]
    have h1 : Z t * (A t * X t) = Z t * W⁻¹ * Z t * X (T.σ t) := by
      rw [Matrix.mul_assoc (Z t * W⁻¹), ← hWX, Matrix.mul_assoc (Z t), ← Matrix.mul_assoc W⁻¹,
        Matrix.nonsing_inv_mul _ hWu, Matrix.one_mul]
    rw [h1, hR, Matrix.neg_mul, Matrix.add_mul, neg_add, ← add_assoc]
    simp only [Matrix.mul_assoc]
    abel
  have hqd' : ∀ t ∈ kappa2 T, mDeriv T (quasi T P X) t = -(Q t * X (T.σ t)) := fun t ht ↦ by
    rw [(hqd t ht).mDeriv_eq ht.1, hkey t ht]
  have hInMD : IsInMD T P X := {
    mdiff := fun t ht ↦ (hXs t ht).mdiffAt
    continuousOn_quasi := by
      have hc : ContinuousOn (fun t ↦ Z t * X t) T.kappa := fun t ht ↦
        (hZ.continuousOn t ht).matrix_mul' ((hXc t (T.kappa_subset ht)).mono T.kappa_subset)
      exact hc.congr fun t ht ↦ hq t ht
    mdiff_quasi := fun t ht ↦ (hqd t ht).mdiffAt
    rdContinuous := by
      refine ⟨fun t ↦ -(Q t * X (T.σ t)), ?_, hqd'⟩
      have hXrd : T.IsRdContinuous (T.sigmaComp X) := (IsRdContinuous.of_continuousOn hXc).sigmaComp
      exact (hyp.rdContinuous_Q.matrix_mul hXrd).neg }
  have hSol : IsSASolution T P Q X := ⟨hInMD, fun t ht ↦ by rw [LM, hqd' t ht, neg_add_cancel]⟩
  refine ⟨X, ⟨hSol, fun t ht ↦ ?_⟩, hXu, fun t ht ↦ ?_⟩
  · rw [wronskianM_self_eq_zero_iff, hq t ht, ← Matrix.mul_assoc]
    exact isHermitian_conjTranspose_mul_mul _ (hZ.hermitian t ht)
  · rw [hq t ht, Matrix.mul_nonsing_inv_cancel_right
      (h := (isUnit_iff_isUnit_det _).mp (hXu t (T.kappa_subset ht)))]

/-- **Theorem 5.50.** (5.17) has a prepared solution `X` with `X*(σ(t)) P(t) X(t) > 0` on `T^κ`
iff (5.21) has a Hermitian solution `Z` on `T^κ` with `P(t) + μ(t) Z(t) > 0` on `T^κ`. -/
theorem exists_isPrepared_posDef_iff (hyp : SAHyp T P Q) :
    (∃ X : ℝ → Matrix n n 𝕂, IsPrepared T P Q X ∧
      ∀ t ∈ T.kappa, ((X (T.σ t))ᴴ * P t * X t).PosDef) ↔
    ∃ Z : ℝ → Matrix n n 𝕂, IsRiccatiSol T P Q Z ∧
      ∀ t ∈ T.kappa, (P t + T.μ t • Z t).PosDef := by
  constructor
  · rintro ⟨X, hX, hpos⟩
    have hP : ∀ t ∈ T.kappa, (P t).IsHermitian := fun t ht ↦
      hyp.hermitian_P t (T.kappa_subset ht)
    have hU : ∀ t ∈ T.kappa, IsUnit (X t) ∧ IsUnit (X (T.σ t)) := fun t ht ↦ by
      have h1 := (posDef_conjTranspose_mul_mul_iff_left (hP t ht)).mp (hpos t ht)
      have h2 := posDef_conjTranspose_mul_mul_iff_right.mp (hpos t ht)
      refine ⟨h1.1, ?_⟩
      have := h2.2.isUnit
      rw [isUnit_iff_isUnit_det, det_mul] at this
      exact (isUnit_nonsing_inv_iff).mp ((isUnit_iff_isUnit_det _).mpr
        (isUnit_of_mul_isUnit_right this))
    refine ⟨_, hX.isRiccatiSol hyp hU, fun t ht ↦ ?_⟩
    rw [hX.1.1.add_smul_quasi_mul_inv ht (hU t ht).1]
    exact ((posDef_conjTranspose_mul_mul_iff_left (hP t ht)).mp (hpos t ht)).2
  · rintro ⟨Z, hZ, hpos⟩
    obtain ⟨X, hX, hXu, hZX⟩ := exists_isPrepared_of_isRiccatiSol hyp hZ
    refine ⟨X, hX, fun t ht ↦ ?_⟩
    have htT := T.kappa_subset ht
    refine (posDef_conjTranspose_mul_mul_iff_left (hyp.hermitian_P t htT)).mpr
      ⟨hXu t htT, ?_⟩
    rw [← hX.1.1.add_smul_quasi_mul_inv ht (hXu t htT), ← hZX t ht]
    exact hpos t ht

end TimeScale.Systems
