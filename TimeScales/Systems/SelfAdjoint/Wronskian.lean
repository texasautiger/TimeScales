/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.SelfAdjoint.Basic

/-!
# Wronskians and prepared solutions (Bohner & Peterson, §5.3, 5.40–5.48)

## Main definitions

* `TimeScale.Systems.wronskianM T P X Y` (Definition 5.40): `W(X, Y) = X* P Y^Δ - (P X^Δ)* Y`.
* `TimeScale.Systems.IsPrepared T P Q X` (Definition 5.43 (i)): a solution with `W(X, X) = 0` on `T^κ`.
* `TimeScale.Systems.IsNormalizedConjoinedBases T P Q X Y` (Definition 5.43 (ii)).

## Main statements

* `TimeScale.Systems.hasMDerivAt_wronskianM` (Theorem 5.41, Lagrange identity).
* `TimeScale.Systems.wronskianM_eq` (Corollary 5.42, Abel's formula).
* `TimeScale.Systems.isPrepared_tfae` (Theorem 5.44).
* `TimeScale.Systems.IsPrepared.smul` (Exercise 5.45).
* `TimeScale.Systems.IsPrepared.isHermitian_sigma`, `TimeScale.Systems.isPrepared_of_isHermitian_sigma`,
  `TimeScale.Systems.IsPrepared.isHermitian_mul_inv` (Lemma 5.47).
* `TimeScale.Systems.posDef_tfae` (Lemma 5.48).
-/

@[expose] public section
open Set Filter Topology Matrix
open scoped ComplexOrder

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale} {t : ℝ}
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
variable {P Q : ℝ → Matrix n n 𝕂}

/-! ### Linear combinations of solutions -/

section Linear

variable {k : Type*} [Fintype k]

theorem _root_.ContinuousWithinAt.matrix_mul' {l : Type*} {A : ℝ → Matrix l m 𝕂}
    {B : ℝ → Matrix m k 𝕂} {s : Set ℝ} (hA : ContinuousWithinAt A s t)
    (hB : ContinuousWithinAt B s t) : ContinuousWithinAt (fun r ↦ A r * B r) s t := by
  have hc : Continuous (fun p : Matrix l m 𝕂 × Matrix m k 𝕂 ↦ p.1 * p.2) :=
    continuous_fst.matrix_mul continuous_snd
  exact hc.continuousAt.comp_continuousWithinAt (f := fun r ↦ (A r, B r)) (hA.prodMk hB)

theorem _root_.ContinuousWithinAt.conjTranspose' {A : ℝ → Matrix m k 𝕂} {s : Set ℝ}
    (hA : ContinuousWithinAt A s t) : ContinuousWithinAt (fun r ↦ (A r)ᴴ) s t := by
  have hc : Continuous (fun M : Matrix m k 𝕂 ↦ Mᴴ) := continuous_id.matrix_conjTranspose
  exact hc.continuousAt.comp_continuousWithinAt hA

/-- `(X C)^Δ = X^Δ C` on `T^κ`. -/
theorem IsInMD.mDeriv_mul_const {X : ℝ → Matrix n m 𝕂} (hX : IsInMD T P X) (C : Matrix m k 𝕂)
    (ht : t ∈ T.kappa) : mDeriv T (fun s ↦ X s * C) t = mDeriv T X t * C :=
  ((hX.hasMDerivAt ht).mul_const C (T.kappa_subset ht)).mDeriv_eq ht

theorem IsInMD.quasi_mul_const {X : ℝ → Matrix n m 𝕂} (hX : IsInMD T P X) (C : Matrix m k 𝕂)
    (ht : t ∈ T.kappa) : quasi T P (fun s ↦ X s * C) t = quasi T P X t * C := by
  rw [quasi, hX.mDeriv_mul_const C ht, quasi, Matrix.mul_assoc]

/-- Right multiplication by a constant matrix preserves `𝔻`. -/
theorem IsInMD.mul_const {X : ℝ → Matrix n m 𝕂} (hX : IsInMD T P X) (C : Matrix m k 𝕂) :
    IsInMD T P (fun s ↦ X s * C) where
  mdiff t ht := ((hX.hasMDerivAt ht).mul_const C (T.kappa_subset ht)).mdiffAt
  continuousOn_quasi := by
    have hc : ContinuousOn (fun t ↦ quasi T P X t * C) T.kappa := fun t ht ↦
      (hX.continuousOn_quasi t ht).matrix_mul' continuousWithinAt_const
    refine hc.congr fun t ht ↦ ?_
    exact hX.quasi_mul_const C ht
  mdiff_quasi t ht :=
    (((hX.mdiff_quasi t ht).hasMDerivAt.mul_const C (T.kappa_subset ht.1)).congr_kappa2 ht
      fun s hs ↦ (hX.quasi_mul_const C hs).symm).mdiffAt
  rdContinuous := by
    obtain ⟨g, hg, hgq⟩ := hX.rdContinuous
    refine ⟨fun t ↦ g t * C, hg.matrix_mul (T.isRdContinuous_const C), fun t ht ↦ ?_⟩
    have h := ((hX.mdiff_quasi t ht).hasMDerivAt.mul_const C (T.kappa_subset ht.1)).congr_kappa2
      ht fun s hs ↦ (hX.quasi_mul_const C hs).symm
    rw [h.mDeriv_eq ht.1, hgq t ht]

/-- `L(X C) = (L X) C`. -/
theorem IsInMD.LM_mul_const {X : ℝ → Matrix n m 𝕂} (hX : IsInMD T P X) (C : Matrix m k 𝕂)
    (ht : t ∈ kappa2 T) : LM T P Q (fun s ↦ X s * C) t = LM T P Q X t * C := by
  have h := ((hX.mdiff_quasi t ht).hasMDerivAt.mul_const C (T.kappa_subset ht.1)).congr_kappa2
    ht fun s hs ↦ (hX.quasi_mul_const C hs).symm
  rw [LM, LM, h.mDeriv_eq ht.1, Matrix.add_mul, Matrix.mul_assoc]

/-- If `X` solves (5.17), so does `X C` for every constant matrix `C`. -/
theorem IsSASolution.mul_const {X : ℝ → Matrix n m 𝕂} (hX : IsSASolution T P Q X)
    (C : Matrix m k 𝕂) : IsSASolution T P Q (fun s ↦ X s * C) :=
  ⟨hX.1.mul_const C, fun t ht ↦ by rw [hX.1.LM_mul_const C ht, hX.2 t ht, Matrix.zero_mul]⟩

theorem IsInMD.mDeriv_smul {X : ℝ → Matrix n m 𝕂} (hX : IsInMD T P X) (z : 𝕂)
    (ht : t ∈ T.kappa) : mDeriv T (fun s ↦ z • X s) t = z • mDeriv T X t :=
  ((hX.hasMDerivAt ht).const_smul z).mDeriv_eq ht

theorem IsInMD.quasi_smul {X : ℝ → Matrix n m 𝕂} (hX : IsInMD T P X) (z : 𝕂)
    (ht : t ∈ T.kappa) : quasi T P (fun s ↦ z • X s) t = z • quasi T P X t := by
  rw [quasi, hX.mDeriv_smul z ht, quasi, Matrix.mul_smul]

theorem IsInMD.smul {X : ℝ → Matrix n m 𝕂} (hX : IsInMD T P X) (z : 𝕂) :
    IsInMD T P (fun s ↦ z • X s) where
  mdiff t ht := ((hX.hasMDerivAt ht).const_smul z).mdiffAt
  continuousOn_quasi := by
    refine (hX.continuousOn_quasi.const_smul z).congr fun t ht ↦ ?_
    exact hX.quasi_smul z ht
  mdiff_quasi t ht :=
    (((hX.mdiff_quasi t ht).hasMDerivAt.const_smul z).congr_kappa2 ht
      fun s hs ↦ (hX.quasi_smul z hs).symm).mdiffAt
  rdContinuous := by
    obtain ⟨g, hg, hgq⟩ := hX.rdContinuous
    refine ⟨fun t ↦ z • g t, hg.comp_continuous (h := fun M ↦ z • M) (continuous_const_smul z),
      fun t ht ↦ ?_⟩
    have h := ((hX.mdiff_quasi t ht).hasMDerivAt.const_smul z).congr_kappa2
      ht fun s hs ↦ (hX.quasi_smul z hs).symm
    rw [h.mDeriv_eq ht.1, hgq t ht]

theorem IsSASolution.smul {X : ℝ → Matrix n m 𝕂} (hX : IsSASolution T P Q X) (z : 𝕂) :
    IsSASolution T P Q (fun s ↦ z • X s) := by
  refine ⟨hX.1.smul z, fun t ht ↦ ?_⟩
  have h := ((hX.1.mdiff_quasi t ht).hasMDerivAt.const_smul z).congr_kappa2
    ht fun s hs ↦ (hX.1.quasi_smul z hs).symm
  have hL := hX.2 t ht
  rw [LM] at hL ⊢
  rw [h.mDeriv_eq ht.1, Matrix.mul_smul, ← smul_add, hL, smul_zero]

end Linear

/-! ### The Wronskian -/

section Wronskian

/-- **Definition 5.40.** The (generalized) Wronskian `W(X, Y) = X* P Y^Δ - (P X^Δ)* Y`. -/
noncomputable def wronskianM (T : TimeScale) (P : ℝ → Matrix n n 𝕂) (X Y : ℝ → Matrix n m 𝕂)
    (t : ℝ) : Matrix m m 𝕂 :=
  (X t)ᴴ * quasi T P Y t - (quasi T P X t)ᴴ * Y t

/-- **Theorem 5.41 (Lagrange identity).** For `X, Y ∈ 𝔻` and `t ∈ T^{κ²}`,
`W(X, Y)^Δ(t) = X*(σ(t)) LY(t) - (LX(t))* Y(σ(t))`. -/
theorem hasMDerivAt_wronskianM (hyp : SAHyp T P Q) {X Y : ℝ → Matrix n m 𝕂} (hX : IsInMD T P X)
    (hY : IsInMD T P Y) (ht : t ∈ kappa2 T) :
    HasMDerivAt T (wronskianM T P X Y)
      ((X (T.σ t))ᴴ * LM T P Q Y t - (LM T P Q X t)ᴴ * Y (T.σ t)) t := by
  have htk := ht.1
  have htT := T.kappa_subset htk
  have h1 := (hX.hasMDerivAt htk).conjTranspose.mul (hY.mdiff_quasi t ht).hasMDerivAt htT
  have h2 := (hX.mdiff_quasi t ht).hasMDerivAt.conjTranspose.mul' (hY.hasMDerivAt htk) htT
  have e : wronskianM T P X Y = fun s ↦ (X s)ᴴ * quasi T P Y s - (quasi T P X s)ᴴ * Y s := rfl
  rw [e]
  convert h1.sub h2 using 1
  have hP : (P t)ᴴ = P t := hyp.hermitian_P t htT
  have hQ : (Q t)ᴴ = Q t := hyp.hermitian_Q t htT
  simp only [LM, quasi, conjTranspose_add, conjTranspose_mul, hP, hQ, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- **Corollary 5.42 (Abel's formula).** For solutions `X, Y` of (5.17), `W(X, Y)` is constant
on `T^κ`. -/
theorem wronskianM_eq (hyp : SAHyp T P Q) {X Y : ℝ → Matrix n m 𝕂} (hX : IsSASolution T P Q X)
    (hY : IsSASolution T P Q Y) {s t : ℝ} (hs : s ∈ T.kappa) (ht : t ∈ T.kappa) :
    wronskianM T P X Y s = wronskianM T P X Y t := by
  refine eq_of_hasMDerivAt_zero_kappa2 (fun r hr ↦ ?_) (fun r hr ↦ ?_) hs ht
  · have h := hasMDerivAt_wronskianM hyp hX.1 hY.1 hr
    rwa [hX.2 r hr, hY.2 r hr, conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero] at h
  · have hrT := T.kappa_subset hr
    have hqX := continuousWithinAt_of_continuousOn_kappa hX.1.continuousOn_quasi hrT
    have hqY := continuousWithinAt_of_continuousOn_kappa hY.1.continuousOn_quasi hrT
    have hXc : ContinuousWithinAt X T r := hX.1.continuousOn r hrT
    have hYc : ContinuousWithinAt Y T r := hY.1.continuousOn r hrT
    exact (hXc.conjTranspose'.matrix_mul' hqY).sub (hqX.conjTranspose'.matrix_mul' hYc)

/-- `W(X, X) = M - M*` with `M = X* P X^Δ`. -/
theorem wronskianM_self (X : ℝ → Matrix n m 𝕂) (t : ℝ) :
    wronskianM T P X X t = (X t)ᴴ * quasi T P X t - ((X t)ᴴ * quasi T P X t)ᴴ := by
  rw [wronskianM, conjTranspose_mul, conjTranspose_conjTranspose]

end Wronskian

/-! ### Prepared solutions -/

section Prepared

/-- **Definition 5.43 (i).** A prepared (conjoined, isotropic) solution: a solution `X` of (5.17)
with `W(X, X) = 0` on `T^κ`. -/
def IsPrepared (T : TimeScale) (P Q : ℝ → Matrix n n 𝕂) (X : ℝ → Matrix n m 𝕂) : Prop :=
  IsSASolution T P Q X ∧ ∀ t ∈ T.kappa, wronskianM T P X X t = 0

/-- **Definition 5.43 (ii).** Normalized conjoined bases: prepared solutions `X, Y` with
`W(X, Y) = I` on `T^κ`. -/
def IsNormalizedConjoinedBases [DecidableEq m] (T : TimeScale) (P Q : ℝ → Matrix n n 𝕂)
    (X Y : ℝ → Matrix n m 𝕂) : Prop :=
  IsPrepared T P Q X ∧ IsPrepared T P Q Y ∧ ∀ t ∈ T.kappa, wronskianM T P X Y t = 1

theorem wronskianM_self_eq_zero_iff {X : ℝ → Matrix n m 𝕂} :
    wronskianM T P X X t = 0 ↔ ((X t)ᴴ * quasi T P X t).IsHermitian := by
  rw [wronskianM_self, sub_eq_zero, IsHermitian, eq_comm]

/-- A solution with `X* P X^Δ` Hermitian at one point of `T^κ` is prepared. -/
theorem isPrepared_of_isHermitian (hyp : SAHyp T P Q) {X : ℝ → Matrix n m 𝕂}
    (hX : IsSASolution T P Q X) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa)
    (h : ((X t₀)ᴴ * quasi T P X t₀).IsHermitian) : IsPrepared T P Q X :=
  ⟨hX, fun t ht ↦ by
    rw [wronskianM_eq hyp hX hX ht ht₀]
    exact wronskianM_self_eq_zero_iff.mpr h⟩

/-- **Theorem 5.44.** For a solution `X` of (5.17), the following are equivalent: (i) `X` is
prepared; (ii) `X* P X^Δ` is Hermitian on `T^κ`; (iii) `X* P X^Δ` is Hermitian at some
`t₀ ∈ T^κ` (assuming `T^κ ≠ ∅`). -/
theorem isPrepared_tfae (hyp : SAHyp T P Q) (hT : T.kappa.Nonempty) {X : ℝ → Matrix n m 𝕂}
    (hX : IsSASolution T P Q X) :
    [IsPrepared T P Q X, ∀ t ∈ T.kappa, ((X t)ᴴ * quasi T P X t).IsHermitian,
      ∃ t₀ ∈ T.kappa, ((X t₀)ᴴ * quasi T P X t₀).IsHermitian].TFAE := by
  tfae_have 1 → 2 := fun h t ht ↦ wronskianM_self_eq_zero_iff.mp (h.2 t ht)
  tfae_have 2 → 3 := by
    intro h
    obtain ⟨a, ha⟩ := hT
    exact ⟨a, ha, h a ha⟩
  tfae_have 3 → 1 := by
    rintro ⟨t₀, ht₀, h⟩
    exact isPrepared_of_isHermitian hyp hX ht₀ h
  tfae_finish

theorem IsPrepared.isHermitian {X : ℝ → Matrix n m 𝕂} (hX : IsPrepared T P Q X)
    (ht : t ∈ T.kappa) : ((X t)ᴴ * quasi T P X t).IsHermitian :=
  wronskianM_self_eq_zero_iff.mp (hX.2 t ht)

/-- **Exercise 5.45.** If `X` is prepared, so is `z X` for every `z ∈ 𝕂`. -/
theorem IsPrepared.smul {X : ℝ → Matrix n m 𝕂} (hX : IsPrepared T P Q X) (z : 𝕂) :
    IsPrepared T P Q (fun s ↦ z • X s) := by
  refine ⟨hX.1.smul z, fun t ht ↦ ?_⟩
  have h := hX.2 t ht
  rw [wronskianM] at h
  rw [wronskianM, hX.1.1.quasi_smul z ht]
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub, h,
    smul_zero]

/-- More generally, if `X` is prepared, so is `X C` for every constant matrix `C`. -/
theorem IsPrepared.mul_const {k : Type*} [Fintype k] {X : ℝ → Matrix n m 𝕂}
    (hX : IsPrepared T P Q X) (C : Matrix m k 𝕂) : IsPrepared T P Q (fun s ↦ X s * C) := by
  refine ⟨hX.1.mul_const C, fun t ht ↦ ?_⟩
  have h := hX.2 t ht
  rw [wronskianM] at h
  rw [wronskianM, hX.1.1.quasi_mul_const C ht, conjTranspose_mul, conjTranspose_mul]
  calc _ = Cᴴ * ((X t)ᴴ * quasi T P X t - (quasi T P X t)ᴴ * X t) * C := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- The identity behind Lemma 5.47: `X*(σ(t)) P X(t) = X* P X + μ (P X^Δ)* X` on `T^κ`. -/
theorem IsInMD.sigma_conjTranspose_mul (hyp : SAHyp T P Q) {X : ℝ → Matrix n m 𝕂}
    (hX : IsInMD T P X) (ht : t ∈ T.kappa) :
    (X (T.σ t))ᴴ * P t * X t =
      (X t)ᴴ * P t * X t + T.μ t • ((X t)ᴴ * quasi T P X t)ᴴ := by
  have hP : (P t)ᴴ = P t := hyp.hermitian_P t (T.kappa_subset ht)
  simp only [hX.sigma ht, quasi, conjTranspose_add, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, hP, star_trivial, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_assoc]

/-- **Lemma 5.47**, first part: for a prepared solution, `X*(σ(t)) P(t) X(t)` is Hermitian on
`T^κ`. -/
theorem IsPrepared.isHermitian_sigma (hyp : SAHyp T P Q) {X : ℝ → Matrix n m 𝕂}
    (hX : IsPrepared T P Q X) (ht : t ∈ T.kappa) :
    ((X (T.σ t))ᴴ * P t * X t).IsHermitian := by
  have hP : (P t).IsHermitian := hyp.hermitian_P t (T.kappa_subset ht)
  have hA := isHermitian_conjTranspose_mul_mul (X t) hP
  have hM := hX.isHermitian ht
  rw [hX.1.1.sigma_conjTranspose_mul hyp ht, hM.eq]
  change (_ + _)ᴴ = _
  rw [conjTranspose_add, conjTranspose_smul, star_trivial, hA.eq, hM.eq]

/-- **Lemma 5.47**, second part: if `μ(t₀) > 0` and `X*(σ(t₀)) P(t₀) X(t₀)` is Hermitian for some
`t₀ ∈ T^κ`, then the solution `X` is prepared. -/
theorem isPrepared_of_isHermitian_sigma (hyp : SAHyp T P Q) {X : ℝ → Matrix n m 𝕂}
    (hX : IsSASolution T P Q X) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) (hμ : 0 < T.μ t₀)
    (h : ((X (T.σ t₀))ᴴ * P t₀ * X t₀).IsHermitian) : IsPrepared T P Q X := by
  refine isPrepared_of_isHermitian hyp hX ht₀ ?_
  have hP : (P t₀).IsHermitian := hyp.hermitian_P t₀ (T.kappa_subset ht₀)
  have e := hX.1.sigma_conjTranspose_mul hyp ht₀
  set M := (X t₀)ᴴ * quasi T P X t₀
  have hA : ((X t₀)ᴴ * P t₀ * X t₀).IsHermitian := isHermitian_conjTranspose_mul_mul _ hP
  have hMH : Mᴴ = (T.μ t₀)⁻¹ • ((X (T.σ t₀))ᴴ * P t₀ * X t₀ - (X t₀)ᴴ * P t₀ * X t₀) := by
    rw [e, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  have hMH' : Mᴴᴴ = Mᴴ := by
    rw [hMH, conjTranspose_smul, conjTranspose_sub, h.eq, hA.eq, star_trivial]
  rw [conjTranspose_conjTranspose] at hMH'
  exact hMH'.symm

/-- If `(U* M)` is Hermitian and `U` is invertible, then `M U⁻¹` is Hermitian. -/
theorem isHermitian_mul_inv_of {k : Type*} [Fintype k] [DecidableEq k] {M U : Matrix k k 𝕂}
    (hU : IsUnit U) (h : (Uᴴ * M).IsHermitian) : (M * U⁻¹).IsHermitian := by
  have e : M * U⁻¹ = (U⁻¹)ᴴ * (Uᴴ * M) * U⁻¹ := by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp hU), conjTranspose_one, Matrix.one_mul]
  rw [e]
  exact isHermitian_conjTranspose_mul_mul _ h

/-- **Lemma 5.47**, third part: for a prepared solution `X` with `X(t)` invertible on `T`, the
matrices `P X^σ X⁻¹`, `P X (X^σ)⁻¹` and `Z = P X^Δ X⁻¹` are Hermitian on `T^κ`. -/
theorem IsPrepared.isHermitian_mul_inv (hyp : SAHyp T P Q) {X : ℝ → Matrix n n 𝕂}
    (hX : IsPrepared T P Q X) (hU : ∀ t ∈ T, IsUnit (X t)) (ht : t ∈ T.kappa) :
    (P t * X (T.σ t) * (X t)⁻¹).IsHermitian ∧ (P t * X t * (X (T.σ t))⁻¹).IsHermitian ∧
      (quasi T P X t * (X t)⁻¹).IsHermitian := by
  have htT := T.kappa_subset ht
  have hP : (P t)ᴴ = P t := hyp.hermitian_P t htT
  have hS := hX.isHermitian_sigma hyp ht
  refine ⟨isHermitian_mul_inv_of (hU t htT) ?_, isHermitian_mul_inv_of (hU _ (T.sigma_mem htT)) ?_,
    isHermitian_mul_inv_of (hU t htT) (hX.isHermitian ht)⟩
  · have := hS.conjTranspose
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hP] at this
  · rwa [← Matrix.mul_assoc]

/-- The pointwise algebra of Lemma 5.48: for Hermitian `P`, `B* P A > 0` iff `A` is invertible and
`P B A⁻¹ > 0`. -/
theorem posDef_conjTranspose_mul_mul_iff_left {k : Type*} [Fintype k] [DecidableEq k]
    {A B P : Matrix k k 𝕂} (hP : P.IsHermitian) :
    (Bᴴ * P * A).PosDef ↔ IsUnit A ∧ (P * B * A⁻¹).PosDef := by
  have hdet : ∀ {M N : Matrix k k 𝕂}, IsUnit (M * N) → IsUnit N := fun h ↦ by
    rw [isUnit_iff_isUnit_det, det_mul] at h
    rw [isUnit_iff_isUnit_det]
    exact isUnit_of_mul_isUnit_right h
  constructor
  · intro h
    have hA : IsUnit A := hdet h.isUnit
    refine ⟨hA, ?_⟩
    have e : P * B * A⁻¹ = star A⁻¹ * (Bᴴ * P * A)ᴴ * A⁻¹ := by
      rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hP.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul,
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA), conjTranspose_one,
        Matrix.one_mul, Matrix.mul_assoc]
    rw [e, h.1.eq]
    exact h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit
      ((isUnit_nonsing_inv_iff).mpr hA))
  · rintro ⟨hA, h⟩
    have e : star A * (P * B * A⁻¹) * A = (Bᴴ * P * A)ᴴ := by
      rw [star_eq_conjTranspose, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right
        (h := (isUnit_iff_isUnit_det _).mp hA)]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hP.eq, Matrix.mul_assoc]
    have h' := (IsUnit.posDef_star_left_conjugate_iff hA).mpr h
    rw [e] at h'
    simpa using h'.conjTranspose

/-- The pointwise algebra of Lemma 5.48: `B* P A > 0` iff `A` is invertible and `P A B⁻¹ > 0`. -/
theorem posDef_conjTranspose_mul_mul_iff_right {k : Type*} [Fintype k] [DecidableEq k]
    {A B P : Matrix k k 𝕂} :
    (Bᴴ * P * A).PosDef ↔ IsUnit A ∧ (P * A * B⁻¹).PosDef := by
  have hdet : ∀ {M N : Matrix k k 𝕂}, IsUnit (M * N) → IsUnit N := fun h ↦ by
    rw [isUnit_iff_isUnit_det, det_mul] at h
    rw [isUnit_iff_isUnit_det]
    exact isUnit_of_mul_isUnit_right h
  have hdet' : ∀ {M N : Matrix k k 𝕂}, IsUnit (M * N) → IsUnit M := fun h ↦ by
    rw [isUnit_iff_isUnit_det, det_mul] at h
    rw [isUnit_iff_isUnit_det]
    exact isUnit_of_mul_isUnit_left h
  constructor
  · intro h
    have hA : IsUnit A := hdet h.isUnit
    have hB : IsUnit B := by
      have := hdet' (hdet' h.isUnit)
      rwa [isUnit_iff_isUnit_det, det_conjTranspose, isUnit_star, ← isUnit_iff_isUnit_det] at this
    refine ⟨hA, ?_⟩
    have e : P * A * B⁻¹ = star B⁻¹ * (Bᴴ * P * A) * B⁻¹ := by
      rw [star_eq_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul,
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hB), conjTranspose_one,
        Matrix.one_mul]
    rw [e]
    exact h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit
      ((isUnit_nonsing_inv_iff).mpr hB))
  · rintro ⟨hA, h⟩
    have hB : IsUnit B := by
      have := hdet h.isUnit
      exact (isUnit_nonsing_inv_iff).mp this
    have e : star B * (P * A * B⁻¹) * B = Bᴴ * P * A := by
      rw [star_eq_conjTranspose, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right
        (h := (isUnit_iff_isUnit_det _).mp hB), Matrix.mul_assoc]
    have h' := (IsUnit.posDef_star_left_conjugate_iff hB).mpr h
    rwa [e] at h'

/-- **Lemma 5.48.** For a solution `X` of (5.17) (`n × n`), the following are equivalent on
`T^κ`: (i) `X*(σ(t)) P(t) X(t) > 0`; (ii) `X(t)` is invertible and `P(t) X(σ(t)) X⁻¹(t) > 0`;
(iii) `X(t)` is invertible and `P(t) X(t) X⁻¹(σ(t)) > 0`. (`X` prepared is not needed: positive
definite matrices are Hermitian by definition.) -/
theorem posDef_tfae (hyp : SAHyp T P Q) (X : ℝ → Matrix n n 𝕂) :
    [∀ t ∈ T.kappa, ((X (T.σ t))ᴴ * P t * X t).PosDef,
      ∀ t ∈ T.kappa, IsUnit (X t) ∧ (P t * X (T.σ t) * (X t)⁻¹).PosDef,
      ∀ t ∈ T.kappa, IsUnit (X t) ∧ (P t * X t * (X (T.σ t))⁻¹).PosDef].TFAE := by
  have hP : ∀ t ∈ T.kappa, (P t).IsHermitian := fun t ht ↦ hyp.hermitian_P t (T.kappa_subset ht)
  tfae_have 1 ↔ 2 := forall₂_congr fun t ht ↦ posDef_conjTranspose_mul_mul_iff_left (hP t ht)
  tfae_have 1 ↔ 3 := forall₂_congr fun t ht ↦ posDef_conjTranspose_mul_mul_iff_right
  tfae_finish

end Prepared

end TimeScale.Systems
