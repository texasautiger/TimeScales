/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.SelfAdjoint.Riccati

/-!
# Picone's identity (Bohner & Peterson, §5.3, Theorem 5.51 and Lemma 5.53)

## Main statements

* `TimeScale.Systems.picone` (Theorem 5.51, Picone's identity).
* `TimeScale.Systems.IsSASolution.hasMDerivAt_conjTranspose_mul_quasi` (Lemma 5.53, pointwise form).

## Implementation notes

The book states Picone's identity for `α ∈ ℝⁿ` and `u : T → ℝⁿ`, with the term `2 α* X⁻¹ u`.
Over `𝕂 = ℂ` the correct term is `α* X⁻¹ u + u* (X⁻¹)* α` (twice the real part), which is what we
use; for real data the two agree. The identity holds verbatim for `n × m`-matrix-valued `u` and
`α` (the book's case is `m = 1`), so we state it in that generality. It is stated at points
`t ∈ T^{κ²}` (the book says `T^κ`), where `Z^Δ` exists, and only uses that `X(t)` and `X(σ(t))`
are invertible, that `X` is prepared, `Y ∈ 𝔻` and `W(X, Y)(t) = I`.
-/

@[expose] public section
open Set Filter Topology Matrix

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale} {t : ℝ}
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
variable {P Q : ℝ → Matrix n n 𝕂}

/-- The algebra behind Picone's identity with `α = 0`: with `W = P + μZ` and `u^σ = u + μ u^Δ`,
`(u^Δ)* Z u + (u^σ)* (Z u^Δ + Z^Δ u^σ) = (u^Δ)* P u^Δ - (u^σ)* Q u^σ - (P u^Δ - Z u)* W⁻¹ (P u^Δ - Z u)`
when `Z^Δ = -Q - Z W⁻¹ Z`. -/
theorem picone_alg {P Z W Wi Q : Matrix n n 𝕂} {u u' us : Matrix n m 𝕂} {c : ℝ}
    (hP : Pᴴ = P) (hZ : Zᴴ = Z) (hW : W = P + c • Z) (hus : us = u + c • u')
    (h₁ : Wi * W = 1) (h₂ : W * Wi = 1) :
    u'ᴴ * (Z * u) + usᴴ * (Z * u' + (-Q - Z * Wi * Z) * us) =
      u'ᴴ * P * u' - usᴴ * Q * us - (P * u' - Z * u)ᴴ * Wi * (P * u' - Z * u) := by
  have hWh : Wᴴ = W := by rw [hW, conjTranspose_add, conjTranspose_smul, hP, hZ, star_trivial]
  have hv : P * u' - Z * u = W * u' - Z * us := by
    rw [hW, hus, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    abel
  have hA : ∀ M : Matrix n m 𝕂, W * (Wi * M) = M := fun M ↦ by
    rw [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  have hB : ∀ M : Matrix n m 𝕂, Wi * (W * M) = M := fun M ↦ by
    rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have e1 : (W * u' - Z * us)ᴴ * Wi * (W * u' - Z * us) =
      u'ᴴ * (W * u') - u'ᴴ * (Z * us) - usᴴ * (Z * u') + usᴴ * (Z * (Wi * (Z * us))) := by
    simp only [conjTranspose_sub, conjTranspose_mul, hWh, hZ, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, hA, hB]
    abel
  rw [hv, e1, hW, hus]
  simp only [conjTranspose_add, conjTranspose_smul, star_trivial, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, smul_add, smul_sub, smul_neg]
  abel

/-- **Theorem 5.51 (Picone's identity).** Let `X` be a prepared solution of (5.17), `Y ∈ 𝔻`,
`t ∈ T^{κ²}` with `X(t)`, `X(σ(t))` invertible and `W(X, Y)(t) = I`, and put `Z = P X^Δ X⁻¹`,
`D = X (X^σ)⁻¹ P⁻¹`. If `u` is `Δ`-differentiable at `t`, then at `t`
`{u* Z u + α* X⁻¹ u + u* (X⁻¹)* α - α* X⁻¹ Y α}^Δ
  = (u^Δ)* P u^Δ - (u^σ)* Q u^σ - (P u^Δ - Z u - (X⁻¹)* α)* D (P u^Δ - Z u - (X⁻¹)* α)`. -/
theorem picone (hyp : SAHyp T P Q) {X Y : ℝ → Matrix n n 𝕂} (hX : IsPrepared T P Q X)
    (hY : IsInMD T P Y) (ht : t ∈ kappa2 T) (hU₁ : IsUnit (X t)) (hU₂ : IsUnit (X (T.σ t)))
    (hW : wronskianM T P X Y t = 1) {u : ℝ → Matrix n m 𝕂} {u' : Matrix n m 𝕂}
    (hu : HasMDerivAt T u u' t) (α : Matrix n m 𝕂) :
    HasMDerivAt T (fun s ↦ (u s)ᴴ * (quasi T P X s * (X s)⁻¹ * u s) + αᴴ * ((X s)⁻¹ * u s) +
        ((X s)⁻¹ * u s)ᴴ * α - αᴴ * ((X s)⁻¹ * Y s) * α)
      (u'ᴴ * P t * u' - (u (T.σ t))ᴴ * Q t * u (T.σ t) -
        (P t * u' - quasi T P X t * (X t)⁻¹ * u t - ((X t)⁻¹)ᴴ * α)ᴴ *
          (X t * (X (T.σ t))⁻¹ * (P t)⁻¹) *
          (P t * u' - quasi T P X t * (X t)⁻¹ * u t - ((X t)⁻¹)ᴴ * α)) t := by
  have htk := ht.1
  have htT := T.kappa_subset htk
  have hU₁' := (isUnit_iff_isUnit_det _).mp hU₁
  have hU₂' := (isUnit_iff_isUnit_det _).mp hU₂
  have hPu := (isUnit_iff_isUnit_det _).mp (hyp.isUnit_P t htT)
  have hPh : (P t)ᴴ = P t := hyp.hermitian_P t htT
  -- notation at `t`
  set Xi := (X t)⁻¹ with hXi
  set Xsi := (X (T.σ t))⁻¹ with hXsi
  set D' := mDeriv T X t with hD'
  set Z := quasi T P X t * Xi with hZdef
  set us := u (T.σ t) with hus
  set Wm := P t + T.μ t • Z with hWm
  have hZh : Zᴴ = Z := (isHermitian_mul_inv_of hU₁ (hX.isHermitian htk)).eq
  have hWm' : Wm = P t * X (T.σ t) * Xi := hX.1.1.add_smul_quasi_mul_inv htk hU₁
  have hWi : Wm⁻¹ = X t * Xsi * (P t)⁻¹ := by
    rw [hWm', Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hU₁',
      Matrix.mul_assoc]
  have hWmu : IsUnit Wm.det := by
    rw [hWm', ← isUnit_iff_isUnit_det]
    exact ((hyp.isUnit_P t htT).mul hU₂).mul ((isUnit_nonsing_inv_iff).mpr hU₁)
  -- derivatives of the pieces
  have hZd := hX.hasMDerivAt_quasi_mul_inv ht hU₁ hU₂
  have hR := hX.RM_eq_zero hyp ht hU₁ hU₂
  simp only [RM] at hR
  rw [hZd.mDeriv_eq htk] at hR
  have hZd' : (-(Q t * X (T.σ t)) - quasi T P X t * (X t)⁻¹ * mDeriv T X t) * (X (T.σ t))⁻¹ =
      -Q t - Z * Wm⁻¹ * Z := by
    rw [← sub_eq_zero, ← hR]
    change _ = _ + _ + Zᴴ * Wm⁻¹ * Z
    rw [hZh]
    abel
  rw [hZd'] at hZd
  have hXd : HasMDerivAt T (fun s ↦ (X s)⁻¹) (-Xsi * D' * Xi) t :=
    (hX.1.1.hasMDerivAt htk).inv htk hU₁ hU₂
  have h1 := hu.conjTranspose.mul (hZd.mul' hu htT) htT
  have h2 := hXd.mul hu htT
  have h3 := (hXd.mul (hY.hasMDerivAt htk) htT).const_mul αᴴ htT |>.mul_const α htT
  have hall := ((h1.add (h2.const_mul αᴴ htT)).add (h2.conjTranspose.mul_const α htT)).sub h3
  convert hall using 1
  simp only [← hXsi, ← hXi, ← hD', ← hus, ← hZdef]
  -- the algebra
  have hsig : us = u t + T.μ t • u' := hu.sigma htT
  have hq : (P t)⁻¹ * quasi T P X t = D' := inv_mul_quasi hyp htT
  -- `X⁻¹ D v = (X^σ)⁻¹ (u^Δ - X^Δ X⁻¹ u)`
  have F5 : -Xsi * D' * Xi * u t + Xsi * u' = Xi * Wm⁻¹ * (P t * u' - Z * u t) := by
    rw [hWi, ← Matrix.mul_assoc Xi, ← Matrix.mul_assoc Xi, Matrix.nonsing_inv_mul _ hU₁',
      Matrix.one_mul, Matrix.mul_assoc Xsi, Matrix.mul_sub, ← Matrix.mul_assoc (P t)⁻¹,
      Matrix.nonsing_inv_mul _ hPu, Matrix.one_mul, hZdef, ← Matrix.mul_assoc (P t)⁻¹,
      ← Matrix.mul_assoc (P t)⁻¹, hq]
    simp only [Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  -- `X⁻¹ D (X⁻¹)* = (X⁻¹ Y)^Δ` by `W(X, Y) = I`
  have F6 : -Xsi * D' * Xi * Y t + Xsi * mDeriv T Y t = Xi * Wm⁻¹ * Xiᴴ := by
    have hW' : Xiᴴ = Xiᴴ * wronskianM T P X Y t := by rw [hW, Matrix.mul_one]
    rw [hW', wronskianM, hWi, ← Matrix.mul_assoc Xi, ← Matrix.mul_assoc Xi,
      Matrix.nonsing_inv_mul _ hU₁', Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc Xiᴴ,
      ← conjTranspose_mul, Matrix.mul_nonsing_inv _ hU₁', conjTranspose_one, Matrix.one_mul,
      ← Matrix.mul_assoc Xiᴴ, ← conjTranspose_mul, ← hZdef, hZh, hZdef, quasi, quasi]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P t)⁻¹ (P t), Matrix.nonsing_inv_mul _ hPu, Matrix.one_mul,
      ← Matrix.mul_assoc (P t)⁻¹ (P t), Matrix.nonsing_inv_mul _ hPu, Matrix.one_mul]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hWih : (Wm⁻¹)ᴴ = Wm⁻¹ := by
    rw [conjTranspose_nonsing_inv, hWm, conjTranspose_add, conjTranspose_smul, hPh, hZh,
      star_trivial]
  have hA := picone_alg (Q := Q t) (u := u t) (u' := u') hPh hZh rfl hsig
    (Matrix.nonsing_inv_mul _ hWmu) (Matrix.mul_nonsing_inv _ hWmu)
  -- assemble
  have e2 : αᴴ * (-Xsi * D' * Xi * u t + Xsi * u') = αᴴ * Xi * Wm⁻¹ * (P t * u' - Z * u t) := by
    rw [F5]; simp only [Matrix.mul_assoc]
  have e3 : (-Xsi * D' * Xi * u t + Xsi * u')ᴴ * α =
      (P t * u' - Z * u t)ᴴ * Wm⁻¹ * (Xiᴴ * α) := by
    rw [F5, conjTranspose_mul, conjTranspose_mul, hWih]; simp only [Matrix.mul_assoc]
  have e4 : αᴴ * (-Xsi * D' * Xi * Y t + Xsi * mDeriv T Y t) * α = αᴴ * Xi * Wm⁻¹ * (Xiᴴ * α) := by
    rw [F6]; simp only [Matrix.mul_assoc]
  rw [← hWi, e2, e3, e4, hA]
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, hWih,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- **Lemma 5.53**, pointwise form: for a solution `u` of (5.17), `(u* P u^Δ)^Δ =
(u^Δ)* P u^Δ - (u^σ)* Q u^σ` on `T^{κ²}`. -/
theorem IsSASolution.hasMDerivAt_conjTranspose_mul_quasi (hyp : SAHyp T P Q)
    {u : ℝ → Matrix n m 𝕂} (hu : IsSASolution T P Q u) (ht : t ∈ kappa2 T) :
    HasMDerivAt T (fun s ↦ (u s)ᴴ * quasi T P u s)
      ((mDeriv T u t)ᴴ * P t * mDeriv T u t - (u (T.σ t))ᴴ * Q t * u (T.σ t)) t := by
  have htT := T.kappa_subset ht.1
  have h := (hu.1.hasMDerivAt ht.1).conjTranspose.mul (hu.hasMDerivAt_quasi ht) htT
  convert h using 1
  simp only [quasi, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]

end TimeScale.Systems
