/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.SelfAdjoint.Jacobi

/-!
# Sturm's separation and comparison theorems (Bohner & Peterson, §5.3, 5.58–5.60)

## Main definitions

* `TimeScale.Systems.IsBasisAt T P X a` (Definition 5.58).

## Main statements

* `TimeScale.Systems.isDisconjugateM_of_conjoinedBasis` (Theorem 5.59, Sturm's separation theorem).
* `TimeScale.Systems.sturm_comparison` (Theorem 5.60, Sturm's comparison theorem).
-/

@[expose] public section
open Set Filter Topology Matrix MeasureTheory
open scoped ComplexOrder

namespace TimeScale.Systems

open TimeScale TimeScale.SelfAdjoint

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale} {t : ℝ}
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {P Q : ℝ → Matrix n n 𝕂}

/-- **Definition 5.58.** A solution `X` is a basis (at `a`) if `rank [X(a); P X^Δ(a)] = n`. -/
def IsBasisAt (T : TimeScale) (P X : ℝ → Matrix n n 𝕂) (a : ℝ) : Prop :=
  (fromRows (X a) (quasi T P X a)).rank = Fintype.card n

theorem isUnit_of_rank_eq_card {A : Matrix n n 𝕂} (h : A.rank = Fintype.card n) : IsUnit A := by
  rw [← mulVec_surjective_iff_isUnit]
  have htop : LinearMap.range A.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Module.finrank_fintype_fun_eq_card]
    exact h
  intro v
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp htop v
  exact ⟨w, hw⟩

/-- For a basis, `K = X*(a) X(a) + (P X^Δ)*(a) (P X^Δ)(a)` is invertible. -/
theorem IsBasisAt.isUnit_K {X : ℝ → Matrix n n 𝕂} {a : ℝ} (h : IsBasisAt T P X a) :
    IsUnit ((X a)ᴴ * X a + (quasi T P X a)ᴴ * quasi T P X a) := by
  refine isUnit_of_rank_eq_card ?_
  have e : (X a)ᴴ * X a + (quasi T P X a)ᴴ * quasi T P X a =
      (fromRows (X a) (quasi T P X a))ᴴ * fromRows (X a) (quasi T P X a) := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  rw [e, rank_conjTranspose_mul_self]
  exact h

/-- **Theorem 5.59** (Sturm's separation theorem). If there is a conjoined basis of (5.17) with no
focal points in `(a, b]`, then (5.17) is disconjugate on `[a, b]`. -/
theorem isDisconjugateM_of_conjoinedBasis (hyp : SAHyp T P Q) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T.kappa) (hab : a < b) {X : ℝ → Matrix n n 𝕂} (hX : IsPrepared T P Q X)
    (hbasis : IsBasisAt T P X a) (hnf : HasNoFocalPoints T P X a b) :
    IsDisconjugateM T P Q a b := by
  have haκ : a ∈ T.kappa := mem_kappa_of_lt_mem ha (T.kappa_subset hb) hab
  set x := X a with hx
  set q := quasi T P X a with hq
  set K := xᴴ * x + qᴴ * q with hK
  have hKu := (isUnit_iff_isUnit_det _).mp hbasis.isUnit_K
  have hPu := (isUnit_iff_isUnit_det _).mp (hyp.isUnit_P a ha)
  obtain ⟨Y, hY, hY0, hY1⟩ := exists_isSASolution hyp haκ (-(q * K⁻¹)) ((P a)⁻¹ * x * K⁻¹)
  have hqY : quasi T P Y a = x * K⁻¹ := by
    rw [quasi, hY1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPu,
      Matrix.one_mul]
  have hXH : qᴴ * x = xᴴ * q := by
    have h := (hX.isHermitian haκ).eq
    rwa [conjTranspose_mul, conjTranspose_conjTranspose] at h
  have hWYY : wronskianM T P Y Y a = 0 := by
    simp only [wronskianM, hY0, hqY, conjTranspose_neg, conjTranspose_mul, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc qᴴ, hXH, Matrix.mul_assoc xᴴ]
    abel
  have hWXY : wronskianM T P X Y a = 1 := by
    simp only [wronskianM, hY0, hqY, Matrix.mul_neg, sub_neg_eq_add, ← Matrix.mul_assoc,
      ← Matrix.add_mul]
    rw [← hx, ← hq, ← hK, Matrix.mul_nonsing_inv _ hKu]
  have hYp : IsPrepared T P Q Y :=
    isPrepared_of_isHermitian hyp hY haκ (wronskianM_self_eq_zero_iff.mp hWYY)
  have hXY : IsNormalizedConjoinedBases T P Q X Y :=
    ⟨hX, hYp, fun t ht ↦ (wronskianM_eq hyp hX.1 hY ht haκ).trans hWXY⟩
  exact isDisconjugateM_of_isPosDefFunctional hyp ha hb hab
    (isPosDefFunctional_of_noFocalPoints hyp hXY ha hb hab hnf)

/-- Comparison of quadratic functionals: if `P ≥ P̃` and `Q ≤ Q̃`, then `ℱ̃ > 0` implies `ℱ > 0`. -/
theorem IsPosDefFunctional.mono {P' Q' : ℝ → Matrix n n 𝕂} (hyp : SAHyp T P Q)
    (hyp' : SAHyp T P' Q') (hP : ∀ t ∈ T, (P t - P' t).PosSemidef)
    (hQ : ∀ t ∈ T, (Q' t - Q t).PosSemidef) {a b : ℝ} (hab : a ≤ b)
    (h' : IsPosDefFunctional T P' Q' a b) : IsPosDefFunctional T P Q a b := by
  intro u u' hadm
  have i1 := hadm.1.integrableOn_quad hyp
  have i2 := hadm.1.integrableOn_quad hyp'
  have hge : quadFunctionalM T P' Q' a b u u' ≤ quadFunctionalM T P Q a b u u' := by
    have hd := deltaIntegral_sub' hab i1 i2
    have hnn : 0 ≤ T.deltaIntegral (fun t ↦ quadIntegrand T P Q u u' t -
        quadIntegrand T P' Q' u u' t) a b := by
      refine deltaIntegral_nonneg_of_nonneg hab (fun t ht _ _ ↦ ?_)
      have e : quadIntegrand T P Q u u' t - quadIntegrand T P' Q' u u' t =
          RCLike.re (((u' t)ᴴ * (P t - P' t) * u' t) () ()) +
            RCLike.re (((u (T.σ t))ᴴ * (Q' t - Q t) * u (T.σ t)) () ()) := by
        simp only [quadIntegrand, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, map_sub]
        ring
      rw [e]
      exact add_nonneg (re_quad_nonneg (hP t ht) _) (re_quad_nonneg (hQ t ht) _)
    rw [hd] at hnn
    simp only [quadFunctionalM]
    linarith
  obtain ⟨h0', hz'⟩ := h' u u' hadm
  exact ⟨h0'.trans hge, fun h0 ↦ hz' (le_antisymm (hge.trans h0.le) h0')⟩

/-- **Theorem 5.60** (Sturm's comparison theorem). If `P̃ ≤ P` and `Q̃ ≥ Q` on `T` and
`(P̃ X^Δ)^Δ + Q̃ X^σ = 0` is disconjugate on `[a, b]`, then so is (5.17). -/
theorem sturm_comparison {P' Q' : ℝ → Matrix n n 𝕂} (hyp : SAHyp T P Q) (hyp' : SAHyp T P' Q')
    (hP : ∀ t ∈ T, (P t - P' t).PosSemidef) (hQ : ∀ t ∈ T, (Q' t - Q t).PosSemidef) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T.kappa) (hab : a < b) (h' : IsDisconjugateM T P' Q' a b) :
    IsDisconjugateM T P Q a b :=
  isDisconjugateM_of_isPosDefFunctional hyp ha hb hab
    ((isPosDefFunctional_of_isDisconjugateM hyp' ha hb hab h').mono hyp hyp' hP hQ hab.le)

end TimeScale.Systems
