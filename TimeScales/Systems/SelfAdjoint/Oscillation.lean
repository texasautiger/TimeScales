/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.SelfAdjoint.Sturm
public import TimeScales.Systems.Matrix.Eigenvalues
public import TimeScales.SelfAdjoint.Oscillation

/-!
# Oscillation of self-adjoint matrix equations (Bohner & Peterson, §5.3, 5.61–5.71)

Throughout, `T` is unbounded above (`sup T = ∞`), written `∀ t, ∃ s ∈ T, t < s`.

## Main definitions

* `TimeScale.Systems.mIntegral T A a b`: the entrywise `Δ`-integral `∫_a^b A(t) Δt` of a matrix function.
* `TimeScale.Systems.qf M v`: the quadratic form `Re v* M v`.
* `TimeScale.Systems.IsNonoscillatory T P Q a`, `TimeScale.Systems.IsOscillatory T P Q a` (Definition 5.61).
* `TimeScale.Systems.riccatiZ T P X`, `TimeScale.Systems.riccatiF T P X`: the Riccati substitution `Z = P X^Δ X⁻¹` and
  the quadratic term `F = Z (P + μ Z)⁻¹ Z`.

## Main statements

* `TimeScale.Systems.qf_mIntegral_lt_of_posDef`, `TimeScale.Systems.posDef_of_posDef_riccati`: the estimate common to the
  proofs of Theorems 5.63 and 5.66.
* `TimeScale.Systems.oscillatory_of_lamMax_ge` (Theorem 5.63), `TimeScale.Systems.oscillatory_of_diagonal`
  (Example 5.64), `TimeScale.Systems.oscillatory_of_limsup_lamMax` (Corollary 5.65).
* `TimeScale.Systems.oscillatory_of_seq_lamMin` (Theorem 5.66), `TimeScale.Systems.oscillatory_of_lamMin_nonpos`
  (Exercise 5.67), `TimeScale.Systems.posDef_of_isNonoscillatory` (Corollary 5.68),
  `TimeScale.Systems.oscillatory_of_seq_split` (Corollary 5.69), `TimeScale.Systems.oscillatory_of_lamMin_tendsto`
  (Corollary 5.70).
* `TimeScale.Systems.oscillatory_of_trace_bound` (Theorem 5.71).

## Implementation notes

* `λ_max` and `λ_min` (`TimeScale.Systems.lamMax`, `TimeScale.Systems.lamMin`) are defined in
  `TimeScale.Systems.Matrix.Eigenvalues` for any square matrix through its Hermitian part. All estimates go
  through the quadratic form `qf`, so the integral `∫ Q` never has to be diagonalized.
* Theorem 5.50 is used in its pointwise form `riccatiZ_spec`: nonoscillation only gives
  `X*(σ(t)) P(t) X(t) > 0` on `[t₀, ∞)`, not on all of `T^κ`.
* The integrations of the Riccati equation are done with the monotonicity lemma
  `TimeScale.SelfAdjoint.le_of_hasDeltaDerivAt_nonpos`, so `F` never has to be integrated (its rd-continuity is
  not available).
-/

@[expose] public section
open Set Filter Topology Matrix MeasureTheory
open scoped ComplexOrder

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale} {t : ℝ}
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {P Q : ℝ → Matrix n n 𝕂}

/-! ### Matrix `Δ`-integrals and quadratic forms -/

/-- The entrywise `Δ`-integral `∫_a^b A(t) Δt` of a matrix function. -/
noncomputable def mIntegral (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (a b : ℝ) : Matrix n n 𝕂 :=
  Matrix.of fun i j ↦ T.deltaIntegral (fun t ↦ A t i j) a b

/-- The quadratic form `Re v* M v`. -/
noncomputable def qf (M : Matrix n n 𝕂) (v : n → 𝕂) : ℝ := RCLike.re (star v ⬝ᵥ M *ᵥ v)

omit [DecidableEq n] in
theorem qf_add (A B : Matrix n n 𝕂) (v : n → 𝕂) : qf (A + B) v = qf A v + qf B v := by
  simp only [qf, add_mulVec, dotProduct_add, map_add]

omit [DecidableEq n] in
theorem qf_sub (A B : Matrix n n 𝕂) (v : n → 𝕂) : qf (A - B) v = qf A v - qf B v := by
  simp only [qf, sub_mulVec, dotProduct_sub, map_sub]

omit [DecidableEq n] in
theorem qf_neg (A : Matrix n n 𝕂) (v : n → 𝕂) : qf (-A) v = -qf A v := by
  simp only [qf, neg_mulVec, dotProduct_neg, map_neg]

omit [DecidableEq n] in
theorem qf_smul (c : ℝ) (A : Matrix n n 𝕂) (v : n → 𝕂) : qf (c • A) v = c * qf A v := by
  simp only [qf, smul_mulVec, dotProduct_smul, RCLike.smul_re]

theorem qf_one (v : n → 𝕂) : qf 1 v = RCLike.re (star v ⬝ᵥ v) := by
  simp only [qf, one_mulVec]

omit [DecidableEq n] in
theorem qf_zero (A : Matrix n n 𝕂) : qf A 0 = 0 := by
  simp [qf]

omit [DecidableEq n] in
theorem continuous_qf (v : n → 𝕂) : Continuous fun M : Matrix n n 𝕂 ↦ qf M v := by
  unfold qf
  fun_prop

theorem hasDeltaDerivAt_qf {Z : ℝ → Matrix n n 𝕂} {Z' : Matrix n n 𝕂} (h : HasMDerivAt T Z Z' t)
    (ht : t ∈ T) (v : n → 𝕂) : T.HasDeltaDerivAt (fun s ↦ qf (Z s) v) (qf Z' v) t := by
  set x : Matrix n Unit 𝕂 := Matrix.of fun i _ ↦ v i
  have h' := ((h.const_mul xᴴ ht).mul_const x ht).re_entry
  have e : ∀ M : Matrix n n 𝕂, RCLike.re ((xᴴ * M * x) () ()) = qf M v := fun M ↦ by
    rw [quad_entry_eq]
    rfl
  simpa only [e] using h'

omit [DecidableEq n] in
theorem isRdContinuous_qf {Z : ℝ → Matrix n n 𝕂} (hZ : T.IsRdContinuous Z) (v : n → 𝕂) :
    T.IsRdContinuous (fun t ↦ qf (Z t) v) :=
  hZ.comp_continuous (continuous_qf v)

omit [DecidableEq n] in
/-- `v* (∫_a^b A Δt) v = ∫_a^b v* A v Δt`. -/
theorem qf_mIntegral {A : ℝ → Matrix n n 𝕂} (hA : T.IsRdContinuous A) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≤ b) (v : n → 𝕂) :
    qf (mIntegral T A a b) v = T.deltaIntegral (fun t ↦ qf (A t) v) a b := by
  have hI : ∀ i j, IntegrableOn (fun t ↦ A t i j) (Ico a b) T.deltaMeasure := fun i j ↦
    ((isRdContinuous_matrix_iff.mp hA) i j).integrableOn_Ico ha hb
  have hI' : ∀ i j, IntegrableOn (fun t ↦ star (v i) * (A t i j * v j)) (Ico a b)
      T.deltaMeasure := fun i j ↦ ((hI i j).mul_const _).const_mul _
  have hJ : ∀ i, IntegrableOn (fun t ↦ ∑ j, star (v i) * (A t i j * v j)) (Ico a b)
      T.deltaMeasure := fun i ↦ integrable_finsetSum _ fun j _ ↦ hI' i j
  have hK : IntegrableOn (fun t ↦ ∑ i, ∑ j, star (v i) * (A t i j * v j)) (Ico a b)
      T.deltaMeasure := integrable_finsetSum _ fun i _ ↦ hJ i
  have e1 : ∀ M : Matrix n n 𝕂, star v ⬝ᵥ M *ᵥ v = ∑ i, ∑ j, star (v i) * (M i j * v j) :=
    fun M ↦ by simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  have key : ∫ t in Ico a b, (∑ i, ∑ j, star (v i) * (A t i j * v j)) ∂T.deltaMeasure =
      star v ⬝ᵥ mIntegral T A a b *ᵥ v := by
    rw [e1, integral_finsetSum _ fun i _ ↦ hJ i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hI' i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_mul_const, mIntegral, of_apply, T.deltaIntegral_of_le _ hab]
  unfold qf
  rw [← key, ← integral_re hK, T.deltaIntegral_of_le _ hab]
  simp only [e1]

omit [DecidableEq n] in
theorem mIntegral_add_adjacent {A : ℝ → Matrix n n 𝕂} (hA : T.IsRdContinuous A) {a b c : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :
    mIntegral T A a b + mIntegral T A b c = mIntegral T A a c := by
  ext i j
  simp only [mIntegral, of_apply]
  exact T.deltaIntegral_add_adjacent ((isRdContinuous_matrix_iff.mp hA) i j) ha hb hc

omit [Fintype n] [DecidableEq n] in
theorem isHermitian_mIntegral {A : ℝ → Matrix n n 𝕂} (hA : ∀ t ∈ T, (A t).IsHermitian)
    (a b : ℝ) : (mIntegral T A a b).IsHermitian := by
  ext i j
  have hstar : ∀ f : ℝ → 𝕂, star (T.deltaIntegral f a b) =
      T.deltaIntegral (fun t ↦ star (f t)) a b := fun f ↦ by
    unfold TimeScale.deltaIntegral
    split_ifs
    · exact integral_conj.symm
    · rw [star_neg]
      exact congrArg _ integral_conj.symm
  simp only [conjTranspose_apply, mIntegral, of_apply, hstar]
  exact T.deltaIntegral_congr_on (fun t ht ↦ (hA t ht).apply i j) a b

theorem neg_sub_eq_of_add_add_eq_zero {G : Type*} [AddCommGroup G] {D B C : G}
    (h : D + B + C = 0) : -B - C = D := by
  rw [show D = D + B + C - B - C by abel, h]
  abel

omit [DecidableEq n] in
/-- `v* (B* A B) v = (Bv)* A (Bv)`. -/
theorem qf_conjTranspose_mul_mul (A B : Matrix n n 𝕂) (v : n → 𝕂) :
    qf (Bᴴ * A * B) v = qf A (B *ᵥ v) := by
  unfold qf
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

/-! ### Definition 5.61 and the Riccati substitution -/

/-- **Definition 5.61** (`sup T = ∞`). (5.17) is *nonoscillatory* on `[a, ∞)` if there are a
prepared solution `X` and `t₀ ∈ [a, ∞)` with `X*(σ(t)) P(t) X(t) > 0` for all `t ≥ t₀`. -/
def IsNonoscillatory (T : TimeScale) (P Q : ℝ → Matrix n n 𝕂) (a : ℝ) : Prop :=
  ∃ X : ℝ → Matrix n n 𝕂, IsPrepared T P Q X ∧ ∃ t₀ ∈ T, a ≤ t₀ ∧
    ∀ t ∈ T, t₀ ≤ t → ((X (T.σ t))ᴴ * P t * X t).PosDef

/-- **Definition 5.61.** (5.17) is *oscillatory* on `[a, ∞)` if it is not nonoscillatory. -/
def IsOscillatory (T : TimeScale) (P Q : ℝ → Matrix n n 𝕂) (a : ℝ) : Prop :=
  ¬ IsNonoscillatory T P Q a

/-- The Riccati substitution (5.22) `Z = P X^Δ X⁻¹`. -/
noncomputable def riccatiZ (T : TimeScale) (P X : ℝ → Matrix n n 𝕂) (t : ℝ) : Matrix n n 𝕂 :=
  quasi T P X t * (X t)⁻¹

/-- The quadratic term `F = Z (P + μ Z)⁻¹ Z` of the Riccati equation, with `Z = P X^Δ X⁻¹`. -/
noncomputable def riccatiF (T : TimeScale) (P X : ℝ → Matrix n n 𝕂) (t : ℝ) : Matrix n n 𝕂 :=
  riccatiZ T P X t * (P t + T.μ t • riccatiZ T P X t)⁻¹ * riccatiZ T P X t

/-- Pointwise form of Theorem 5.50: where `X*(σ(t)) P(t) X(t) > 0`, the Riccati substitution
`Z` is Hermitian, `P + μ Z > 0`, and `Z^Δ = -Q - Z (P + μ Z)⁻¹ Z`. -/
theorem riccatiZ_spec (hyp : SAHyp T P Q) {X : ℝ → Matrix n n 𝕂} (hX : IsPrepared T P Q X)
    (ht : t ∈ kappa2 T) (hpos : ((X (T.σ t))ᴴ * P t * X t).PosDef) :
    (riccatiZ T P X t).IsHermitian ∧ (P t + T.μ t • riccatiZ T P X t).PosDef ∧
      HasMDerivAt T (riccatiZ T P X) (-Q t - riccatiZ T P X t *
        (P t + T.μ t • riccatiZ T P X t)⁻¹ * riccatiZ T P X t) t := by
  have htk := ht.1
  have htT := T.kappa_subset htk
  have hP := hyp.hermitian_P t htT
  have h1 := (posDef_conjTranspose_mul_mul_iff_left hP).mp hpos
  have hU2 : IsUnit (X (T.σ t)) := by
    have := (posDef_conjTranspose_mul_mul_iff_right.mp hpos).2.isUnit
    rw [isUnit_iff_isUnit_det, det_mul] at this
    exact (isUnit_nonsing_inv_iff).mp ((isUnit_iff_isUnit_det _).mpr
      (isUnit_of_mul_isUnit_right this))
  have hH : (riccatiZ T P X t).IsHermitian := isHermitian_mul_inv_of h1.1 (hX.isHermitian htk)
  refine ⟨hH, ?_, ?_⟩
  · rw [riccatiZ, hX.1.1.add_smul_quasi_mul_inv htk h1.1]
    exact h1.2
  · have hd := hX.hasMDerivAt_quasi_mul_inv ht h1.1 hU2
    have hR := hX.RM_eq_zero hyp ht h1.1 hU2
    rw [RM, hd.mDeriv_eq htk] at hR
    have hZ : (quasi T P X t * (X t)⁻¹)ᴴ = quasi T P X t * (X t)⁻¹ := hH.eq
    rw [hZ] at hR
    change HasMDerivAt T (fun s ↦ quasi T P X s * (X s)⁻¹) _ t
    convert hd using 1
    exact neg_sub_eq_of_add_add_eq_zero hR

/-- The jump estimate behind (5.29) and Lemma 5.48: if `P` is Hermitian and invertible, `Z` is
Hermitian, `μ > 0` and `W = P + μ Z > 0`, then `v* (Z - μ Z W⁻¹ Z) v < v* P v / μ` for `v ≠ 0`. -/
theorem qf_jump_lt {P Z : Matrix n n 𝕂} (hP : P.IsHermitian) (hPu : IsUnit P) {μ : ℝ}
    (hμ : 0 < μ) (hW : (P + μ • Z).PosDef) {v : n → 𝕂} (hv : v ≠ 0) :
    qf Z v - μ * qf (Z * (P + μ • Z)⁻¹ * Z) v < qf P v / μ := by
  set W := P + μ • Z with hW_def
  have hWd : IsUnit W.det := (isUnit_iff_isUnit_det _).mp hW.isUnit
  have hPW : P = W - μ • Z := by rw [hW_def]; abel
  have key : μ • (Z - μ • (Z * W⁻¹ * Z)) = P - Pᴴ * W⁻¹ * P := by
    rw [hP.eq]
    conv_rhs => rw [hPW]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left (h := hWd), Matrix.nonsing_inv_mul _ hWd,
      Matrix.mul_one, smul_sub, smul_smul]
    module
  have hpos : 0 < qf W⁻¹ (P *ᵥ v) :=
    hW.inv.re_dotProduct_pos (fun h ↦ hv (mulVec_injective_of_isUnit hPu (by rw [h, mulVec_zero])))
  have e := congrArg (fun M ↦ qf M v) key
  simp only [qf_smul, qf_sub, qf_conjTranspose_mul_mul] at e
  rw [lt_div_iff₀ hμ]
  nlinarith

/-! ### Integrating the Riccati equation -/

/-- Integrating the Riccati equation (5.21) from `a₀` to `b₀` in the quadratic form `v* · v`, as in
the proofs of Theorems 5.63 and 5.66:
`v* Z(b₀) v + ∫_{a₀}^{b₀} v* Q v Δt ≤ v* (Z - μ Z (P + μ Z)⁻¹ Z)(a₀) v`. -/
theorem qf_riccatiZ_add_integral_le (hyp : SAHyp T P Q) (hT : ∀ t, ∃ s ∈ T, t < s)
    {X : ℝ → Matrix n n 𝕂} (hX : IsPrepared T P Q X) {t₀ : ℝ}
    (hpos : ∀ t ∈ T, t₀ ≤ t → ((X (T.σ t))ᴴ * P t * X t).PosDef) {a₀ b₀ : ℝ} (ha₀ : a₀ ∈ T)
    (hb₀ : b₀ ∈ T) (h1 : t₀ ≤ a₀) (h2 : a₀ < b₀) (v : n → 𝕂) :
    qf (riccatiZ T P X b₀) v + T.deltaIntegral (fun t ↦ qf (Q t) v) a₀ b₀ ≤
      qf (riccatiZ T P X a₀) v - T.μ a₀ * qf (riccatiF T P X a₀) v := by
  set Z := riccatiZ T P X with hZ_def
  set F : ℝ → Matrix n n 𝕂 := fun t ↦ Z t * (P t + T.μ t • Z t)⁻¹ * Z t with hF_def
  have hspec : ∀ t ∈ T, t₀ ≤ t → (Z t).IsHermitian ∧ (P t + T.μ t • Z t).PosDef ∧
      HasMDerivAt T Z (-Q t - F t) t := fun t ht h ↦
    riccatiZ_spec hyp hX (TimeScale.SelfAdjoint.mem_kappa2_of_unbounded hT ht) (hpos t ht h)
  have hq := isRdContinuous_qf hyp.rdContinuous_Q v
  have hF : ∀ t ∈ T, t₀ ≤ t → 0 ≤ qf (F t) v := by
    intro t ht h
    obtain ⟨hH, hW, -⟩ := hspec t ht h
    have := hW.inv.posSemidef.conjTranspose_mul_mul_same (Z t)
    rw [hH.eq] at this
    exact this.re_dotProduct_nonneg v
  have hs : T.σ a₀ ∈ T := T.sigma_mem ha₀
  have hsb : T.σ a₀ ≤ b₀ := T.sigma_le_of_lt hb₀ h2
  have hb' := (hspec b₀ hb₀ (h1.trans h2.le)).2.2
  have hmono : qf (Z b₀) v + T.deltaIntegral (fun t ↦ qf (Q t) v) a₀ b₀ ≤
      qf (Z (T.σ a₀)) v + T.deltaIntegral (fun t ↦ qf (Q t) v) a₀ (T.σ a₀) := by
    refine TimeScale.SelfAdjoint.le_of_hasDeltaDerivAt_nonpos (f := fun t ↦ qf (Z t) v +
      T.deltaIntegral (fun t ↦ qf (Q t) v) a₀ t) (f' := fun t ↦ -qf (F t) v) hs hb₀ hsb
      (fun t ht hst _ ↦ ?_) (((hasDeltaDerivAt_qf hb' hb₀ v).continuousWithinAt hb₀).add
        ((T.hasDeltaDerivAt_deltaIntegral hq ha₀ hb₀).continuousWithinAt hb₀))
    have hta : t₀ ≤ t := h1.trans ((T.le_sigma a₀).trans hst)
    obtain ⟨-, -, hd⟩ := hspec t ht hta
    refine ⟨?_, neg_nonpos.mpr (hF t ht hta)⟩
    have := (hasDeltaDerivAt_qf hd ht v).add (T.hasDeltaDerivAt_deltaIntegral hq ha₀ ht)
    convert this using 1
    simp only [qf_sub, qf_neg]
    ring
  have hσ := (hspec a₀ ha₀ h1).2.2.sigma ha₀
  rw [hσ, T.deltaIntegral_sigma (fun t ↦ qf (Q t) v) ha₀, qf_add, qf_smul, qf_sub, qf_neg,
    smul_eq_mul] at hmono
  have : qf (F a₀) v = qf (riccatiF T P X a₀) v := rfl
  calc _ ≤ _ := hmono
    _ = _ := by rw [this]; ring

/-- The key estimate: if `X*(σ(t)) P(t) X(t) > 0` for `t ≥ t₀`, then for right-scattered
`t₀ ≤ a₀ < b₀` and `v ≠ 0`,
`v* (∫_{a₀}^{b₀} Q Δt) v < v* P(a₀) v / μ(a₀) + v* P(b₀) v / μ(b₀)`. -/
theorem qf_mIntegral_lt_of_posDef (hyp : SAHyp T P Q) (hT : ∀ t, ∃ s ∈ T, t < s)
    {X : ℝ → Matrix n n 𝕂} (hX : IsPrepared T P Q X) {t₀ : ℝ}
    (hpos : ∀ t ∈ T, t₀ ≤ t → ((X (T.σ t))ᴴ * P t * X t).PosDef) {a₀ b₀ : ℝ} (ha₀ : a₀ ∈ T)
    (hb₀ : b₀ ∈ T) (h1 : t₀ ≤ a₀) (h2 : a₀ < b₀) (hμa : 0 < T.μ a₀) (hμb : 0 < T.μ b₀)
    {v : n → 𝕂} (hv : v ≠ 0) :
    qf (mIntegral T Q a₀ b₀) v < qf (P a₀) v / T.μ a₀ + qf (P b₀) v / T.μ b₀ := by
  have hle := qf_riccatiZ_add_integral_le hyp hT hX hpos ha₀ hb₀ h1 h2 v
  have hWa := (riccatiZ_spec hyp hX (TimeScale.SelfAdjoint.mem_kappa2_of_unbounded hT ha₀)
    (hpos a₀ ha₀ h1)).2.1
  have hjump := qf_jump_lt (hyp.hermitian_P a₀ ha₀) (hyp.isUnit_P a₀ ha₀) hμa hWa hv
  change _ - _ * qf (riccatiF T P X a₀) v < _ at hjump
  have hWb := (riccatiZ_spec hyp hX (TimeScale.SelfAdjoint.mem_kappa2_of_unbounded hT hb₀)
    (hpos b₀ hb₀ (h1.trans h2.le))).2.1
  have hb : 0 < qf (P b₀ + T.μ b₀ • riccatiZ T P X b₀) v := hWb.re_dotProduct_pos hv
  rw [qf_add, qf_smul] at hb
  have hZb : -qf (P b₀) v / T.μ b₀ < qf (riccatiZ T P X b₀) v := by
    rw [div_lt_iff₀ hμb]
    linarith
  rw [qf_mIntegral hyp.rdContinuous_Q ha₀ hb₀ h2.le]
  rw [neg_div] at hZb
  linarith

/-- Matrix form of the key estimate:
`P(a₀)/μ(a₀) + P(b₀)/μ(b₀) - ∫_{a₀}^{b₀} Q Δt > 0`. -/
theorem posDef_of_posDef_riccati (hyp : SAHyp T P Q) (hT : ∀ t, ∃ s ∈ T, t < s)
    {X : ℝ → Matrix n n 𝕂} (hX : IsPrepared T P Q X) {t₀ : ℝ}
    (hpos : ∀ t ∈ T, t₀ ≤ t → ((X (T.σ t))ᴴ * P t * X t).PosDef) {a₀ b₀ : ℝ} (ha₀ : a₀ ∈ T)
    (hb₀ : b₀ ∈ T) (h1 : t₀ ≤ a₀) (h2 : a₀ < b₀) (hμa : 0 < T.μ a₀) (hμb : 0 < T.μ b₀) :
    ((T.μ a₀)⁻¹ • P a₀ + (T.μ b₀)⁻¹ • P b₀ - mIntegral T Q a₀ b₀).PosDef := by
  refine posDef_of_re_pos ?_ fun v hv ↦ ?_
  · exact (((hyp.hermitian_P a₀ ha₀).smul (IsSelfAdjoint.all _)).add
      ((hyp.hermitian_P b₀ hb₀).smul (IsSelfAdjoint.all _))).sub
      (isHermitian_mIntegral hyp.hermitian_Q _ _)
  · have := qf_mIntegral_lt_of_posDef hyp hT hX hpos ha₀ hb₀ h1 h2 hμa hμb hv
    change 0 < qf _ v
    rw [qf_sub, qf_add, qf_smul, qf_smul]
    rw [div_eq_inv_mul, div_eq_inv_mul] at this
    linarith

/-! ### Theorem 5.63, Example 5.64, Corollary 5.65 -/

section LamMax

variable [Nonempty n]

omit [DecidableEq n] [Nonempty n] in
theorem ne_zero_of_re_dotProduct_eq_one {v : n → 𝕂} (h : RCLike.re (star v ⬝ᵥ v) = 1) :
    v ≠ 0 := by
  rintro rfl
  simp at h

/-- **Theorem 5.63.** Let `sup T = ∞` and `a ∈ T`. If for every `t₀ ≥ a` there are right-scattered
`t₀ ≤ a₀ < b₀` with (5.27) `λ_max(∫_{a₀}^{b₀} Q Δt) ≥ 1/μ(a₀) + 1/μ(b₀)`, then
`X^{ΔΔ} + Q X^σ = 0` (5.26) is oscillatory on `[a, ∞)`. -/
theorem oscillatory_of_lamMax_ge (hyp : SAHyp T 1 Q) (hT : ∀ t, ∃ s ∈ T, t < s) {a : ℝ}
    (h : ∀ t₀ ∈ T, a ≤ t₀ → ∃ a₀ ∈ T, ∃ b₀ ∈ T, t₀ ≤ a₀ ∧ a₀ < b₀ ∧ 0 < T.μ a₀ ∧
      0 < T.μ b₀ ∧ 1 / T.μ a₀ + 1 / T.μ b₀ ≤ lamMax (mIntegral T Q a₀ b₀)) :
    IsOscillatory T 1 Q a := by
  rintro ⟨X, hX, t₀, ht₀, hat₀, hpos⟩
  obtain ⟨a₀, ha₀, b₀, hb₀, h1, h2, hμa, hμb, hint⟩ := h t₀ ht₀ hat₀
  obtain ⟨v, hv1, hv⟩ := exists_re_dotProduct_eq_lamMax (mIntegral T Q a₀ b₀)
  have := qf_mIntegral_lt_of_posDef hyp hT hX hpos ha₀ hb₀ h1 h2 hμa hμb
    (ne_zero_of_re_dotProduct_eq_one hv1)
  simp only [Pi.one_apply, qf_one, hv1] at this
  rw [show qf (mIntegral T Q a₀ b₀) v = lamMax (mIntegral T Q a₀ b₀) from hv] at this
  linarith

/-- **Example 5.64** (abstract form). Let `Q = diag(q₁, …, qₙ)` with real rd-continuous `qᵢ`, and
let `i` be an index such that for every `t₀ ≥ a` there are `t₀ ≤ a₀ < b₀` with
`μ(a₀) = μ(b₀) = 1/2` and `∫_{a₀}^{b₀} q_i(t) Δt ≥ 4`. Then (5.26) is oscillatory on `[a, ∞)`. In
the book `T = ⋃_k [k, k + 1/2]`, `a₀ = k₀ + 1/2`, `b₀ = k₀ + l₀ + 1/2`, and the integral
condition is (5.30) for `q₁`. -/
theorem oscillatory_of_diagonal {q : n → ℝ → ℝ}
    (hyp : SAHyp T 1 (fun t ↦ diagonal fun j ↦ (q j t : 𝕂))) (hT : ∀ t, ∃ s ∈ T, t < s)
    {a : ℝ} (i : n)
    (h : ∀ t₀ ∈ T, a ≤ t₀ → ∃ a₀ ∈ T, ∃ b₀ ∈ T, t₀ ≤ a₀ ∧ a₀ < b₀ ∧ T.μ a₀ = 1 / 2 ∧
      T.μ b₀ = 1 / 2 ∧ 4 ≤ T.deltaIntegral (q i) a₀ b₀) :
    IsOscillatory T 1 (fun t ↦ diagonal fun j ↦ (q j t : 𝕂)) a := by
  refine oscillatory_of_lamMax_ge hyp hT fun t₀ ht₀ hat₀ ↦ ?_
  obtain ⟨a₀, ha₀, b₀, hb₀, h1, h2, hμa, hμb, hint⟩ := h t₀ ht₀ hat₀
  refine ⟨a₀, ha₀, b₀, hb₀, h1, h2, by rw [hμa]; norm_num, by rw [hμb]; norm_num, ?_⟩
  have hle := re_dotProduct_le_lamMax (mIntegral T (fun t ↦ diagonal fun j ↦ (q j t : 𝕂)) a₀ b₀)
    (Pi.single i 1)
  change qf _ _ ≤ _ at hle
  rw [qf_mIntegral hyp.rdContinuous_Q ha₀ hb₀ h2.le] at hle
  have e : ∀ t, qf (diagonal fun j ↦ (q j t : 𝕂)) (Pi.single i 1) = q i t := fun t ↦ by
    simp [qf]
  simp only [e] at hle
  rw [hμa, hμb]
  have : RCLike.re (star (Pi.single i 1 : n → 𝕂) ⬝ᵥ Pi.single i 1) = 1 := by simp
  rw [this, mul_one] at hle
  norm_num
  linarith

/-- **Corollary 5.65** (largest eigenvalue theorem). Let `sup T = ∞` and `a ∈ T`. If `t_k → ∞`
in `T` with `μ(t_k) ≥ K > 0` and (5.31) `limsup_{k→∞} λ_max(∫_a^{t_k} Q Δt) = +∞`, then (5.26) is
oscillatory on `[a, ∞)`. -/
theorem oscillatory_of_limsup_lamMax (hyp : SAHyp T 1 Q) (hT : ∀ t, ∃ s ∈ T, t < s) {a : ℝ}
    (ha : a ∈ T) {tk : ℕ → ℝ} (htk : ∀ k, tk k ∈ T) (hlim : Tendsto tk atTop atTop) {K : ℝ}
    (hK : 0 < K) (hμ : ∀ k, K ≤ T.μ (tk k))
    (hsup : ∀ M : ℝ, ∀ N : ℕ, ∃ k ≥ N, M ≤ lamMax (mIntegral T Q a (tk k))) :
    IsOscillatory T 1 Q a := by
  refine oscillatory_of_lamMax_ge hyp hT fun t₀ _ _ ↦ ?_
  obtain ⟨k₀, hk₀⟩ := (hlim.eventually_ge_atTop t₀).exists
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop (tk k₀))
  obtain ⟨k, hkN, hk⟩ := hsup (2 / K + lamMax (mIntegral T Q a (tk k₀))) N
  have hlt := hN k hkN
  refine ⟨tk k₀, htk k₀, tk k, htk k, hk₀, hlt, hK.trans_le (hμ k₀), hK.trans_le (hμ k), ?_⟩
  have hadd := lamMax_add_le (mIntegral T Q a (tk k₀)) (mIntegral T Q (tk k₀) (tk k))
  rw [mIntegral_add_adjacent hyp.rdContinuous_Q ha (htk k₀) (htk k)] at hadd
  have e1 : 1 / T.μ (tk k₀) ≤ 1 / K := one_div_le_one_div_of_le hK (hμ k₀)
  have e2 : 1 / T.μ (tk k) ≤ 1 / K := one_div_le_one_div_of_le hK (hμ k)
  have e3 : 2 / K = 1 / K + 1 / K := by ring
  linarith

end LamMax

/-! ### Theorem 5.66, Exercise 5.67, Corollaries 5.68–5.70 -/

/-- **Exercise 5.67.** Let `sup T = ∞` and `a ∈ T`. If for every `t₀ ≥ a` there are right-scattered
`t₀ ≤ a₀ < b₀` with `λ_min(P(a₀)/μ(a₀) + P(b₀)/μ(b₀) - ∫_{a₀}^{b₀} Q Δs) ≤ 0`, then (5.17) is
oscillatory on `[a, ∞)`. -/
theorem oscillatory_of_lamMin_nonpos [Nonempty n] (hyp : SAHyp T P Q)
    (hT : ∀ t, ∃ s ∈ T, t < s) {a : ℝ}
    (h : ∀ t₀ ∈ T, a ≤ t₀ → ∃ a₀ ∈ T, ∃ b₀ ∈ T, t₀ ≤ a₀ ∧ a₀ < b₀ ∧ 0 < T.μ a₀ ∧
      0 < T.μ b₀ ∧ lamMin ((T.μ a₀)⁻¹ • P a₀ + (T.μ b₀)⁻¹ • P b₀ - mIntegral T Q a₀ b₀) ≤ 0) :
    IsOscillatory T P Q a := by
  rintro ⟨X, hX, t₀, ht₀, hat₀, hpos⟩
  obtain ⟨a₀, ha₀, b₀, hb₀, h1, h2, hμa, hμb, hint⟩ := h t₀ ht₀ hat₀
  exact absurd hint (not_le.mpr (lamMin_pos_of_posDef
    (posDef_of_posDef_riccati hyp hT hX hpos ha₀ hb₀ h1 h2 hμa hμb)))

/-- **Theorem 5.66.** Let `sup T = ∞` and `a ∈ T`. Let `t_k → ∞` with `μ(t_k) > 0`, and let `τ_k`
satisfy `σ(τ_k) > τ_k ≥ σ(t_k)` and
`λ_min(P(t_k)/μ(t_k) + P(τ_k)/μ(τ_k) - ∫_{t_k}^{τ_k} Q Δs) ≤ 0`. Then (5.17) is oscillatory on
`[a, ∞)`. -/
theorem oscillatory_of_seq_lamMin [Nonempty n] (hyp : SAHyp T P Q) (hT : ∀ t, ∃ s ∈ T, t < s)
    {a : ℝ} {tk τ : ℕ → ℝ} (htk : ∀ k, tk k ∈ T) (hτ : ∀ k, τ k ∈ T)
    (hlim : Tendsto tk atTop atTop) (hμ : ∀ k, 0 < T.μ (tk k)) (hτσ : ∀ k, τ k < T.σ (τ k))
    (hστ : ∀ k, T.σ (tk k) ≤ τ k)
    (hD : ∀ k, lamMin ((T.μ (tk k))⁻¹ • P (tk k) + (T.μ (τ k))⁻¹ • P (τ k) -
      mIntegral T Q (tk k) (τ k)) ≤ 0) :
    IsOscillatory T P Q a := by
  refine oscillatory_of_lamMin_nonpos hyp hT fun t₀ _ _ ↦ ?_
  obtain ⟨k, hk⟩ := (hlim.eventually_ge_atTop t₀).exists
  exact ⟨tk k, htk k, τ k, hτ k, hk, ((T.mu_pos_iff _).mp (hμ k)).trans_le (hστ k), hμ k,
    (T.mu_pos_iff _).mpr (hτσ k), hD k⟩

/-- **Corollary 5.68.** Let `sup T = ∞` and `a ∈ T`. If (5.17) is nonoscillatory on `[a, ∞)`,
then for every strictly increasing `t_k → ∞` in `T` with `μ(t_k) > 0` there is `N` with
`D_k = P(t_k)/μ(t_k) + P(t_{k+1})/μ(t_{k+1}) - ∫_{t_k}^{t_{k+1}} Q Δs > 0` for `k ≥ N`. -/
theorem posDef_of_isNonoscillatory (hyp : SAHyp T P Q) (hT : ∀ t, ∃ s ∈ T, t < s) {a : ℝ}
    (hnon : IsNonoscillatory T P Q a) {tk : ℕ → ℝ} (htk : ∀ k, tk k ∈ T) (hmono : StrictMono tk)
    (hlim : Tendsto tk atTop atTop) (hμ : ∀ k, 0 < T.μ (tk k)) :
    ∃ N, ∀ k ≥ N, ((T.μ (tk k))⁻¹ • P (tk k) + (T.μ (tk (k + 1)))⁻¹ • P (tk (k + 1)) -
      mIntegral T Q (tk k) (tk (k + 1))).PosDef := by
  obtain ⟨X, hX, t₀, -, -, hpos⟩ := hnon
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop t₀)
  exact ⟨N, fun k hk ↦ posDef_of_posDef_riccati hyp hT hX hpos (htk k) (htk (k + 1)) (hN k hk)
    (hmono (Nat.lt_succ_self k)) (hμ k) (hμ (k + 1))⟩

/-- The estimate in the proof of Corollary 5.69: if `∫_t^s Q ≥ P(t)/μ(t)` and
`λ_min(P(τ)/μ(τ) - ∫_s^τ Q) ≤ 0`, then `λ_min(P(t)/μ(t) + P(τ)/μ(τ) - ∫_t^τ Q) ≤ 0`. -/
theorem lamMin_le_zero_of_split [Nonempty n] (hyp : SAHyp T P Q) {t s τ : ℝ} (ht : t ∈ T)
    (hs : s ∈ T) (hτ : τ ∈ T)
    (h1 : (mIntegral T Q t s - (T.μ t)⁻¹ • P t).PosSemidef)
    (h2 : lamMin ((T.μ τ)⁻¹ • P τ - mIntegral T Q s τ) ≤ 0) :
    lamMin ((T.μ t)⁻¹ • P t + (T.μ τ)⁻¹ • P τ - mIntegral T Q t τ) ≤ 0 := by
  have e : (T.μ t)⁻¹ • P t + (T.μ τ)⁻¹ • P τ - mIntegral T Q t τ =
      ((T.μ τ)⁻¹ • P τ - mIntegral T Q s τ) - (mIntegral T Q t s - (T.μ t)⁻¹ • P t) := by
    rw [← mIntegral_add_adjacent hyp.rdContinuous_Q ht hs hτ]
    abel
  rw [e]
  linarith [lamMin_sub_le ((T.μ τ)⁻¹ • P τ - mIntegral T Q s τ)
    (mIntegral T Q t s - (T.μ t)⁻¹ • P t), lamMin_nonneg_of_posSemidef h1]

/-- **Corollary 5.69.** Let `sup T = ∞` and `a ∈ T`. Let `t_k → ∞` with `μ(t_k) > 0`, and let
`s_k, τ_k` satisfy `σ(τ_k) > τ_k ≥ s_k ≥ σ(t_k)`, `∫_{t_k}^{s_k} Q Δt ≥ P(t_k)/μ(t_k)` and
`λ_min(P(τ_k)/μ(τ_k) - ∫_{s_k}^{τ_k} Q Δt) ≤ 0`. Then (5.17) is oscillatory on `[a, ∞)`. (The book
also asks `σ(s_k) > s_k` and `τ_k ≥ σ(s_k)`; neither is needed.) -/
theorem oscillatory_of_seq_split [Nonempty n] (hyp : SAHyp T P Q) (hT : ∀ t, ∃ s ∈ T, t < s)
    {a : ℝ} {tk sk τ : ℕ → ℝ} (htk : ∀ k, tk k ∈ T) (hsk : ∀ k, sk k ∈ T) (hτ : ∀ k, τ k ∈ T)
    (hlim : Tendsto tk atTop atTop) (hμ : ∀ k, 0 < T.μ (tk k)) (hτσ : ∀ k, τ k < T.σ (τ k))
    (hsτ : ∀ k, sk k ≤ τ k) (hσs : ∀ k, T.σ (tk k) ≤ sk k)
    (h1 : ∀ k, (mIntegral T Q (tk k) (sk k) - (T.μ (tk k))⁻¹ • P (tk k)).PosSemidef)
    (h2 : ∀ k, lamMin ((T.μ (τ k))⁻¹ • P (τ k) - mIntegral T Q (sk k) (τ k)) ≤ 0) :
    IsOscillatory T P Q a :=
  oscillatory_of_seq_lamMin hyp hT htk hτ hlim hμ hτσ (fun k ↦ (hσs k).trans (hsτ k))
    fun k ↦ lamMin_le_zero_of_split hyp (htk k) (hsk k) (hτ k) (h1 k) (h2 k)

/-- **Corollary 5.70.** Let `sup T = ∞` and `a ∈ T`. Suppose (5.32)
`λ_min(∫_{t₁}^t Q Δs) → ∞` as `t → ∞`, and (5.33): for each `T₀ ≥ a` there is `t ≥ T₀` with
`μ(t) > 0` and `λ_min(P(t)/μ(t) - ∫_{T₀}^t Q Δs) ≤ 0`. Then (5.17) is oscillatory on `[a, ∞)`. -/
theorem oscillatory_of_lamMin_tendsto [Nonempty n] (hyp : SAHyp T P Q)
    (hT : ∀ t, ∃ s ∈ T, t < s) {a t₁ : ℝ} (ht₁ : t₁ ∈ T)
    (h32 : ∀ M : ℝ, ∃ R, ∀ t ∈ T, R ≤ t → M ≤ lamMin (mIntegral T Q t₁ t))
    (h33 : ∀ T₀ ∈ T, a ≤ T₀ → ∃ t ∈ T, T₀ ≤ t ∧ 0 < T.μ t ∧
      lamMin ((T.μ t)⁻¹ • P t - mIntegral T Q T₀ t) ≤ 0) :
    IsOscillatory T P Q a := by
  refine oscillatory_of_lamMin_nonpos hyp hT fun t₀ ht₀ hat₀ ↦ ?_
  obtain ⟨t, ht, ht₀t, hμt, -⟩ := h33 t₀ ht₀ hat₀
  set c := lamMin (-mIntegral T Q t₁ t - (T.μ t)⁻¹ • P t)
  obtain ⟨R, hR⟩ := h32 (-c)
  obtain ⟨s, hs, hRs⟩ := hT (max R (T.σ t))
  have hsσ : T.σ t ≤ s := (le_max_right _ _).trans hRs.le
  have hpsd : (mIntegral T Q t s - (T.μ t)⁻¹ • P t).PosSemidef := by
    refine posSemidef_of_lamMin_nonneg ((isHermitian_mIntegral hyp.hermitian_Q _ _).sub
      ((hyp.hermitian_P t ht).smul (IsSelfAdjoint.all _))) ?_
    have e : mIntegral T Q t s - (T.μ t)⁻¹ • P t =
        mIntegral T Q t₁ s + (-mIntegral T Q t₁ t - (T.μ t)⁻¹ • P t) := by
      rw [← mIntegral_add_adjacent hyp.rdContinuous_Q ht₁ ht hs]
      abel
    rw [e]
    linarith [lamMin_add_lamMin_le (mIntegral T Q t₁ s)
      (-mIntegral T Q t₁ t - (T.μ t)⁻¹ • P t), hR s hs ((le_max_left _ _).trans hRs.le)]
  obtain ⟨τ, hτ, hsτ, hμτ, hτ0⟩ := h33 s hs (hat₀.trans (ht₀t.trans
    (((T.le_sigma t)).trans hsσ)))
  exact ⟨t, ht, τ, hτ, ht₀t, ((T.mu_pos_iff _).mp hμt).trans_le (hsσ.trans hsτ), hμt, hμτ,
    lamMin_le_zero_of_split hyp ht hs hτ hpsd hτ0⟩

/-! ### Theorem 5.71 -/

theorem qf_single (A : Matrix n n 𝕂) (i : n) : qf A (Pi.single i 1) = RCLike.re (A i i) := by
  simp [qf]

theorem sum_qf_single (A : Matrix n n 𝕂) :
    ∑ i, qf A (Pi.single i 1) = RCLike.re (trace A) := by
  simp only [qf_single, trace, diag_apply, map_sum]

/-- Summing the one-step estimate `qf_riccatiZ_add_integral_le` along `t₀ ≤ t_0 < t_1 < ⋯`:
`v* Z(t_k) v + ∫_{t_0}^{t_k} v* Q v Δt + Σ_{j<k} μ(t_j) v* F(t_j) v ≤ v* Z(t_0) v` with
`F = Z (P + μ Z)⁻¹ Z`. -/
theorem qf_riccatiZ_chain (hyp : SAHyp T P Q) (hT : ∀ t, ∃ s ∈ T, t < s)
    {X : ℝ → Matrix n n 𝕂} (hX : IsPrepared T P Q X) {t₀ : ℝ}
    (hpos : ∀ t ∈ T, t₀ ≤ t → ((X (T.σ t))ᴴ * P t * X t).PosDef) {tk : ℕ → ℝ}
    (htk : ∀ k, tk k ∈ T) (hmono : StrictMono tk) (h0 : t₀ ≤ tk 0) (v : n → 𝕂) (k : ℕ) :
    qf (riccatiZ T P X (tk k)) v + T.deltaIntegral (fun t ↦ qf (Q t) v) (tk 0) (tk k) +
      ∑ j ∈ Finset.range k, T.μ (tk j) * qf (riccatiF T P X (tk j)) v ≤
      qf (riccatiZ T P X (tk 0)) v := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : t₀ ≤ tk k := h0.trans (hmono.monotone (Nat.zero_le k))
    have hstep := qf_riccatiZ_add_integral_le hyp hT hX hpos (htk k) (htk (k + 1)) hk
      (hmono (Nat.lt_succ_self k)) v
    rw [← T.deltaIntegral_add_adjacent (isRdContinuous_qf hyp.rdContinuous_Q v) (htk 0) (htk k)
      (htk (k + 1)), Finset.sum_range_succ]
    linarith

/-- **Theorem 5.71.** Let `sup T = ∞` and `a ∈ T`. Suppose that for each `t₀ ≥ a` there is a
strictly increasing sequence `t_0 < t_1 < ⋯` in `[t₀, ∞)` and a constant `K > 0` with
`μ(t_k) ≥ K`, such that `lim inf_{k→∞} λ_max(∫_{t_0}^{t_k} Q Δt) ≥ 1/μ(t_0)` and
`tr(∫_{t_0}^{t_k} Q Δt) ≥ M` for some constant `M`. Then (5.26) is oscillatory on `[a, ∞)`.
(The book indexes the sequence from `1`; the upper bound `μ(t_k) ≤ K₂` and `t_k → ∞` are not
needed.) -/
theorem oscillatory_of_trace_bound [Nonempty n] (hyp : SAHyp T 1 Q)
    (hT : ∀ t, ∃ s ∈ T, t < s) {a : ℝ}
    (h : ∀ t₀ ∈ T, a ≤ t₀ → ∃ tk : ℕ → ℝ, (∀ k, tk k ∈ T) ∧ StrictMono tk ∧ t₀ ≤ tk 0 ∧
      ∃ K : ℝ, 0 < K ∧ (∀ k, K ≤ T.μ (tk k)) ∧
      (∀ ε > 0, ∀ᶠ k in atTop, 1 / T.μ (tk 0) - ε < lamMax (mIntegral T Q (tk 0) (tk k))) ∧
      ∃ M : ℝ, ∀ k, M ≤ RCLike.re (trace (mIntegral T Q (tk 0) (tk k)))) :
    IsOscillatory T 1 Q a := by
  rintro ⟨X, hX, t₀, ht₀, hat₀, hpos⟩
  obtain ⟨tk, htk, hmono, h0, K, hK, hμ, hlim, M, hM⟩ := h t₀ ht₀ hat₀
  have hμpos : ∀ k, 0 < T.μ (tk k) := fun k ↦ hK.trans_le (hμ k)
  have hge : ∀ k, t₀ ≤ tk k := fun k ↦ h0.trans (hmono.monotone (Nat.zero_le k))
  have hspec : ∀ k, (riccatiZ T 1 X (tk k)).IsHermitian ∧
      (1 + T.μ (tk k) • riccatiZ T 1 X (tk k)).PosDef := fun k ↦
    let h := riccatiZ_spec hyp hX (TimeScale.SelfAdjoint.mem_kappa2_of_unbounded hT (htk k))
      (hpos _ (htk k) (hge k))
    ⟨h.1, h.2.1⟩
  have hFpsd : ∀ k, (riccatiF T 1 X (tk k)).PosSemidef := fun k ↦ by
    have := (hspec k).2.inv.posSemidef.conjTranspose_mul_mul_same (riccatiZ T 1 X (tk k))
    rw [(hspec k).1.eq] at this
    exact this
  have hsingle : ∀ i : n, (Pi.single i 1 : n → 𝕂) ≠ 0 := fun i h ↦ by
    simpa using congrFun h i
  -- Step 1: `Σ_j μ(t_j) tr F(t_j)` is bounded, so `tr F(t_j) → 0`.
  have hFnn : ∀ j, 0 ≤ RCLike.re (trace (riccatiF T 1 X (tk j))) := fun j ↦ by
    rw [← sum_qf_single]
    exact Finset.sum_nonneg fun i _ ↦ (hFpsd j).re_dotProduct_nonneg _
  have hZi : ∀ k i, -1 / K ≤ qf (riccatiZ T 1 X (tk k)) (Pi.single i 1) := by
    intro k i
    have hp : 0 < qf (1 + T.μ (tk k) • riccatiZ T 1 X (tk k)) (Pi.single i 1) :=
      (hspec k).2.re_dotProduct_pos (hsingle i)
    rw [qf_add, qf_smul, qf_single (1 : Matrix n n 𝕂)] at hp
    simp only [one_apply_eq, RCLike.one_re] at hp
    have h1 : -1 / T.μ (tk k) < qf (riccatiZ T 1 X (tk k)) (Pi.single i 1) := by
      rw [div_lt_iff₀ (hμpos k)]
      linarith
    have h2 : -1 / K ≤ -1 / T.μ (tk k) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le hK (hμ k)
    linarith
  have hZlow : ∀ k, -(Fintype.card n : ℝ) / K ≤ RCLike.re (trace (riccatiZ T 1 X (tk k))) := by
    intro k
    rw [← sum_qf_single]
    calc -(Fintype.card n : ℝ) / K = ∑ _i : n, -1 / K := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hZi k i
  have hbound : ∀ k, ∑ j ∈ Finset.range k, T.μ (tk j) * RCLike.re (trace (riccatiF T 1 X (tk j)))
      ≤ RCLike.re (trace (riccatiZ T 1 X (tk 0))) + Fintype.card n / K - M := by
    intro k
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      qf_riccatiZ_chain hyp hT hX hpos htk hmono h0 (Pi.single i 1) k
    simp only [Finset.sum_add_distrib] at hsum
    have e1 : ∑ i : n, ∑ j ∈ Finset.range k, T.μ (tk j) * qf (riccatiF T 1 X (tk j))
        (Pi.single i 1) = ∑ j ∈ Finset.range k, T.μ (tk j) *
          RCLike.re (trace (riccatiF T 1 X (tk j))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, sum_qf_single]
    have e2 : ∑ i : n, T.deltaIntegral (fun t ↦ qf (Q t) (Pi.single i 1)) (tk 0) (tk k) =
        RCLike.re (trace (mIntegral T Q (tk 0) (tk k))) := by
      rw [← sum_qf_single]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [qf_mIntegral hyp.rdContinuous_Q (htk 0) (htk k) (hmono.monotone (Nat.zero_le k))]
    rw [e1, e2, sum_qf_single, sum_qf_single] at hsum
    have := hZlow k
    have := hM k
    rw [neg_div] at *
    linarith
  have hsumm : Summable fun j ↦ T.μ (tk j) * RCLike.re (trace (riccatiF T 1 X (tk j))) :=
    summable_of_sum_range_le (fun j ↦ mul_nonneg (hμpos j).le (hFnn j)) hbound
  have hFtend : Tendsto (fun j ↦ RCLike.re (trace (riccatiF T 1 X (tk j)))) atTop (𝓝 0) := by
    refine squeeze_zero hFnn (fun j ↦ ?_) (by simpa using hsumm.tendsto_atTop_zero.div_const K)
    rw [le_div_iff₀ hK, mul_comm]
    exact mul_le_mul_of_nonneg_right (hμ j) (hFnn j)
  -- Step 2: `lim inf λ_min(Z(t_k)) ≥ 0`.
  have hZmin : ∀ δ > 0, ∀ᶠ k in atTop, -δ < lamMin (riccatiZ T 1 X (tk k)) := by
    intro δ hδ
    filter_upwards [hFtend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ ^ 2))]
      with k hk
    by_contra hcon
    have hd : lamMin (riccatiZ T 1 X (tk k)) ≤ -δ := not_lt.mp hcon
    obtain ⟨v, hv1, hv⟩ := exists_mulVec_eq_lamMin (hspec k).1
    set d := lamMin (riccatiZ T 1 X (tk k))
    set μk := T.μ (tk k)
    set W := 1 + μk • riccatiZ T 1 X (tk k) with hW_def
    have hWv : W *ᵥ v = ((1 + μk * d : ℝ) : 𝕂) • v := by
      rw [hW_def, add_mulVec, one_mulVec, smul_mulVec, hv]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]
      push_cast
      ring
    have hc : 0 < 1 + μk * d := by
      have hp : 0 < qf W v := (hspec k).2.re_dotProduct_pos (ne_zero_of_re_dotProduct_eq_one hv1)
      rwa [qf, hWv, dotProduct_smul, smul_eq_mul, RCLike.re_ofReal_mul, hv1, mul_one] at hp
    have hWd : IsUnit W.det := (isUnit_iff_isUnit_det _).mp (hspec k).2.isUnit
    have hc' : ((1 + μk * d : ℝ) : 𝕂) ≠ 0 := by exact_mod_cast hc.ne'
    have hWinv : W⁻¹ *ᵥ v = (((1 + μk * d : ℝ) : 𝕂))⁻¹ • v := by
      have e : W⁻¹ *ᵥ (W *ᵥ v) = v := by rw [mulVec_mulVec, nonsing_inv_mul _ hWd, one_mulVec]
      rw [hWv, mulVec_smul] at e
      calc W⁻¹ *ᵥ v = (((1 + μk * d : ℝ) : 𝕂))⁻¹ • (((1 + μk * d : ℝ) : 𝕂) • W⁻¹ *ᵥ v) := by
            rw [smul_smul, inv_mul_cancel₀ hc', one_smul]
        _ = _ := by rw [e]
    have hFv : riccatiF T 1 X (tk k) *ᵥ v = ((d ^ 2 * (1 + μk * d)⁻¹ : ℝ) : 𝕂) • v := by
      have e : riccatiF T 1 X (tk k) = riccatiZ T 1 X (tk k) * W⁻¹ * riccatiZ T 1 X (tk k) := rfl
      rw [e, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_smul, hWinv]
      simp only [mulVec_smul, hv, smul_smul]
      congr 1
      push_cast
      field_simp
    have hqF : qf (riccatiF T 1 X (tk k)) v = d ^ 2 * (1 + μk * d)⁻¹ := by
      rw [qf, hFv, dotProduct_smul, smul_eq_mul, RCLike.re_ofReal_mul, hv1, mul_one]
    have hle := (hFpsd k).re_dotProduct_le_trace v
    change qf _ v ≤ _ at hle
    rw [hqF, hv1, mul_one] at hle
    have hμk : 0 < μk := hμpos k
    have h1 : 1 + μk * d ≤ 1 := by nlinarith
    have h2 : 1 ≤ (1 + μk * d)⁻¹ := one_le_inv_iff₀.mpr ⟨hc, h1⟩
    have h3 : d ^ 2 ≤ d ^ 2 * (1 + μk * d)⁻¹ := le_mul_of_one_le_right (sq_nonneg d) h2
    have h4 : δ ^ 2 ≤ d ^ 2 := by nlinarith
    linarith
  -- Step 3: `λ_max(Z(t_0) (I + μ(t_0) Z(t_0))⁻¹) < 1/μ(t_0)`.
  set G := riccatiZ T 1 X (tk 0) - T.μ (tk 0) • riccatiF T 1 X (tk 0) with hG_def
  have hG : lamMax G < 1 / T.μ (tk 0) := by
    obtain ⟨u, hu1, hu⟩ := exists_re_dotProduct_eq_lamMax G
    have hj := qf_jump_lt (P := 1) isHermitian_one isUnit_one (hμpos 0) (hspec 0).2
      (ne_zero_of_re_dotProduct_eq_one hu1)
    change _ - _ * qf (riccatiF T 1 X (tk 0)) u < _ at hj
    rw [qf_one, hu1] at hj
    have : qf G u = lamMax G := hu
    rw [hG_def, qf_sub, qf_smul] at this
    linarith
  -- Step 4: contradiction.
  set ε := 1 / T.μ (tk 0) - lamMax G
  have hε : 0 < ε := sub_pos.mpr hG
  obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := (((hlim (ε / 2) (by positivity)).and
    (hZmin (ε / 2) (by positivity))).and (eventually_ge_atTop 1)).exists
  obtain ⟨w, hw1, hw⟩ := exists_re_dotProduct_eq_lamMax (mIntegral T Q (tk 0) (tk k))
  have hstep := qf_riccatiZ_add_integral_le hyp hT hX hpos (htk 0) (htk k) h0
    (hmono (by omega : 0 < k)) w
  rw [← qf_mIntegral hyp.rdContinuous_Q (htk 0) (htk k) (hmono.monotone (Nat.zero_le k))]
    at hstep
  have hZw := lamMin_le_re_dotProduct (riccatiZ T 1 X (tk k)) w
  have hGw := re_dotProduct_le_lamMax G w
  change _ ≤ qf (riccatiZ T 1 X (tk k)) w at hZw
  change qf G w ≤ _ at hGw
  rw [hw1, mul_one] at hZw hGw
  rw [hG_def, qf_sub, qf_smul] at hGw
  have : qf (mIntegral T Q (tk 0) (tk k)) w = lamMax (mIntegral T Q (tk 0) (tk k)) := hw
  linarith

end TimeScale.Systems
