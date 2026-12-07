/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Matrix.Systems

/-!
# The matrix exponential function (Bohner & Peterson, §5.1, third part)

## Main definitions

* `TimeScale.Systems.mExp T A t s` (Definition 5.18): the matrix exponential `e_A(t, s)`, the unique
  solution of `Y^Δ = A(t) Y`, `Y(s) = I`.

## Main statements

* `TimeScale.Systems.isMSolution_mExp`, `TimeScale.Systems.mExp_self`, `TimeScale.Systems.eq_mExp`: the defining properties.
* Theorem 5.21: `TimeScale.Systems.mExp_zero`, `TimeScale.Systems.mExp_sigma`, `TimeScale.Systems.mExp_inv_eq`, `TimeScale.Systems.mExp_swap`,
  `TimeScale.Systems.mExp_mul_mExp`, `TimeScale.Systems.mExp_mCirclePlus` (and Exercise 5.22, `TimeScale.Systems.mExp_eq_inv`).
* `TimeScale.Systems.isUnit_mExp`: `e_A(t, s)` is invertible.
* Theorem 5.23: `TimeScale.Systems.hasMDerivAt_mExp_left`.
* Theorem 5.24 (variation of constants): `TimeScale.Systems.variationOfConstants_isVSolution`,
  `TimeScale.Systems.eq_variationOfConstants`.
* Theorem 5.25 and Corollary 5.26: `TimeScale.Systems.mExp_comm_of_hasMDerivAt`, `TimeScale.Systems.mExp_comm_const`.
* Theorem 5.27 (the adjoint equation): `TimeScale.Systems.adjointVOC_isSolution`,
  `TimeScale.Systems.eq_adjointVOC`.

## Implementation notes

The book takes for granted that `e_A(t, s)` is invertible (it is used in the proof of
Theorem 5.21 (iii)). We prove it first (`TimeScale.Systems.isUnit_mExp`), from (v): `e_A(t, s) e_A(s, t) = e_A(t, t) = I`.

Theorem 5.21 (v) is proved by uniqueness at `s`, without (iv); (iv) then follows from (v).
-/

@[expose] public section
open Set Filter Topology Matrix

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n]
variable {T : TimeScale}

/-- **Definition 5.18 (Matrix Exponential Function).** `e_A(t, s)` is the solution of
`Y^Δ = A(t) Y`, `Y(s) = I` (and `0` if there is none). -/
noncomputable def mExp (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (t s : ℝ) : Matrix n n 𝕂 :=
  open scoped Classical in
  if h : ∃ Y : ℝ → Matrix n n 𝕂, IsMSolution T A Y ∧ Y s = 1 then h.choose t else 0

section Basic

variable {A B : ℝ → Matrix n n 𝕂}

theorem mExp_spec (hA : IsMRegressive T A) {s : ℝ} (hs : s ∈ T) :
    IsMSolution T A (fun t ↦ mExp T A t s) ∧ mExp T A s s = 1 := by
  have h := (existsUnique_mSolution hA hs (1 : Matrix n n 𝕂)).1
  simp only [mExp, dif_pos h]
  exact h.choose_spec

theorem isMSolution_mExp (hA : IsMRegressive T A) {s : ℝ} (hs : s ∈ T) :
    IsMSolution T A (fun t ↦ mExp T A t s) :=
  (mExp_spec hA hs).1

/-- **Theorem 5.21 (i).** `e_A(t, t) = I`. -/
theorem mExp_self (hA : IsMRegressive T A) {s : ℝ} (hs : s ∈ T) : mExp T A s s = 1 :=
  (mExp_spec hA hs).2

theorem hasMDerivAt_mExp (hA : IsMRegressive T A) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T.kappa) :
    HasMDerivAt T (fun r ↦ mExp T A r s) (A t * mExp T A t s) t :=
  isMSolution_mExp hA hs t ht

theorem continuousOn_mExp (hA : IsMRegressive T A) {s : ℝ} (hs : s ∈ T) :
    ContinuousOn (fun t ↦ mExp T A t s) (T : Set ℝ) :=
  (isMSolution_mExp hA hs).continuousOn

/-- Any solution of `Y^Δ = A Y`, `Y(s) = I` is `e_A(·, s)`. -/
theorem eq_mExp (hA : IsMRegressive T A) {Y : ℝ → Matrix n n 𝕂} (hY : IsMSolution T A Y)
    {s : ℝ} (hs : s ∈ T) (h₀ : Y s = 1) : ∀ t ∈ T, Y t = mExp T A t s :=
  hY.eq_of_eq hA (isMSolution_mExp hA hs) hs (by rw [h₀, mExp_self hA hs])

/-- Solutions of `Y^Δ = A Y` are `e_A(·, s) Y(s)`. -/
theorem eq_mExp_mul {m : Type*} [Fintype m] (hA : IsMRegressive T A) {Y : ℝ → Matrix n m 𝕂}
    (hY : IsMSolution T A Y) {s : ℝ} (hs : s ∈ T) : ∀ t ∈ T, Y t = mExp T A t s * Y s := by
  refine hY.eq_of_eq hA (fun t ht ↦ ?_) hs (by rw [mExp_self hA hs, Matrix.one_mul])
  have := (hasMDerivAt_mExp hA hs ht).mul_const (Y s) (T.kappa_subset ht)
  simpa only [Matrix.mul_assoc] using this

/-- **Theorem 5.21 (i).** `e_0(t, s) = I`. -/
theorem mExp_zero {s : ℝ} (hs : s ∈ T) : ∀ t ∈ T, mExp T (0 : ℝ → Matrix n n 𝕂) t s = 1 := by
  intro t ht
  refine (eq_mExp isMRegressive_zero (Y := fun _ ↦ (1 : Matrix n n 𝕂)) (fun r _ ↦ ?_) hs rfl
    t ht).symm
  simpa using hasMDerivAt_const (T := T) (t := r) (1 : Matrix n n 𝕂)

/-- **Theorem 5.21 (ii).** `e_A(σ(t), s) = (I + μ(t) A(t)) e_A(t, s)`. -/
theorem mExp_sigma (hA : IsMRegressive T A) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    mExp T A (T.σ t) s = (1 + T.μ t • A t) * mExp T A t s := by
  by_cases htk : t ∈ T.kappa
  · rw [(hasMDerivAt_mExp hA hs htk).sigma ht, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul]
  · -- `t` is a left-scattered maximum: `σ(t) = t`.
    have hσ : T.σ t = t := by
      rw [T.mem_kappa_iff] at htk
      push Not at htk
      exact T.sigma_eq_self_of_isGreatest (htk ht).1
    rw [hσ, (T.mu_eq_zero_iff t).mpr hσ, zero_smul, add_zero, Matrix.one_mul]

/-- **Theorem 5.21 (v).** `e_A(t, s) e_A(s, r) = e_A(t, r)`. -/
theorem mExp_mul_mExp (hA : IsMRegressive T A) {r s t : ℝ} (hr : r ∈ T) (hs : s ∈ T)
    (ht : t ∈ T) : mExp T A t s * mExp T A s r = mExp T A t r :=
  ((eq_mExp_mul hA (isMSolution_mExp hA hr) hs) t ht).symm

/-- `e_A(t, s)` is invertible. -/
theorem isUnit_mExp (hA : IsMRegressive T A) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    IsUnit (mExp T A t s) := by
  have h := mExp_mul_mExp hA ht hs ht
  rw [mExp_self hA ht] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h)

/-- **Exercise 5.22 / Theorem 5.21 (iv), first part.** `e_A(t, s) = e_A(s, t)⁻¹`. -/
theorem mExp_eq_inv (hA : IsMRegressive T A) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    mExp T A t s = (mExp T A s t)⁻¹ := by
  have h := mExp_mul_mExp hA ht hs ht
  rw [mExp_self hA ht] at h
  exact (Matrix.inv_eq_left_inv h).symm

/-- **Theorem 5.21 (iii).** `e_A⁻¹(t, s) = e_{⊖A*}*(t, s)`. -/
theorem mExp_inv_eq (hA : IsMRegressive T A) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    (mExp T A t s)⁻¹ = (mExp T (mCircleMinus T (fun r ↦ (A r)ᴴ)) t s)ᴴ := by
  have hA' : IsMRegressive T (mCircleMinus T (fun r ↦ (A r)ᴴ)) :=
    hA.conjTranspose.mCircleMinus
  -- `Y = (e_A⁻¹)*` solves `Y^Δ = (⊖A*) Y`, `Y(s) = I`.
  have hY : IsMSolution T (mCircleMinus T (fun r ↦ (A r)ᴴ)) (fun r ↦ ((mExp T A r s)⁻¹)ᴴ) := by
    intro r hr
    have hrT := T.kappa_subset hr
    have hinv := (hasMDerivAt_mExp hA hs hr).inv' hr (isUnit_mExp hA hs hrT)
      (isUnit_mExp hA hs (T.sigma_mem hrT))
    convert hinv.conjTranspose using 1
    rw [mExp_sigma hA hs hrT, Matrix.mul_inv_rev, mCircleMinus_conjTranspose,
      ← Matrix.conjTranspose_mul]
    congr 1
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mExp hA hs hrT)
    have hc : A r * (1 + T.μ r • A r)⁻¹ = (1 + T.μ r • A r)⁻¹ * A r :=
      mul_inv_comm_of_comm (one_add_smul_comm _ _)
    rw [TimeScale.Systems.mCircleMinus]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (mExp T A r s), Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, hc]
  have := eq_mExp hA' hY hs (by rw [mExp_self hA hs, inv_one, Matrix.conjTranspose_one]) t ht
  rw [← this, Matrix.conjTranspose_conjTranspose]

/-- **Theorem 5.21 (iv).** `e_A(t, s) = e_A⁻¹(s, t) = e_{⊖A*}*(s, t)`. -/
theorem mExp_swap (hA : IsMRegressive T A) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    mExp T A t s = (mExp T A s t)⁻¹ ∧
      mExp T A t s = (mExp T (mCircleMinus T (fun r ↦ (A r)ᴴ)) s t)ᴴ :=
  ⟨mExp_eq_inv hA hs ht, (mExp_eq_inv hA hs ht).trans (mExp_inv_eq hA ht hs)⟩

/-- **Theorem 5.21 (vi).** `e_A(t, s) e_B(t, s) = e_{A ⊕ B}(t, s)` if `e_A(t, s)` and `B(t)`
commute for all `t`. -/
theorem mExp_mCirclePlus (hA : IsMRegressive T A) (hB : IsMRegressive T B) {s : ℝ}
    (hs : s ∈ T) (hcomm : ∀ t ∈ T, mExp T A t s * B t = B t * mExp T A t s) :
    ∀ t ∈ T, mExp T A t s * mExp T B t s = mExp T (mCirclePlus T A B) t s := by
  refine eq_mExp (hA.mCirclePlus hB) (fun t ht ↦ ?_) hs
    (by rw [mExp_self hA hs, mExp_self hB hs, Matrix.one_mul])
  have htT := T.kappa_subset ht
  have h := (hasMDerivAt_mExp hA hs ht).mul' (hasMDerivAt_mExp hB hs ht) htT
  convert h using 1
  rw [mExp_sigma hB hs htT, TimeScale.Systems.mCirclePlus]
  have hc := hcomm t htT
  calc (A t + B t + T.μ t • (A t * B t)) * (mExp T A t s * mExp T B t s)
      = A t * mExp T A t s * mExp T B t s + B t * mExp T A t s * mExp T B t s +
          T.μ t • (A t * (B t * mExp T A t s) * mExp T B t s) := by
        simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [← hc]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        abel

end Basic

section Derivatives

variable {A : ℝ → Matrix n n 𝕂}

/-- **Theorem 5.23.** `[e_A(c, ·)]^Δ = -[e_A(c, ·)]^σ A`. -/
theorem hasMDerivAt_mExp_left (hA : IsMRegressive T A) {c t : ℝ} (hc : c ∈ T)
    (ht : t ∈ T.kappa) :
    HasMDerivAt T (fun r ↦ mExp T A c r) (-(mExp T A c (T.σ t) * A t)) t := by
  have htT := T.kappa_subset ht
  have hinv := (hasMDerivAt_mExp hA hc ht).inv ht (isUnit_mExp hA hc htT)
    (isUnit_mExp hA hc (T.sigma_mem htT))
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mExp hA hc htT)
  have heq : ∀ r ∈ T, (mExp T A r c)⁻¹ = mExp T A c r := fun r hr ↦
    (mExp_eq_inv hA hr hc).symm
  have hval : -(mExp T A (T.σ t) c)⁻¹ * (A t * mExp T A t c) * (mExp T A t c)⁻¹ =
      -(mExp T A c (T.σ t) * A t) := by
    rw [heq _ (T.sigma_mem htT), Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, Matrix.neg_mul]
  rw [hval] at hinv
  refine hinv.congr_of_eventuallyEq ?_ (heq _ (T.sigma_mem htT))
  filter_upwards [self_mem_nhdsWithin] with r hr using heq r hr

open scoped Matrix.Norms.Elementwise in
/-- **Theorem 5.23** (integrated form). `∫_a^b e_A(c, σ(t)) A(t) Δt = e_A(c, a) - e_A(c, b)`. -/
theorem deltaIntegral_mExp_sigma_mul (hA : IsMRegressive T A) {a b c : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hc : c ∈ T) :
    T.deltaIntegral (fun t ↦ mExp T A c (T.σ t) * A t) a b = mExp T A c a - mExp T A c b := by
  have hcont : ContinuousOn (fun r ↦ mExp T A c r) (T : Set ℝ) :=
    T.continuousOn_of_hasDeltaDerivAt (fun t ht ↦ hasMDerivAt_iff.mp
      (hasMDerivAt_mExp_left hA hc ht))
  have hrd : T.IsRdContinuous (fun t ↦ -(mExp T A c (T.σ t) * A t)) :=
    ((IsRdContinuous.of_continuousOn hcont).sigmaComp.mul hA.1).neg
  letI inst : NormedAddCommGroup (Matrix n n 𝕂) := Matrix.normedAddCommGroup
  letI : MeasurableSpace (Matrix n n 𝕂) := @borel _ inst.toUniformSpace.toTopologicalSpace
  haveI : @BorelSpace _ inst.toUniformSpace.toTopologicalSpace _ := ⟨rfl⟩
  have h := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrd
    (fun t ht ↦ hasMDerivAt_iff.mp (hasMDerivAt_mExp_left hA hc ht)) ha hb
  rw [T.deltaIntegral_neg] at h
  rw [← neg_neg (T.deltaIntegral _ a b), h, neg_sub]

end Derivatives

/-! ### Variation of constants -/

section VOC

variable {A : ℝ → Matrix n n 𝕂} {f : ℝ → n → 𝕂}

/-- The `Δ`-integral commutes with multiplication by a constant matrix. -/
theorem deltaIntegral_mulVec (M : Matrix n n 𝕂) {g : ℝ → n → 𝕂} (hg : T.IsRdContinuous g)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.deltaIntegral (fun r ↦ M *ᵥ g r) a b = M *ᵥ T.deltaIntegral g a b := by
  letI : MeasurableSpace (n → 𝕂) := borel _
  haveI : BorelSpace (n → 𝕂) := ⟨rfl⟩
  have key : ∀ {c d : ℝ}, c ∈ T → d ∈ T → c ≤ d →
      ∫ r in Ico c d, M *ᵥ g r ∂T.deltaMeasure = M *ᵥ ∫ r in Ico c d, g r ∂T.deltaMeasure :=
    fun hc hd _ ↦ (mulVecCLM M).integral_comp_comm (hg.integrableOn_Ico hc hd)
  rcases le_total a b with hab | hba
  · rw [T.deltaIntegral_of_le _ hab, T.deltaIntegral_of_le _ hab, key ha hb hab]
  · rw [T.deltaIntegral_symm _ b a, T.deltaIntegral_symm g b a, T.deltaIntegral_of_le _ hba,
      T.deltaIntegral_of_le _ hba, key hb ha hba, Matrix.mulVec_neg]

/-- The variation of constants formula (5.6):
`y(t) = e_A(t, t₀) y₀ + ∫_{t₀}^t e_A(t, σ(τ)) f(τ) Δτ`. -/
noncomputable def variationOfConstants (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (f : ℝ → n → 𝕂)
    (t₀ : ℝ) (y₀ : n → 𝕂) (t : ℝ) : n → 𝕂 :=
  mExp T A t t₀ *ᵥ y₀ + T.deltaIntegral (fun τ ↦ mExp T A t (T.σ τ) *ᵥ f τ) t₀ t

theorem rd_mExp_sigma_mulVec (hA : IsMRegressive T A) (hf : T.IsRdContinuous f) {c : ℝ}
    (hc : c ∈ T) : T.IsRdContinuous (fun τ ↦ mExp T A c (T.σ τ) *ᵥ f τ) := by
  have hcont : ContinuousOn (fun r ↦ mExp T A c r) (T : Set ℝ) := by
    intro r hr
    refine continuousWithinAt_pi.mpr fun i ↦ continuousWithinAt_pi.mpr fun j ↦ ?_
    exact (T.continuousOn_of_hasDeltaDerivAt (fun s hs ↦ hasMDerivAt_mExp_left hA hc hs i j))
      r hr
  exact ((IsRdContinuous.of_continuousOn hcont).sigmaComp.comp_continuous
    continuous_mulVecCLM).clm_apply hf

/-- `y(t) = e_A(t, t₀) [y₀ + ∫_{t₀}^t e_A(t₀, σ(τ)) f(τ) Δτ]`. -/
theorem variationOfConstants_eq (hA : IsMRegressive T A) (hf : T.IsRdContinuous f) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) (y₀ : n → 𝕂) {t : ℝ} (ht : t ∈ T) :
    variationOfConstants T A f t₀ y₀ t = mExp T A t t₀ *ᵥ
      (y₀ + T.deltaIntegral (fun τ ↦ mExp T A t₀ (T.σ τ) *ᵥ f τ) t₀ t) := by
  rw [variationOfConstants, Matrix.mulVec_add,
    ← deltaIntegral_mulVec _ (rd_mExp_sigma_mulVec hA hf ht₀) ht₀ ht]
  congr 1
  refine T.deltaIntegral_congr_on (fun τ hτ ↦ ?_) _ _
  rw [Matrix.mulVec_mulVec, mExp_mul_mExp hA (T.sigma_mem hτ) ht₀ ht]

/-- **Theorem 5.24 (Variation of Constants), existence.** (5.6) solves (5.5). -/
theorem variationOfConstants_isVSolution (hA : IsMRegressive T A) (hf : T.IsRdContinuous f)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (y₀ : n → 𝕂) :
    IsVSolution T A f (variationOfConstants T A f t₀ y₀) ∧
      variationOfConstants T A f t₀ y₀ t₀ = y₀ := by
  set w : ℝ → n → 𝕂 := fun t ↦ y₀ + T.deltaIntegral (fun τ ↦ mExp T A t₀ (T.σ τ) *ᵥ f τ) t₀ t
  have hrd := rd_mExp_sigma_mulVec hA hf ht₀
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have htT := T.kappa_subset ht
    have hw : T.HasDeltaDerivAt w (mExp T A t₀ (T.σ t) *ᵥ f t) t := by
      simpa only [zero_add] using (hasDeltaDerivAt_const T y₀ t).add
        (T.hasDeltaDerivAt_deltaIntegral hrd ht₀ htT)
    have h := (hasMDerivAt_mExp hA ht₀ ht).mulVec hw htT
    have heq : ∀ s ∈ T, mExp T A s t₀ *ᵥ w s = variationOfConstants T A f t₀ y₀ s :=
      fun s hs ↦ (variationOfConstants_eq hA hf ht₀ y₀ hs).symm
    have hval : (A t * mExp T A t t₀) *ᵥ w t +
        mExp T A (T.σ t) t₀ *ᵥ (mExp T A t₀ (T.σ t) *ᵥ f t) =
          A t *ᵥ variationOfConstants T A f t₀ y₀ t + f t := by
      rw [Matrix.mulVec_mulVec, mExp_mul_mExp hA (T.sigma_mem htT) ht₀ (T.sigma_mem htT),
        mExp_self hA (T.sigma_mem htT), Matrix.one_mulVec, ← Matrix.mulVec_mulVec, heq t htT]
    rw [hval] at h
    exact h.congr htT heq
  · rw [variationOfConstants, mExp_self hA ht₀, Matrix.one_mulVec, T.deltaIntegral_self,
      add_zero]

/-- **Theorem 5.24 (Variation of Constants), uniqueness.** Every solution of (5.5) is given by
(5.6). -/
theorem eq_variationOfConstants (hA : IsMRegressive T A) (hf : T.IsRdContinuous f) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) {y : ℝ → n → 𝕂} (hy : IsVSolution T A f y) :
    ∀ t ∈ T, y t = variationOfConstants T A f t₀ (y t₀) t := by
  obtain ⟨h₁, h₂⟩ := variationOfConstants_isVSolution hA hf ht₀ (y t₀)
  exact hy.eq_of_eq hA hf h₁ ht₀ h₂.symm

/-- **Theorem 5.25.** If `C^Δ = A C - C^σ A`, then `C(t) e_A(t, s) = e_A(t, s) C(s)`. -/
theorem mExp_comm_of_hasMDerivAt (hA : IsMRegressive T A) {C : ℝ → Matrix n n 𝕂}
    (hC : ∀ t ∈ T.kappa, HasMDerivAt T C (A t * C t - C (T.σ t) * A t) t) {s : ℝ}
    (hs : s ∈ T) : ∀ t ∈ T, C t * mExp T A t s = mExp T A t s * C s := by
  have hF : IsMSolution T A (fun t ↦ C t * mExp T A t s - mExp T A t s * C s) := by
    intro t ht
    have htT := T.kappa_subset ht
    have h := ((hC t ht).mul (hasMDerivAt_mExp hA hs ht) htT).sub
      ((hasMDerivAt_mExp hA hs ht).mul_const (C s) htT)
    convert h using 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  intro t ht
  have h0 : IsMSolution T A (fun _ ↦ (0 : Matrix n n 𝕂)) := fun r _ ↦ by
    simpa only [Matrix.mul_zero] using hasMDerivAt_const (T := T) (t := r) (0 : Matrix n n 𝕂)
  have := hF.eq_of_eq hA h0 hs (by simp only [mExp_self hA hs, Matrix.mul_one,
    Matrix.one_mul, sub_self]) t ht
  rwa [sub_eq_zero] at this

/-- **Corollary 5.26.** A constant matrix `C` commuting with `A` commutes with `e_A`. -/
theorem mExp_comm_const (hA : IsMRegressive T A) (C : Matrix n n 𝕂)
    (hC : ∀ t ∈ T, C * A t = A t * C) {s : ℝ} (hs : s ∈ T) :
    ∀ t ∈ T, C * mExp T A t s = mExp T A t s * C :=
  mExp_comm_of_hasMDerivAt hA (C := fun _ ↦ C) (fun t ht ↦ by
    rw [hC t (T.kappa_subset ht), sub_self]; exact hasMDerivAt_const C) hs

/-- **Corollary 5.26.** A constant matrix `A` commutes with `e_A`. -/
theorem mExp_comm_self (A₀ : Matrix n n 𝕂) (hA : IsMRegressive T (fun _ ↦ A₀)) {s : ℝ}
    (hs : s ∈ T) : ∀ t ∈ T, A₀ * mExp T (fun _ ↦ A₀) t s = mExp T (fun _ ↦ A₀) t s * A₀ :=
  mExp_comm_const hA A₀ (fun _ _ ↦ rfl) hs

/-! ### The adjoint equation -/

theorem IsMRegressive.isUnit_of_mem (hA : IsMRegressive T A) {t : ℝ} (ht : t ∈ T) :
    IsUnit (1 + T.μ t • A t) := by
  by_cases htk : t ∈ T.kappa
  · exact hA.2 t htk
  · have hσ : T.σ t = t := by
      rw [T.mem_kappa_iff] at htk
      push Not at htk
      exact T.sigma_eq_self_of_isGreatest (htk ht).1
    rw [(T.mu_eq_zero_iff t).mpr hσ, zero_smul, add_zero]
    exact isUnit_one

/-- `x` solves the adjoint equation (5.7)/(5.8) `x^Δ = -A*(t) x^σ + f(t)` on `T`. -/
def IsAdjSolution (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (f : ℝ → n → 𝕂) (x : ℝ → n → 𝕂) :
    Prop :=
  ∀ t ∈ T.kappa, T.HasDeltaDerivAt x (-((A t)ᴴ *ᵥ x (T.σ t)) + f t) t

/-- The solution formula (5.9):
`x(t) = e_{⊖A*}(t, t₀) x₀ + ∫_{t₀}^t e_{⊖A*}(t, τ) f(τ) Δτ`. -/
noncomputable def adjointVOC (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (f : ℝ → n → 𝕂)
    (t₀ : ℝ) (x₀ : n → 𝕂) (t : ℝ) : n → 𝕂 :=
  mExp T (mCircleMinus T (fun r ↦ (A r)ᴴ)) t t₀ *ᵥ x₀ +
    T.deltaIntegral (fun τ ↦ mExp T (mCircleMinus T (fun r ↦ (A r)ᴴ)) t τ *ᵥ f τ) t₀ t

/-- The pointwise algebra behind Theorem 5.27: with `x^σ = x + μ v`,
`v = -M x^σ + f` iff `v = (⊖M) x + (I + μ M)⁻¹ f`. -/
theorem adj_iff {M : Matrix n n 𝕂} {c : ℝ} (hM : IsUnit (1 + c • M)) (x v f : n → 𝕂) :
    v = -(M *ᵥ (x + c • v)) + f ↔
      v = -((1 + c • M)⁻¹ * M) *ᵥ x + (1 + c • M)⁻¹ *ᵥ f := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hPG : (1 + c • M) * (1 + c • M)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hGP : (1 + c • M)⁻¹ * (1 + c • M) = 1 := Matrix.nonsing_inv_mul _ hu
  have e1 : (1 + c • M) *ᵥ v = v + c • (M *ᵥ v) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have key₂ : v = -((1 + c • M)⁻¹ * M) *ᵥ x + (1 + c • M)⁻¹ *ᵥ f ↔
      (1 + c • M) *ᵥ v = -(M *ᵥ x) + f := by
    constructor
    · intro h
      rw [h]
      simp only [Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, hPG, Matrix.one_mul, Matrix.one_mulVec]
    · intro h
      calc v = (1 + c • M)⁻¹ *ᵥ ((1 + c • M) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec, hGP, Matrix.one_mulVec]
        _ = _ := by
            rw [h]
            simp only [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.neg_mulVec,
              Matrix.mulVec_mulVec]
  rw [key₂, e1, Matrix.mulVec_add, Matrix.mulVec_smul]
  constructor
  · intro h
    nth_rewrite 1 [h]
    abel
  · intro h
    calc v = v + c • (M *ᵥ v) - c • (M *ᵥ v) := by abel
      _ = -(M *ᵥ x) + f - c • (M *ᵥ v) := by rw [h]
      _ = _ := by abel

theorem isAdjSolution_iff (hA : IsMRegressive T A) {x : ℝ → n → 𝕂} :
    IsAdjSolution T A f x ↔ IsVSolution T (mCircleMinus T (fun r ↦ (A r)ᴴ))
      (fun t ↦ (1 + T.μ t • (A t)ᴴ)⁻¹ *ᵥ f t) x := by
  have hAs := hA.conjTranspose
  constructor
  · intro h t ht
    have hd := h t ht
    have hσ := hd.apply_sigma (T.kappa_subset ht)
    have := (adj_iff (hAs.2 t ht) (x t) _ (f t)).mp (by rw [← hσ])
    rw [TimeScale.Systems.mCircleMinus, ← this]
    exact hd
  · intro h t ht
    have hd := h t ht
    have hσ := hd.apply_sigma (T.kappa_subset ht)
    have := (adj_iff (hAs.2 t ht) (x t) (mCircleMinus T (fun r ↦ (A r)ᴴ) t *ᵥ x t +
      (1 + T.μ t • (A t)ᴴ)⁻¹ *ᵥ f t) (f t)).mpr (by rw [TimeScale.Systems.mCircleMinus])
    rw [← hσ] at this
    rw [← this]
    exact hd

theorem adjointVOC_eq (hA : IsMRegressive T A) {t₀ : ℝ} (ht₀ : t₀ ∈ T) (x₀ : n → 𝕂) {t : ℝ}
    (ht : t ∈ T) : adjointVOC T A f t₀ x₀ t = variationOfConstants T
      (mCircleMinus T (fun r ↦ (A r)ᴴ)) (fun τ ↦ (1 + T.μ τ • (A τ)ᴴ)⁻¹ *ᵥ f τ) t₀ x₀ t := by
  have hA' := hA.conjTranspose.mCircleMinus
  rw [adjointVOC, variationOfConstants]
  congr 1
  refine T.deltaIntegral_congr_on (fun τ hτ ↦ ?_) _ _
  rw [Matrix.mulVec_mulVec, ← mExp_mul_mExp hA' hτ (T.sigma_mem hτ) ht, mExp_sigma hA' hτ hτ,
    mExp_self hA' hτ, Matrix.mul_one,
    one_add_mu_smul_mCircleMinus _ (hA.conjTranspose.isUnit_of_mem hτ)]

/-- **Theorem 5.27 (Variation of Constants for the adjoint equation), existence.** -/
theorem adjointVOC_isSolution (hA : IsMRegressive T A) (hf : T.IsRdContinuous f) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) (x₀ : n → 𝕂) :
    IsAdjSolution T A f (adjointVOC T A f t₀ x₀) ∧ adjointVOC T A f t₀ x₀ t₀ = x₀ := by
  have hA' := hA.conjTranspose.mCircleMinus
  have hf' : T.IsRdContinuous (fun τ ↦ (1 + T.μ τ • (A τ)ᴴ)⁻¹ *ᵥ f τ) :=
    (hA.conjTranspose.rdContinuous_inv.comp_continuous continuous_mulVecCLM).clm_apply hf
  obtain ⟨h1, h2⟩ := variationOfConstants_isVSolution hA' hf' ht₀ x₀
  refine ⟨(isAdjSolution_iff hA).mpr fun t ht ↦ ?_, by rw [adjointVOC_eq hA ht₀ x₀ ht₀, h2]⟩
  have heq : ∀ s ∈ T, variationOfConstants T _ _ t₀ x₀ s = adjointVOC T A f t₀ x₀ s :=
    fun s hs ↦ (adjointVOC_eq hA ht₀ x₀ hs).symm
  rw [← heq t (T.kappa_subset ht)]
  exact (h1 t ht).congr (T.kappa_subset ht) heq

/-- **Theorem 5.27 (Variation of Constants for the adjoint equation), uniqueness.** -/
theorem eq_adjointVOC (hA : IsMRegressive T A) (hf : T.IsRdContinuous f) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) {x : ℝ → n → 𝕂} (hx : IsAdjSolution T A f x) :
    ∀ t ∈ T, x t = adjointVOC T A f t₀ (x t₀) t := by
  have hA' := hA.conjTranspose.mCircleMinus
  have hf' : T.IsRdContinuous (fun τ ↦ (1 + T.μ τ • (A τ)ᴴ)⁻¹ *ᵥ f τ) :=
    (hA.conjTranspose.rdContinuous_inv.comp_continuous continuous_mulVecCLM).clm_apply hf
  intro t ht
  rw [adjointVOC_eq hA ht₀ _ ht]
  exact eq_variationOfConstants hA' hf' ht₀ ((isAdjSolution_iff hA).mp hx) t ht

end VOC

end TimeScale.Systems
