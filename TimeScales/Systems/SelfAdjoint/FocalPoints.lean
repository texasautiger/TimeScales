/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.SelfAdjoint.Functional
public import TimeScales.SelfAdjoint.BVP

/-!
# Focal points and positive definiteness (Bohner & Peterson, §5.3, 5.54–5.55)

## Main definitions

* `TimeScale.Systems.HasNoFocalPoints T P X a b` (Definition 5.54).

## Main statements

* `TimeScale.Systems.isPosDefFunctional_of_noFocalPoints` (Theorem 5.55).

## Implementation notes

* Definition 5.54 asks for `D = X (X^σ)⁻¹ P⁻¹ ≥ 0` on `[a, b]^κ`. We ask it on `[a, b)`: the value
  at `b` never enters `ℱ`. At a right-dense `a` with `X(a)` singular the book replaces `X⁻¹(a)` by
  the Moore–Penrose inverse; there `D(a)` does not enter `ℱ` either (`{a}` is a null set), and
  with Lean's `X⁻¹(a) = 0` the condition at `a` is vacuous. So our condition is weaker than the
  book's, and Theorem 5.55 is correspondingly stronger.
* Theorem 5.55 assumes `a < b` and `b ∈ T^κ`.
-/

@[expose] public section
open Set Filter Topology Matrix MeasureTheory
open scoped ComplexOrder

namespace TimeScale.Systems

open TimeScale TimeScale.SelfAdjoint

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale} {t : ℝ}
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {P Q : ℝ → Matrix n n 𝕂}

/-- **Definition 5.54.** `X` has no focal points in `(a, b]`: `X` is invertible on `(a, b]` and
`D = X (X^σ)⁻¹ P⁻¹ ≥ 0` on `[a, b)`. -/
def HasNoFocalPoints (T : TimeScale) (P X : ℝ → Matrix n n 𝕂) (a b : ℝ) : Prop :=
  (∀ t ∈ T, a < t → t ≤ b → IsUnit (X t)) ∧
    ∀ t ∈ T, a ≤ t → t < b → (X t * (X (T.σ t))⁻¹ * (P t)⁻¹).PosSemidef

/-! ### Local behavior of `C¹_prd` functions -/

section Local

theorem exists_piece_lt {N : ℕ} {τ : ℕ → ℝ} {t : ℝ} (h0 : τ 0 ≤ t) (h1 : t < τ N) : ∃ i < N, τ i ≤ t ∧ t < τ (i + 1) := by
  classical
  have hex : ∃ k, t < τ k ∧ k ≤ N := ⟨N, h1, le_rfl⟩
  obtain ⟨hk1, hk2⟩ := Nat.find_spec hex
  have hkpos : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h] at hk1
      exact absurd h0 (not_le.mpr hk1)
    · exact h
  refine ⟨Nat.find hex - 1, by omega, ?_, by rw [Nat.sub_add_cancel hkpos]; exact hk1⟩
  have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  simp only [not_and_or, not_lt] at hmin
  rcases hmin with h | h
  · exact h
  · omega

theorem mem_kappa_of_lt_mem {s e : ℝ} (hs : s ∈ T) (he : e ∈ T) (h : s < e) : s ∈ T.kappa :=
  ⟨hs, fun hg ↦ absurd (hg.1.2 he) (not_le.mpr h)⟩

/-- Near a point `t ∈ [a, c)`, a `C¹_prd` function agrees on `[t, e']` (`t < e'`) with a `C¹_rd`
function whose derivative at `t` is `u'(t)`. -/
theorem IsPiecewiseC1rdM.local {u u' : ℝ → Matrix n Unit 𝕂} {a c : ℝ}
    (hu : IsPiecewiseC1rdM T u u' a c) (ht : t ∈ T) (h1 : a ≤ t) (h2 : t < c) :
    ∃ (v v' : ℝ → Matrix n Unit 𝕂) (e' : ℝ), t < e' ∧ e' ∈ T ∧ T.IsRdContinuous v' ∧
      (∀ s ∈ T.kappa, HasMDerivAt T v (v' s) s) ∧ (∀ s ∈ T, t ≤ s → s ≤ e' → u s = v s) ∧
      u' t = v' t := by
  obtain ⟨N, τ, v, v', h0, hN, hT, hmono, hI, hp⟩ := hu.data T
  obtain ⟨i, hi, hi1, hi2⟩ := exists_piece_lt (h0 ▸ h1) (hN ▸ h2)
  obtain ⟨hrd, hd, huv, hu'v⟩ := hp i hi
  exact ⟨v i, v' i, τ (i + 1), hi2, hT _ hi, hrd, hd,
    fun s hs hs1 hs2 ↦ huv s hs (hi1.trans hs1) hs2, hu'v t ht hi1 hi2⟩

/-- At a right-scattered point, the derivative of a `C¹_prd` function is the difference
quotient. -/
theorem IsPiecewiseC1rdM.deriv_of_isRightScattered {u u' : ℝ → Matrix n Unit 𝕂} {a c : ℝ}
    (hu : IsPiecewiseC1rdM T u u' a c) (ht : t ∈ T) (h1 : a ≤ t) (h2 : t < c)
    (hrs : T.IsRightScattered t) : u' t = (T.μ t)⁻¹ • (u (T.σ t) - u t) := by
  obtain ⟨v, v', e', hte, he', -, hd, huv, hu't⟩ := hu.local ht h1 h2
  have hκ := mem_kappa_of_lt_mem ht he' hte
  have hc := (continuousOn_of_hasMDerivAt_kappa hd) t ht
  rw [hu't, ← (hd t hκ).mDeriv_eq hκ, (hasMDerivAt_of_isRightScattered hrs hc).mDeriv_eq hκ,
    huv t ht le_rfl hte.le, huv _ (T.sigma_mem ht) (T.le_sigma t) (T.sigma_le_of_lt he' hte)]

/-- A `C¹_prd` function is right-continuous at points of `[a, c)`. -/
theorem IsPiecewiseC1rdM.tendsto_right {u u' : ℝ → Matrix n Unit 𝕂} {a c : ℝ}
    (hu : IsPiecewiseC1rdM T u u' a c) (ht : t ∈ T) (h1 : a ≤ t) (h2 : t < c) :
    Tendsto u (𝓝[(T : Set ℝ) ∩ Ioi t] t) (𝓝 (u t)) := by
  obtain ⟨v, v', e', hte, he', -, hd, huv, -⟩ := hu.local ht h1 h2
  have hc := ((continuousOn_of_hasMDerivAt_kappa hd) t ht).tendsto.mono_left
    (nhdsWithin_mono t (inter_subset_left (t := Ioi t)))
  rw [huv t ht le_rfl hte.le]
  refine hc.congr' ?_
  have hev : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi t] t, s < e' :=
    nhdsWithin_le_nhds (Iio_mem_nhds hte)
  filter_upwards [hev, self_mem_nhdsWithin] with s hs1 hs2
  exact (huv s hs2.1 (le_of_lt hs2.2) hs1.le).symm

end Local

/-! ### Auxiliary facts for Theorem 5.55 -/

section Aux

/-- A `C¹_prd` integrand of `ℱ` is integrable. -/
theorem IsPiecewiseC1rdM.integrableOn_quad (hyp : SAHyp T P Q) {u u' : ℝ → Matrix n Unit 𝕂}
    {a c : ℝ} (hu : IsPiecewiseC1rdM T u u' a c) :
    IntegrableOn (quadIntegrand T P Q u u') (Ico a c) T.deltaMeasure := by
  obtain ⟨N, τ, v, v', h0, hN, hT, hmono, -, hp⟩ := hu.data T
  rw [← h0, ← hN]
  refine integrableOn_partition hmono (fun i hi ↦ ?_)
  obtain ⟨hrd, hd, huv, hu'v⟩ := hp i hi
  have hs := hT i hi.le
  have he' := hT (i + 1) hi
  have hv_rd := IsRdContinuous.of_continuousOn (continuousOn_of_hasMDerivAt_kappa hd)
  have hF : T.IsRdContinuous (quadIntegrand T P Q (v i) (v' i)) :=
    (((hrd.conjTranspose'.matrix_mul hyp.rdContinuous_P).matrix_mul hrd).sub
      ((hv_rd.sigmaComp.conjTranspose'.matrix_mul hyp.rdContinuous_Q).matrix_mul
        hv_rd.sigmaComp)).reEntry
  refine (deltaIntegral_congr_Ico_ae hs he' (hmono i hi) hF measure_empty
    (fun t ht h1 h2 _ ↦ ?_)).1
  simp only [quadIntegrand]
  rw [hu'v t ht h1 h2, huv _ (T.sigma_mem ht) (h1.trans (T.le_sigma t))
    (T.sigma_le_of_lt he' h2)]

/-- The "other half" of the symplectic identities for a normalized pair: if `X* Q_X` and
`Y* Q_Y` are Hermitian and `X* Q_Y - Q_X* Y = I`, then `X Q_Y* - Y Q_X* = I`. -/
theorem mul_conjTranspose_sub_eq_one {X Y q r : Matrix n n 𝕂} (hX : (Xᴴ * q).IsHermitian)
    (hY : (Yᴴ * r).IsHermitian) (hW : Xᴴ * r - qᴴ * Y = 1) : X * rᴴ - Y * qᴴ = 1 := by
  have hW' : rᴴ * X - Yᴴ * q = 1 := by
    have := congrArg conjTranspose hW
    simpa [conjTranspose_sub, conjTranspose_mul] using this
  have hX' : qᴴ * X = Xᴴ * q := by simpa [IsHermitian, conjTranspose_mul] using hX
  have hY' : rᴴ * Y = Yᴴ * r := by simpa [IsHermitian, conjTranspose_mul] using hY
  have hNM : fromBlocks rᴴ (-Yᴴ) (-qᴴ) Xᴴ * fromBlocks X Y q r = 1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · rw [Matrix.neg_mul, ← sub_eq_add_neg, hW']
    · rw [Matrix.neg_mul, hY', add_neg_cancel]
    · rw [Matrix.neg_mul, hX', neg_add_cancel]
    · rw [Matrix.neg_mul, neg_add_eq_sub, hW]
  have hMN := mul_eq_one_comm.mp hNM
  rw [fromBlocks_multiply, ← fromBlocks_one] at hMN
  have := congrArg toBlocks₁₁ hMN
  simp only [toBlocks_fromBlocks₁₁, Matrix.mul_neg] at this
  rw [← sub_eq_add_neg] at this
  exact this

/-- For the choice `α = -(Q_X)* u` in Picone's identity, the boundary term at `t` reduces to
`-(u* Q_X Q_Y* u)`; in particular it stays bounded as `X(t)` becomes singular. -/
theorem piconeG_neg_quasi (hX : IsPrepared T P Q X) (hY : IsPrepared T P Q Y)
    (ht : t ∈ T.kappa) (hU : IsUnit (X t)) (hW : wronskianM T P X Y t = 1)
    (u : ℝ → Matrix n Unit 𝕂) :
    piconeG T P X Y u (-((quasi T P X t)ᴴ * u t)) t =
      -RCLike.re (((u t)ᴴ * (quasi T P X t * (quasi T P Y t)ᴴ) * u t) () ()) := by
  set q := quasi T P X t with hq
  set r := quasi T P Y t
  have hU' := (isUnit_iff_isUnit_det _).mp hU
  have hS := mul_conjTranspose_sub_eq_one (hX.isHermitian ht) (hY.isHermitian ht) hW
  have hZ : ((X t)⁻¹)ᴴ * qᴴ = q * (X t)⁻¹ := by
    have h := (isHermitian_mul_inv_of hU (hX.isHermitian ht)).eq
    rwa [conjTranspose_mul] at h
  have hZ' : ((X t)⁻¹)ᴴ * (qᴴ * u t) = q * ((X t)⁻¹ * u t) := by
    rw [← Matrix.mul_assoc, hZ, Matrix.mul_assoc]
  have hM : q * (rᴴ * u t) = q * ((X t)⁻¹ * u t) + q * ((X t)⁻¹ * (Y t * (qᴴ * u t))) := by
    have h1 : 1 + Y t * qᴴ = X t * rᴴ := by rw [← hS]; abel
    have h2 : q * rᴴ = q * (X t)⁻¹ * (1 + Y t * qᴴ) := by
      rw [h1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right (h := hU')]
    rw [← Matrix.mul_assoc, h2]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
  simp only [piconeG]
  rw [← hq, ← map_neg, ← Matrix.neg_apply]
  congr 2
  simp only [conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, Matrix.mul_assoc, hZ', hM, Matrix.mul_add]
  refine congrFun (congrFun ?_ ()) ()
  abel

/-- `piconeG` is continuous in the parameter `α`. -/
theorem continuous_piconeG (X Y : ℝ → Matrix n n 𝕂) (u : ℝ → Matrix n Unit 𝕂) (t : ℝ) :
    Continuous (fun α ↦ piconeG T P X Y u α t) := by
  simp only [piconeG]
  refine continuous_reEntry.comp ?_
  have hc : Continuous (fun α : Matrix n Unit 𝕂 ↦ αᴴ) := continuous_id.matrix_conjTranspose
  exact ((continuous_const.add (hc.matrix_mul continuous_const)).add
    (continuous_const.matrix_mul continuous_id)).sub
    ((hc.matrix_mul continuous_const).matrix_mul continuous_id)

/-- The jump term at a right-scattered point (first case of the proof of Theorem 5.55):
`μ ((w/μ)* P (w/μ) - w* Q w) - w* (P X^Δ X⁻¹)^σ w = μ⁻¹ w* P X (X^σ)⁻¹ w`. -/
theorem jump_identity {X : ℝ → Matrix n n 𝕂} (hX : IsSASolution T P Q X) {a : ℝ}
    (ha2 : a ∈ kappa2 T) (hrs : T.IsRightScattered a) (hUs : IsUnit (X (T.σ a)))
    (w : Matrix n Unit 𝕂) :
    T.μ a * RCLike.re ((((T.μ a)⁻¹ • w)ᴴ * P a * ((T.μ a)⁻¹ • w) - wᴴ * Q a * w) () ()) -
      RCLike.re ((wᴴ * (quasi T P X (T.σ a) * (X (T.σ a))⁻¹ * w)) () ()) =
    (T.μ a)⁻¹ * RCLike.re ((wᴴ * (P a * X a * (X (T.σ a))⁻¹) * w) () ()) := by
  have hμ : T.μ a ≠ 0 := ((T.mu_pos_iff a).mpr hrs.2).ne'
  have hUs' := (isUnit_iff_isUnit_det _).mp hUs
  have hσX : X (T.σ a) = X a + T.μ a • mDeriv T X a := hX.1.sigma ha2.1
  have hσq := (hX.hasMDerivAt_quasi ha2).sigma (T.kappa_subset ha2.1)
  have hmd : mDeriv T X a = (T.μ a)⁻¹ • (X (T.σ a) - X a) := by
    rw [hσX, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hq : quasi T P X (T.σ a) * (X (T.σ a))⁻¹ =
      (T.μ a)⁻¹ • P a - (T.μ a)⁻¹ • (P a * X a * (X (T.σ a))⁻¹) - T.μ a • Q a := by
    rw [hσq, quasi, hmd]
    simp only [Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, smul_neg, smul_sub, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hUs',
      Matrix.mul_one]
    abel
  rw [hq]
  simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.sub_apply, Matrix.smul_apply, map_sub, RCLike.smul_re, Matrix.mul_assoc]
  field_simp
  ring

end Aux

/-! ### Theorem 5.55 -/

/-- **Theorem 5.55** (sufficient condition for positive definiteness). If `X`, `Y` are normalized
conjoined bases of (5.17) and `X` has no focal points in `(a, b]`, then `ℱ > 0`. -/
theorem isPosDefFunctional_of_noFocalPoints (hyp : SAHyp T P Q) {X Y : ℝ → Matrix n n 𝕂}
    (hXY : IsNormalizedConjoinedBases T P Q X Y) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T.kappa)
    (hab : a < b) (hnf : HasNoFocalPoints T P X a b) : IsPosDefFunctional T P Q a b := by
  obtain ⟨hX, hY, hW1⟩ := hXY
  have hbT := T.kappa_subset hb
  have hW : ∀ t ∈ T, t < b → wronskianM T P X Y t = 1 := fun t ht h ↦
    hW1 t (mem_kappa_of_lt_mem ht hbT h)
  rintro u u' ⟨hu, hua, hub⟩
  set f := quadIntegrand T P Q u u' with hf_def
  set Fq : ℝ → ℝ := fun c ↦ T.deltaIntegral f c b with hFq
  set G := piconeG T P X Y u with hG
  set R := piconeRem T P X u u' with hR
  have hfi : IntegrableOn f (Ico a b) T.deltaMeasure := hu.integrableOn_quad hyp
  -- Picone's identity on `[c, b]`
  have hPic : ∀ c ∈ T, a < c → c ≤ b → ∀ α,
      IntegrableOn (R α) (Ico c b) T.deltaMeasure ∧
        Fq c = G α b - G α c + T.deltaIntegral (R α) c b := by
    intro c hc hac hcb α
    obtain ⟨-, h2, h3⟩ := picone_integral hyp hX hY.1.1 hc hb hcb
      (fun t ht h1 h2 ↦ hnf.1 t ht (hac.trans_le h1) h2)
      (fun t ht _ h2 ↦ hW t ht h2) (hu.restrict hc hbT hac.le hcb le_rfl) α
    exact ⟨h2, h3⟩
  have hR0 : ∀ α, ∀ t ∈ T, a ≤ t → t < b → 0 ≤ R α t := fun α t ht h1 h2 ↦ by
    simp only [hR, piconeRem]
    exact re_quad_nonneg (hnf.2 t ht h1 h2) _
  have hRnn : ∀ α, ∀ c, a ≤ c → c ≤ b → 0 ≤ T.deltaIntegral (R α) c b := fun α c hac hcb ↦
    deltaIntegral_nonneg_of_nonneg hcb (fun t ht h1 h2 ↦ hR0 α t ht (hac.trans h1) h2)
  have hRmono : ∀ α, ∀ c ∈ T, ∀ d, a < c → c ≤ d → d ≤ b →
      T.deltaIntegral (R α) d b ≤ T.deltaIntegral (R α) c b := by
    intro α c hc d hac hcd hdb
    rw [T.deltaIntegral_of_le _ hdb, T.deltaIntegral_of_le _ (hcd.trans hdb)]
    refine setIntegral_mono_set (hPic c hc hac (hcd.trans hdb) α).1 ?_
      (Eventually.of_forall (Ico_subset_Ico_left hcd))
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure, ae_restrict_mem measurableSet_Ico]
      with t ht htI
    exact hR0 α t ht (hac.le.trans htI.1) htI.2
  have hGb : G 0 b = 0 := by simp [hG, piconeG, hub]
  -- vanishing of the remainder forces `u = 0`
  have hzero : ∀ d ∈ T, a < d → d ≤ b → T.deltaIntegral (R 0) d b ≤ 0 →
      ∀ t ∈ T, d ≤ t → t ≤ b → u t = 0 := by
    intro d hd had hdb hle t ht h1 h2
    have hi := (hPic d hd had hdb 0).1
    have hnn : 0 ≤ᵐ[T.deltaMeasure.restrict (Ico d b)] R 0 := by
      filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure, ae_restrict_mem measurableSet_Ico]
        with s hs hsI
      exact hR0 0 s hs (had.le.trans hsI.1) hsI.2
    have heq : T.deltaIntegral (R 0) d b = 0 := le_antisymm hle (hRnn 0 d had.le hdb)
    rw [T.deltaIntegral_of_le _ hdb, setIntegral_eq_zero_iff_of_nonneg_ae hnn hi] at heq
    have hc := picone_rem_zero hyp hX hY.1.1 hd hb hdb
      (fun s hs h1 h2 ↦ hnf.1 s hs (had.trans_le h1) h2) (fun s hs _ h2 ↦ hW s hs h2)
      (hu.restrict hd hbT had.le hdb le_rfl) (fun s hs h1 h2 ↦ hnf.2 s hs (had.le.trans h1) h2)
      heq
    have e1 := hc t ht h1 h2
    have e2 := hc b hbT hdb le_rfl
    rw [hub, Matrix.mul_zero] at e2
    rw [← e2] at e1
    have hUt := (isUnit_iff_isUnit_det _).mp (hnf.1 t ht (had.trans_le h1) h2)
    calc u t = X t * ((X t)⁻¹ * u t) := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hUt, Matrix.one_mul]
      _ = 0 := by rw [e1, Matrix.mul_zero]
  rcases T.sigma_eq_self_or_isRightScattered ha with hσ | hrs
  · ------------------------------------------------------------------
    -- `a` right-dense
    have hrd : T.IsRightDense a := ⟨ha, hσ, b, hbT, hab⟩
    set L := 𝓝[(T : Set ℝ) ∩ Ioi a] a with hL
    have : L.NeBot := (T.isRightDense_iff_nhdsWithin_Ioi_neBot ha).mp hrd
    have hLT : ∀ᶠ c in L, c ∈ (T : Set ℝ) ∩ Ioi a := self_mem_nhdsWithin
    have hLb : ∀ᶠ c in L, c < b := nhdsWithin_le_nhds (Iio_mem_nhds hab)
    have hLa : Tendsto (fun c ↦ c) L (𝓝 a) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    -- `ℱ_c^b(u) → ℱ(u)` as `c → a⁺`
    have hFq : Tendsto Fq L (𝓝 (quadFunctionalM T P Q a b u u')) := by
      have hμs : Tendsto (fun c ↦ (T.deltaMeasure.restrict (Ico a b)) (Ico a c)) L (𝓝 0) := by
        have hup : Tendsto (fun c ↦ ENNReal.ofReal (c - a)) L (𝓝 0) := by
          have := ENNReal.tendsto_ofReal (hLa.sub_const a)
          simpa using this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
          (Eventually.of_forall fun _ ↦ zero_le) ?_
        filter_upwards [hLT] with c hc
        rw [← T.deltaMeasure_Ico ha hc.1]
        exact Measure.restrict_apply_le _ _
      have hI := Integrable.tendsto_setIntegral_nhds_zero hfi hμs
      have h := (tendsto_const_nhds (x := quadFunctionalM T P Q a b u u')).sub hI
      rw [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [hLT, hLb] with c hc hcb
      rw [Measure.restrict_restrict measurableSet_Ico,
        inter_eq_left.mpr (Ico_subset_Ico_right hcb.le), ← T.deltaIntegral_of_le f hc.2.le]
      have h := (deltaIntegral_add_adjacent_of_integrableOn hc.2.le hcb.le
        (hfi.mono_set (Ico_subset_Ico_right hcb.le))
        (hfi.mono_set (Ico_subset_Ico_left hc.2.le))).2
      simp only [hFq, quadFunctionalM]
      rw [← h]
      ring
    -- the parameters `α(c) = -(P X^Δ)*(c) u(c)` tend to `0`
    have hu0 : Tendsto u L (𝓝 0) := hua ▸ hu.tendsto_right ha le_rfl hab
    have hqa : ∀ Z : ℝ → Matrix n n 𝕂, IsInMD T P Z →
        Tendsto (quasi T P Z) L (𝓝 (quasi T P Z a)) := fun Z hZ ↦
      (continuousWithinAt_of_continuousOn_kappa hZ.continuousOn_quasi ha).tendsto.mono_left
        (nhdsWithin_mono a (inter_subset_left (t := Ioi a)))
    set α : ℝ → Matrix n Unit 𝕂 := fun c ↦ -((quasi T P X c)ᴴ * u c) with hα
    have hα0 : Tendsto α L (𝓝 0) := by
      have hc : Continuous (fun p : Matrix n n 𝕂 × Matrix n Unit 𝕂 ↦ -((p.1)ᴴ * p.2)) :=
        (continuous_fst.matrix_conjTranspose.matrix_mul continuous_snd).neg
      have h := (hc.tendsto _).comp ((hqa X hX.1.1).prodMk_nhds hu0)
      simpa [Function.comp_def] using h
    have hGα : ∀ t', Tendsto (fun c ↦ G (α c) t') L (𝓝 (G 0 t')) := fun t' ↦
      ((continuous_piconeG (T := T) (P := P) X Y u t').tendsto 0).comp hα0
    have hGc : Tendsto (fun c ↦ G (α c) c) L (𝓝 0) := by
      have hc : Continuous (fun p : Matrix n Unit 𝕂 × Matrix n n 𝕂 × Matrix n n 𝕂 ↦
          -RCLike.re (((p.1)ᴴ * (p.2.1 * (p.2.2)ᴴ) * p.1) () ())) :=
        (continuous_reEntry.comp ((continuous_fst.matrix_conjTranspose.matrix_mul
          (continuous_snd.fst.matrix_mul continuous_snd.snd.matrix_conjTranspose)).matrix_mul
            continuous_fst)).neg
      have h := (hc.tendsto _).comp
        (hu0.prodMk_nhds ((hqa X hX.1.1).prodMk_nhds (hqa Y hY.1.1)))
      simp only [Function.comp_def, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.zero_apply, map_zero, neg_zero] at h
      refine h.congr' ?_
      filter_upwards [hLT, hLb] with c hc hcb
      exact (piconeG_neg_quasi hX hY (mem_kappa_of_lt_mem hc.1 hbT hcb)
        (hnf.1 c hc.1 hc.2 hcb.le) (hW c hc.1 hcb) u).symm
    -- nonnegativity
    have hlow : ∀ᶠ c in L, G (α c) b - G (α c) c ≤ Fq c := by
      filter_upwards [hLT, hLb] with c hc hcb
      rw [(hPic c hc.1 hc.2 hcb.le (α c)).2]
      linarith [hRnn (α c) c hc.2.le hcb.le]
    have hnonneg : 0 ≤ quadFunctionalM T P Q a b u u' := by
      have h := (hGα b).sub hGc
      rw [hGb, sub_zero] at h
      exact le_of_tendsto_of_tendsto h hFq hlow
    refine ⟨hnonneg, fun h0 t ht h1 h2 ↦ ?_⟩
    rcases h1.eq_or_lt with rfl | hat
    · exact hua
    refine hzero t ht hat h2 ?_ t ht le_rfl h2
    have hbound : ∀ᶠ c in L,
        T.deltaIntegral (R 0) t b ≤ Fq c + G (α c) c - G (α c) t + G 0 t - G 0 b := by
      filter_upwards [hLT, (nhdsWithin_le_nhds (Iio_mem_nhds hat) : ∀ᶠ c in L, c < t)]
        with c hc hct
      have e0 := (hPic t ht hat h2 0).2
      have e1 := (hPic t ht hat h2 (α c)).2
      have e2 := (hPic c hc.1 hc.2 (hct.le.trans h2) (α c)).2
      have hm := hRmono (α c) c hc.1 t hc.2 hct.le h2
      linarith
    have hlim := ((((hFq.add hGc).sub (hGα t)).add
      (tendsto_const_nhds (x := G 0 t))).sub (tendsto_const_nhds (x := G 0 b)))
    have := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hbound
    rw [h0, hGb] at this
    linarith
  · ------------------------------------------------------------------
    -- `a` right-scattered
    set s := T.σ a with hs_def
    have hsT : s ∈ T := T.sigma_mem ha
    have has : a < s := hrs.2
    have hsb : s ≤ b := T.sigma_le_of_lt hbT hab
    have ha2 : a ∈ kappa2 T := ⟨mem_kappa_of_lt_mem ha hbT hab, mem_kappa_of_le' hsT hb hsb⟩
    have hsplit : quadFunctionalM T P Q a b u u' = T.μ a * f a + Fq s := by
      have h := (deltaIntegral_add_adjacent_of_integrableOn has.le hsb
        (hfi.mono_set (Ico_subset_Ico_right hsb)) (hfi.mono_set (Ico_subset_Ico_left has.le))).2
      have h' := T.deltaIntegral_sigma f ha
      rw [← hs_def, smul_eq_mul] at h'
      rw [quadFunctionalM, ← h, h']
    obtain ⟨-, hPs⟩ := hPic s hsT has hsb 0
    have hu'a : u' a = (T.μ a)⁻¹ • u s := by
      rw [hu.deriv_of_isRightScattered ha le_rfl hab hrs, hua, sub_zero]
    have hGs : G 0 s = RCLike.re (((u s)ᴴ * (quasi T P X s * (X s)⁻¹ * u s)) () ()) := by
      simp [hG, piconeG]
    have hjump := jump_identity hX.1 ha2 hrs (hnf.1 s hsT has hsb) (u s)
    have hC : 0 ≤ (T.μ a)⁻¹ * RCLike.re (((u s)ᴴ * (P a * X a * (X s)⁻¹) * u s) () ()) := by
      refine mul_nonneg (inv_nonneg.mpr (T.mu_nonneg a)) ?_
      have hD := (hnf.2 a ha le_rfl hab).conjTranspose_mul_mul_same (P a)
      have hPa : (P a)ᴴ = P a := hyp.hermitian_P a ha
      have hPu := (isUnit_iff_isUnit_det _).mp (hyp.isUnit_P a ha)
      have e : (P a)ᴴ * (X a * (X s)⁻¹ * (P a)⁻¹) * P a = P a * X a * (X s)⁻¹ := by
        rw [hPa, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right (h := hPu),
          ← Matrix.mul_assoc]
      rw [e] at hD
      exact re_quad_nonneg hD _
    have hF : quadFunctionalM T P Q a b u u' =
        (T.μ a)⁻¹ * RCLike.re (((u s)ᴴ * (P a * X a * (X s)⁻¹) * u s) () ()) +
          T.deltaIntegral (R 0) s b := by
      rw [hsplit, hPs, hGb, ← hjump, hGs]
      simp only [hf_def, quadIntegrand, hu'a]
      ring
    have hRs := hRnn 0 s has.le hsb
    refine ⟨by rw [hF]; positivity, fun h0 t ht h1 h2 ↦ ?_⟩
    rcases h1.eq_or_lt with rfl | hat
    · exact hua
    · exact hzero s hsT has hsb (by linarith) t ht (T.sigma_le_of_lt ht hat) h2

end TimeScale.Systems
