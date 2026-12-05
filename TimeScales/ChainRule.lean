/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.DeltaIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Chain Rules and Substitution on Time Scales

This file formalizes results from Section 1.5 of Bohner and Peterson,
*Dynamic Equations on Time Scales: An Introduction with Applications* (2001).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeScale

section MeanValueChainRule

variable {T : TimeScale} {f g : ℝ → ℝ} {g' t : ℝ}

/-- **Mean value chain rule** (Theorem 1.87).

Continuity of the inner function on `ℝ` supplies the intermediate-value point between
`g t` and `g (σ t)` at right-scattered points. -/
theorem exists_hasDeltaDerivAt_comp
    (hf : ContDiff ℝ 1 f)
    (hg : Continuous g)
    (hderiv : T.HasDeltaDerivAt g g' t)
    (ht : t ∈ T.kappa) :
    ∃ c ∈ Icc t (T.σ t),
      T.HasDeltaDerivAt (f ∘ g) (deriv f (g c) * g') t := by
  have htT : t ∈ T := T.kappa_subset ht
  rcases T.sigma_eq_self_or_isRightScattered htT with hσ | hrs
  · have hg' := (T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ).mp hderiv
    have hf' : HasDerivAt f (deriv f (g t)) (g t) :=
      ((hf.differentiable one_ne_zero).differentiableAt).hasDerivAt
    have hcomp := hf'.comp_hasDerivWithinAt t hg'
    refine ⟨t, by simp [hσ], ?_⟩
    rw [T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ]
    simpa [Function.comp_def, hσ] using hcomp
  · by_cases heq : g (T.σ t) = g t
    · have hgzero : g' = 0 := by
        have hshift := hderiv.apply_sigma htT
        rw [heq] at hshift
        simp only [smul_eq_mul] at hshift
        have hmul : T.μ t * g' = 0 := by
          linarith
        exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hrs.mu_pos)
      refine ⟨t, ⟨le_rfl, (T.le_sigma t)⟩, ?_⟩
      rw [T.hasDeltaDerivAt_iff_of_isRightScattered hrs]
      refine ⟨?_, ?_⟩
      · exact (hf.continuous.continuousAt.comp hg.continuousAt).continuousWithinAt
      · simp [heq, hgzero]
    · have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
      have hmean : ∃ ξ ∈ uIcc (g t) (g (T.σ t)),
          deriv f ξ = (f (g (T.σ t)) - f (g t)) / (g (T.σ t) - g t) := by
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · obtain ⟨ξ, hξ, hξeq⟩ :=
            exists_deriv_eq_slope f hlt (hf.continuous.continuousOn)
              hfd.differentiableOn
          have hslope :
              (f (g t) - f (g (T.σ t))) / (g t - g (T.σ t)) =
                (f (g (T.σ t)) - f (g t)) / (g (T.σ t) - g t) := by
            field_simp [sub_ne_zero.mpr (ne_of_gt hlt)]
            ; ring
          refine ⟨ξ, ?_, ?_⟩
          · rw [uIcc_of_ge hlt.le]
            exact ⟨hξ.1.le, hξ.2.le⟩
          · rw [hslope] at hξeq
            exact hξeq
        · obtain ⟨ξ, hξ, hξeq⟩ :=
            exists_deriv_eq_slope f hgt (hf.continuous.continuousOn)
              hfd.differentiableOn
          refine ⟨ξ, ?_, ?_⟩
          · rw [uIcc_of_le hgt.le]
            exact ⟨hξ.1.le, hξ.2.le⟩
          · exact hξeq
      obtain ⟨ξ, hξ, hξeq⟩ := hmean
      have hgOn : ContinuousOn g (uIcc t (T.σ t)) :=
        hg.continuousOn
      have hξimage : ξ ∈ g '' uIcc t (T.σ t) :=
        intermediate_value_uIcc hgOn hξ
      obtain ⟨c, hc, hgc⟩ := hξimage
      have hcIcc : c ∈ Icc t (T.σ t) := by
        simpa [uIcc_of_le (T.le_sigma t)] using hc
      have hshift := hderiv.apply_sigma htT
      have hgap : g (T.σ t) - g t = T.μ t * g' := by
        rw [hshift]
        simp only [smul_eq_mul]
        ring
      have hgne : g' ≠ 0 := by
        intro hz
        have hgapzero : g (T.σ t) - g t = 0 := by rw [hgap, hz, mul_zero]
        exact heq (sub_eq_zero.mp hgapzero)
      have hformula :
          deriv f (g c) * g' =
            (T.μ t)⁻¹ * (f (g (T.σ t)) - f (g t)) := by
        rw [hgc, hξeq, hgap]
        field_simp [hrs.mu_pos.ne', hgne]
      refine ⟨c, hcIcc, ?_⟩
      rw [T.hasDeltaDerivAt_iff_of_isRightScattered hrs]
      refine ⟨?_, ?_⟩
      · exact (hf.continuous.continuousAt.comp hg.continuousAt).continuousWithinAt
      · simpa [Function.comp_def, smul_eq_mul] using hformula

end MeanValueChainRule

section PotzscheChainRule

variable {T : TimeScale} {f g : ℝ → ℝ} {g' t : ℝ}

/-- **Pötzsche's chain rule** (Theorem 1.90). -/
theorem hasDeltaDerivAt_comp
    (hf : ContDiff ℝ 1 f)
    (hderiv : T.HasDeltaDerivAt g g' t)
    (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (f ∘ g)
      ((∫ h in (0 : ℝ)..1, deriv f (g t + h * T.μ t * g')) * g') t := by
  have htT : t ∈ T := T.kappa_subset ht
  rcases T.sigma_eq_self_or_isRightScattered htT with hσ | hrs
  · have hg' := (T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ).mp hderiv
    have hf' : HasDerivAt f (deriv f (g t)) (g t) :=
      ((hf.differentiable one_ne_zero).differentiableAt).hasDerivAt
    have hcomp := hf'.comp_hasDerivWithinAt t hg'
    have hinterval :
        (∫ h in (0 : ℝ)..1, deriv f (g t + h * T.μ t * g')) = deriv f (g t) := by
      simp [hσ, TimeScale.μ]
    rw [T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ]
    simpa [Function.comp_def, hσ, hinterval] using hcomp
  · let d : ℝ := T.μ t * g'
    let φ : ℝ → ℝ := fun x ↦ g t + x * d
    let H : ℝ → ℝ := f ∘ φ
    have hφsmooth : ContDiff ℝ 1 φ := by
      have hconst : ContDiff ℝ 1 (fun _ : ℝ ↦ g t) := contDiff_const
      have hdconst : ContDiff ℝ 1 (fun _ : ℝ ↦ d) := contDiff_const
      have hmul : ContDiff ℝ 1 (fun x : ℝ ↦ x * d) :=
        contDiff_id.mul hdconst
      have hsum : ContDiff ℝ 1 (fun x : ℝ ↦ g t + x * d) := hconst.add hmul
      simpa [φ] using hsum
    have hHsmooth : ContDiff ℝ 1 H := hf.comp hφsmooth
    have hHderiv (x : ℝ) :
        deriv H x = deriv f (φ x) * d := by
      have hφ' : HasDerivAt φ d x := by
        simpa [φ, mul_comm] using
          ((hasDerivAt_id x).mul_const d).const_add (g t)
      have hf'x : HasDerivAt f (deriv f (φ x)) (φ x) :=
        ((hf.differentiable one_ne_zero).differentiableAt).hasDerivAt
      simpa [H, Function.comp_def] using (hf'x.comp x hφ').deriv
    have hFTC :=
      intervalIntegral.integral_deriv_of_contDiffOn_uIcc
        (a := 0) (b := 1) hHsmooth.contDiffOn
    have hchange :
        (∫ h in (0 : ℝ)..1, deriv f (φ h) * d) =
          f (g t + d) - f (g t) := by
      calc
        (∫ h in (0 : ℝ)..1, deriv f (φ h) * d) =
            ∫ h in (0 : ℝ)..1, deriv H h := by
              apply intervalIntegral.integral_congr
              intro x hx
              simpa [H, Function.comp_def] using (hHderiv x).symm
        _ = H 1 - H 0 := hFTC
        _ = f (g t + d) - f (g t) := by simp [H, φ, d]
    let A : ℝ := ∫ h in (0 : ℝ)..1, deriv f (g t + h * T.μ t * g')
    have hscale :
        (∫ h in (0 : ℝ)..1, deriv f (φ h) * d) = T.μ t * (A * g') := by
      calc
        (∫ h in (0 : ℝ)..1, deriv f (φ h) * d) =
            ∫ h in (0 : ℝ)..1, T.μ t * (deriv f (φ h) * g') := by
              apply intervalIntegral.integral_congr
              intro x hx
              dsimp [φ, d]
              ring
        _ = T.μ t * (∫ h in (0 : ℝ)..1, deriv f (φ h) * g') := by
              rw [intervalIntegral.integral_const_mul]
        _ = T.μ t * (A * g') := by
              rw [intervalIntegral.integral_mul_const]
              simp [A, φ, d, mul_assoc]
    have hformula :
        A * g' = (T.μ t)⁻¹ * (f (g (T.σ t)) - f (g t)) := by
      have hshift := hderiv.apply_sigma htT
      have hgt : g t + d = g (T.σ t) := by
        dsimp [d]
        rw [hshift]
        simp only [smul_eq_mul]
      have hμne : T.μ t ≠ 0 := ne_of_gt hrs.mu_pos
      have hprod : T.μ t * (A * g') =
          f (g (T.σ t)) - f (g t) := by
        calc
          T.μ t * (A * g') =
              ∫ h in (0 : ℝ)..1, deriv f (φ h) * d := hscale.symm
          _ = f (g (T.σ t)) - f (g t) := by
            rw [← hgt]
            exact hchange
      calc
        A * g' = (T.μ t)⁻¹ * (T.μ t * (A * g')) := by
          field_simp [hμne]
        _ = (T.μ t)⁻¹ * (f (g (T.σ t)) - f (g t)) := by rw [hprod]
    have hcont : ContinuousWithinAt (f ∘ g) (T : Set ℝ) t :=
      hf.continuous.continuousAt.comp_continuousWithinAt
        (hderiv.continuousWithinAt htT)
    rw [T.hasDeltaDerivAt_iff_of_isRightScattered hrs]
    refine ⟨hcont, ?_⟩
    simpa [A, Function.comp_def, smul_eq_mul] using hformula

end PotzscheChainRule

section JumpCommutation

variable {T U : TimeScale} {ν : ℝ → ℝ} {t : ℝ}

/-- **Exercise 1.92 (forward jump commutation).**

For a strictly increasing bijection between time scales, the forward jump operators commute.
At right-dense points, continuity of the map is stated explicitly; it follows from delta
differentiability whenever that hypothesis is available. -/
theorem sigma_eq_of_strictMonoOn_image
    (hstrict : StrictMonoOn ν (T : Set ℝ))
    (himage : ν '' (T : Set ℝ) = (U : Set ℝ))
    (hcont : T.IsRightDense t → ContinuousWithinAt ν (T : Set ℝ) t)
    (ht : t ∈ T) :
    ν (T.σ t) = U.σ (ν t) := by
  have htU : ν t ∈ U := by
    change ν t ∈ (U : Set ℝ)
    rw [← himage]
    exact mem_image_of_mem ν ht
  have htarget_preimage : ∀ y ∈ U, ∃ s ∈ T, ν s = y := by
    intro y hy
    have hy' : y ∈ ν '' (T : Set ℝ) := by rwa [himage]
    change ∃ s ∈ (T : Set ℝ), ν s = y
    exact hy'
  rcases T.isRightScattered_or_isRightDense_or_isGreatest ht with hrs | hrd | hmax
  · have hjump_mem : ν (T.σ t) ∈ U := by
      change ν (T.σ t) ∈ (U : Set ℝ)
      rw [← himage]
      exact mem_image_of_mem ν (T.sigma_mem ht)
    have hjump_gt : ν t < ν (T.σ t) :=
      (hstrict.lt_iff_lt ht (T.sigma_mem ht)).2 hrs.lt_sigma
    have htarget_exists : ∃ y ∈ U, ν t < y := ⟨ν (T.σ t), hjump_mem, hjump_gt⟩
    have htarget_nonempty : {y : ℝ | y ∈ U ∧ ν t < y}.Nonempty :=
      ⟨ν (T.σ t), hjump_mem, hjump_gt⟩
    have hge : ν (T.σ t) ≤ U.σ (ν t) := by
      rw [U.sigma_eq_sInf htarget_exists]
      apply le_csInf htarget_nonempty
      intro y hy
      obtain ⟨s, hs, hsy⟩ := htarget_preimage y hy.1
      have hts : t < s := (hstrict.lt_iff_lt ht hs).1 (hsy ▸ hy.2)
      have hσs : T.σ t ≤ s := T.sigma_le_of_lt hs hts
      rcases eq_or_lt_of_le hσs with heq | hlt
      · rw [heq, hsy]
      · exact (hstrict (T.sigma_mem ht) hs hlt).le.trans_eq hsy
    have hle : U.σ (ν t) ≤ ν (T.σ t) :=
      U.sigma_le_of_lt hjump_mem hjump_gt
    exact le_antisymm hge hle
  · have hcont' := hcont hrd
    rw [Metric.continuousWithinAt_iff] at hcont'
    have hrdU : U.IsRightDense (ν t) := by
      refine (U.isRightDense_iff htU).2 ?_
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := hcont' ε hε
      obtain ⟨s, hs, hts, hsδ⟩ :=
        (T.isRightDense_iff ht).mp hrd δ hδ
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
        linarith
      have hνdist : dist (ν s) (ν t) < ε := hball hs hdist
      have hνupper : ν s < ν t + ε := by
        rw [Real.dist_eq] at hνdist
        have := (abs_lt.mp hνdist).2
        linarith
      have hνsU : ν s ∈ U := by
        change ν s ∈ (U : Set ℝ)
        rw [← himage]
        exact mem_image_of_mem ν hs
      exact ⟨ν s, hνsU, (hstrict.lt_iff_lt ht hs).2 hts, hνupper⟩
    rw [hrd.sigma_eq, hrdU.sigma_eq]
  · have hmaxU : IsGreatest (U : Set ℝ) (ν t) := by
      refine ⟨htU, ?_⟩
      intro y hy
      obtain ⟨s, hs, rfl⟩ := htarget_preimage y hy
      exact hstrict.monotoneOn hs ht (hmax.2 hs)
    rw [T.sigma_eq_self_of_isGreatest hmax, U.sigma_eq_self_of_isGreatest hmaxU]

end JumpCommutation

section ChangeOfTimeScale

variable {T U : TimeScale} {ν : ℝ → ℝ} {ν' : ℝ} {t : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {w : ℝ → E} {w' : E}

/-- **Change-of-time-scale chain rule** (Theorem 1.93).

The jump-commutation identity is stated explicitly so the result applies to any pair of scales
and map for which it has been established. -/
theorem HasDeltaDerivAt.comp_of_sigma
    (hν : T.HasDeltaDerivAt ν ν' t)
    (hw : U.HasDeltaDerivAt w w' (ν t))
    (ht : t ∈ T)
    (hstrict : StrictMonoOn ν (T : Set ℝ))
    (himage : ν '' (T : Set ℝ) = (U : Set ℝ)) :
    T.HasDeltaDerivAt (w ∘ ν) (ν' • w') t := by
  have hmap : ∀ s ∈ T, ν s ∈ U := by
    intro s hs
    change ν s ∈ (U : Set ℝ)
    rw [← himage]
    exact mem_image_of_mem ν hs
  have hσ := sigma_eq_of_strictMonoOn_image hstrict himage
    (fun hrd ↦ hν.continuousWithinAt ht) ht
  rcases T.sigma_eq_self_or_isRightScattered ht with htdense | htrs
  · have hDenseU : U.σ (ν t) = ν t := by
      rw [← hσ, htdense]
    have hνDense := (T.hasDeltaDerivAt_iff_hasDerivWithinAt htdense).mp hν
    have hwDense := (U.hasDeltaDerivAt_iff_hasDerivWithinAt hDenseU).mp hw
    rw [T.hasDeltaDerivAt_iff_hasDerivWithinAt htdense]
    exact hwDense.scomp t hνDense (fun s hs ↦ hmap s hs)
  · have hνraw := hν
    have hwraw := hw
    rw [T.hasDeltaDerivAt_iff_of_isRightScattered htrs] at hν ⊢
    have htU : ν t ∈ U := hmap t ht
    have hUjump : ν (T.σ t) = U.σ (ν t) := hσ
    have hUrs : U.IsRightScattered (ν t) := by
      refine ⟨htU, ?_⟩
      rw [← hUjump]
      exact hstrict ht (T.sigma_mem ht) htrs.lt_sigma
    have hwσ := hwraw.apply_sigma htU
    have hμ : U.μ (ν t) = T.μ t * ν' := by
      unfold TimeScale.μ
      rw [← hUjump, hνraw.apply_sigma ht]
      simp only [smul_eq_mul]
      rw [add_sub_cancel_left]
      rfl
    have hcont : ContinuousWithinAt (w ∘ ν) (T : Set ℝ) t :=
      (hwraw.continuousWithinAt htU).comp (hνraw.continuousWithinAt ht)
        (fun s hs ↦ hmap s hs)
    refine ⟨hcont, ?_⟩
    rw [Function.comp_apply, Function.comp_apply, hUjump, hwσ, hμ,
      add_sub_cancel_left, smul_smul]
    congr 1
    field_simp [htrs.mu_pos.ne']

end ChangeOfTimeScale

section InverseChainRule

variable {T U : TimeScale} {ν νInv νd : ℝ → ℝ} {t : ℝ}

/-- **Derivative of the inverse** (Theorem 1.97).

For dense points, continuity of the inverse within the target time scale is stated explicitly;
the inverse-function theorem on filters within sets then supplies its derivative. -/
theorem hasDeltaDerivAt_inverse
    (hstrict : StrictMonoOn ν (T : Set ℝ))
    (himage : ν '' (T : Set ℝ) = (U : Set ℝ))
    (hνd : T.HasDeltaDerivAt ν (νd t) t)
    (ht : t ∈ T.kappa)
    (hνne : νd t ≠ 0)
    (hInvCont : ContinuousWithinAt νInv (U : Set ℝ) (ν t))
    (hInvMap : ∀ s ∈ U, νInv s ∈ T)
    (hInvLeft : ∀ s ∈ T, νInv (ν s) = s)
    (hInvRight : ∀ r ∈ U, ν (νInv r) = r) :
    U.HasDeltaDerivAt νInv (νd t)⁻¹ (ν t) := by
  have htT : t ∈ T := T.kappa_subset ht
  have hmap : ∀ s ∈ T, ν s ∈ U := by
    intro s hs
    change ν s ∈ (U : Set ℝ)
    rw [← himage]
    exact mem_image_of_mem ν hs
  have hy : ν t ∈ U := hmap t htT
  have hσ := sigma_eq_of_strictMonoOn_image hstrict himage
    (fun hrd ↦ hνd.continuousWithinAt htT) htT
  rcases T.sigma_eq_self_or_isRightScattered htT with hdense | hrs
  · have hUσ : U.σ (ν t) = ν t := by rw [← hσ, hdense]
    have hνWithin := (T.hasDeltaDerivAt_iff_hasDerivWithinAt hdense).mp hνd
    have hInvTendsto : Tendsto νInv (𝓝[(U : Set ℝ)] (ν t)) (𝓝[(T : Set ℝ)] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa [hInvLeft t htT] using hInvCont.tendsto
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact hInvMap s hs
    let e : ℝ ≃L[ℝ] ℝ :=
      { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ (νd t) hνne
        continuous_toFun := continuous_const_smul _
        continuous_invFun := continuous_const_smul _ }
    have hνF : HasFDerivWithinAt ν (e : ℝ →L[ℝ] ℝ) (T : Set ℝ) t := by
      convert hνWithin.hasFDerivWithinAt using 1
      apply ContinuousLinearMap.ext
      intro x
      change (νd t) * x = x * νd t
      ring
    have hInvComp : ∀ᶠ s in 𝓝[(U : Set ℝ)] (ν t), ν (νInv s) = s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hInvRight s hs
    have hInvTendsto' :
        Tendsto νInv (𝓝[(U : Set ℝ)] (ν t))
          (𝓝[(T : Set ℝ)] (νInv (ν t))) := by
      simpa [hInvLeft t htT] using hInvTendsto
    have hνF' :
        HasFDerivWithinAt ν (e : ℝ →L[ℝ] ℝ) (T : Set ℝ) (νInv (ν t)) := by
      simpa [hInvLeft t htT] using hνF
    have hInvF := HasFDerivWithinAt.of_local_left_inverse
      hInvTendsto' hνF' hy hInvComp
    have heInv : e.symm 1 = (νd t)⁻¹ := by
      change (νd t)⁻¹ • (1 : ℝ) = (νd t)⁻¹
      simp
    rw [U.hasDeltaDerivAt_iff_hasDerivWithinAt hUσ]
    simpa [heInv] using hInvF.hasDerivWithinAt
  · have hUrs : U.IsRightScattered (ν t) := by
      refine ⟨hy, ?_⟩
      rw [← hσ]
      exact hstrict htT (T.sigma_mem htT) hrs.lt_sigma
    have hUjump : ν (T.σ t) = U.σ (ν t) := hσ
    have hμ : U.μ (ν t) = T.μ t * νd t := by
      unfold TimeScale.μ
      rw [← hUjump, hνd.apply_sigma htT]
      simp only [smul_eq_mul]
      rw [add_sub_cancel_left]
      rfl
    rw [U.hasDeltaDerivAt_iff_of_isRightScattered hUrs]
    refine ⟨hInvCont, ?_⟩
    rw [← hUjump, hInvLeft (T.σ t) (T.sigma_mem htT), hInvLeft t htT, hμ]
    rw [show T.σ t - t = T.μ t by rfl]
    simp only [smul_eq_mul]
    field_simp [hrs.mu_pos.ne', hνne]

end InverseChainRule

section Substitution

variable {T U : TimeScale} {ν νInv νd f : ℝ → ℝ}

/-- **Substitution for the delta integral** (Theorem 1.98).

Besides the order and jump compatibility of the time-scale map, the transformed integrand is
assumed rd-continuous on the target scale. This is the regularity needed to apply the fundamental
theorem of calculus there. The inverse identities are only required on the two time scales. -/
theorem deltaIntegral_substitution
    (hstrict : StrictMonoOn ν (T : Set ℝ))
    (himage : ν '' (T : Set ℝ) = (U : Set ℝ))
    (hνd : ∀ t ∈ T.kappa, T.HasDeltaDerivAt ν (νd t) t)
    (hνrd : T.IsRdContinuous νd)
    (hfrd : T.IsRdContinuous f)
    (hcompRd : U.IsRdContinuous (fun s ↦ f (νInv s)))
    (hinv : ∀ t ∈ T, νInv (ν t) = t)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.deltaIntegral (fun t ↦ f t * νd t) a b =
      U.deltaIntegral (fun s ↦ f (νInv s)) (ν a) (ν b) := by
  let F : ℝ → ℝ := fun s ↦ U.deltaIntegral (fun r ↦ f (νInv r)) (ν a) s
  have hmap : ∀ t ∈ T, ν t ∈ U := by
    intro t ht
    change ν t ∈ (U : Set ℝ)
    rw [← himage]
    exact mem_image_of_mem ν ht
  have hF : ∀ t ∈ T.kappa,
      T.HasDeltaDerivAt (F ∘ ν) (f t * νd t) t := by
    intro t htk
    have ht : t ∈ T := T.kappa_subset htk
    have hνt : ν t ∈ U := hmap t ht
    have hprimitive :
        U.HasDeltaDerivAt F (f (νInv (ν t))) (ν t) := by
      simpa [F] using U.hasDeltaDerivAt_deltaIntegral hcompRd (hmap a ha) hνt
    have hchain := (hνd t htk).comp_of_sigma hprimitive ht hstrict himage
    simpa [Function.comp_def, hinv t ht, smul_eq_mul, mul_comm] using hchain
  have hrd : T.IsRdContinuous (fun t ↦ f t * νd t) := hfrd.mul hνrd
  have hFTC := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrd hF ha hb
  simpa [F, Function.comp_def] using hFTC

end Substitution

end TimeScale
