/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SecondOrder.SecondOrder

/-!
# Uniqueness for second order initial value problems (Bohner & Peterson, Theorem 3.4)

The book obtains Theorem 3.4 from Corollary 5.90. We prove the uniqueness part directly:
the pair `V = (w, w^Δ)` of a solution of the homogeneous equation satisfies
`‖V^Δ‖ ≤ (1 + |p| + |q|) ‖V‖`, which with the mean value inequality gives local uniqueness at
dense points; at scattered points the equation (and, going backward, the regressivity
condition (3.2)) determines the next value. The two induction principles on time scales
(forward and backward) then propagate `V = 0` from `t₀`.

## Main statements

* `BPCh3.eq_zero_of_initial`: the homogeneous case.
* `BPCh3.IsSolution.eq_of_initial` (Theorem 3.4, uniqueness).
-/

@[expose] public section

open Set Filter Topology Metric

namespace BPCh3

open TimeScale

variable {T : TimeScale}

/-! ### `T^κ` and `T^{κ²}` near a point -/

theorem isGreatest_of_not_mem_kappa {s : ℝ} (hs : s ∈ T) (hsk : s ∉ T.kappa) :
    IsGreatest (T : Set ℝ) s := by
  by_contra h
  exact hsk ⟨hs, fun h' ↦ h h'.1⟩

theorem eq_of_not_mem_kappa {s m : ℝ} (hs : s ∈ T) (hsk : s ∉ T.kappa) (hm : m ∈ T)
    (hmk : m ∉ T.kappa) : s = m :=
  le_antisymm ((isGreatest_of_not_mem_kappa hm hmk).2 hs)
    ((isGreatest_of_not_mem_kappa hs hsk).2 hm)

/-- Points of `T` below a point of `T^{κ²}` lie in `T^{κ²}`. -/
theorem mem_kappa2_of_le {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ kappa2 T) (h : t ≤ t₀) :
    t ∈ kappa2 T := by
  rcases h.lt_or_eq with h | rfl
  · have ht₀T : t₀ ∈ T := ht₀.1.1
    refine ⟨T.mem_kappa_of_lt ht ht₀T h, ?_⟩
    rcases (T.sigma_le_of_lt ht₀T h).lt_or_eq with h' | h'
    · exact T.mem_kappa_of_lt (T.sigma_mem ht) ht₀T h'
    · rw [h']; exact ht₀.1
  · exact ht₀

/-- Points of `T^{κ²}` have a `T`-neighbourhood inside `T^{κ²}`. -/
theorem eventually_mem_kappa2 {t : ℝ} (ht : t ∈ kappa2 T) :
    ∀ᶠ s in 𝓝[(T : Set ℝ)] t, s ∈ kappa2 T := by
  suffices H : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, s ∈ T → T.σ s ∈ T.kappa by
    filter_upwards [eventually_mem_kappa ht.1, H, self_mem_nhdsWithin] with s h1 h2 h3
    exact ⟨h1, h2 h3⟩
  by_cases hm : ∃ m ∈ T, m ∉ T.kappa
  · obtain ⟨m, hmT, hmk⟩ := hm
    have htm : t ≠ m := fun h ↦ hmk (h ▸ ht.1)
    have hσm : ∀ s ∈ T, T.σ s ∉ T.kappa → T.σ s = m := fun s hs hsk ↦
      eq_of_not_mem_kappa (T.sigma_mem hs) hsk hmT hmk
    have hmax := isGreatest_of_not_mem_kappa hmT hmk
    by_cases hr : ∃ r ∈ T, r ≠ m ∧ T.σ r = m
    · obtain ⟨r, hrT, hrm, hσr⟩ := hr
      have hrlt : r < m := lt_of_le_of_ne (hmax.2 hrT) hrm
      have htr : t ≠ r := by
        rintro rfl
        exact hmk (hσr ▸ ht.2)
      filter_upwards [(eventually_ne_nhds htm).filter_mono nhdsWithin_le_nhds,
        (eventually_ne_nhds htr).filter_mono nhdsWithin_le_nhds] with s hsm hsr hsT
      by_contra hk
      have hσs := hσm s hsT hk
      rcases lt_trichotomy s r with h | h | h
      · have := T.sigma_le_of_lt hrT h
        linarith
      · exact hsr h
      · have h1 := T.sigma_le_of_lt hsT h
        have h2 := hmax.2 hsT
        exact hsm (le_antisymm h2 (by linarith))
    · push Not at hr
      filter_upwards [(eventually_ne_nhds htm).filter_mono nhdsWithin_le_nhds] with s hsm hsT
      by_contra hk
      have hσs := hσm s hsT hk
      by_cases hsm' : s = m
      · exact hsm hsm'
      · exact hr s hsT hsm' hσs |>.elim
  · push Not at hm
    exact Eventually.of_forall fun s hs ↦ hm _ (T.sigma_mem hs)

/-! ### Pairs and the local estimate -/

theorem hasDeltaDerivAt_prodMk {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hf : T.HasDeltaDerivAt f f' t) (hg : T.HasDeltaDerivAt g g' t) :
    T.HasDeltaDerivAt (fun s ↦ (f s, g s)) (f', g') t := by
  intro ε hε
  filter_upwards [hf ε hε, hg ε hε] with s h1 h2
  rw [Prod.norm_def]
  exact max_le (by simpa using h1) (by simpa using h2)

/-- A function vanishing at `a` with `‖V^Δ‖ ≤ K ‖V‖` on `[a, b]`, `K (b - a) < 1`, vanishes
at `b`. -/
theorem eq_zero_of_local_fwd {V V' : ℝ → ℂ × ℂ} {K a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (hK : 0 ≤ K) (hKab : K * (b - a) < 1)
    (hV : ∀ s ∈ T, a ≤ s → s ≤ b → T.HasDeltaDerivAt V (V' s) s ∧ ‖V' s‖ ≤ K * ‖V s‖)
    (h0 : V a = 0) : V b = 0 := by
  set S : Set ℝ := Icc a b ∩ (T : Set ℝ) with hSdef
  have hS : IsCompact S := isCompact_Icc.inter_right T.isClosed
  have hne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hcont : ContinuousOn (fun s ↦ ‖V s‖) S := fun s hs ↦
    (((hV s hs.2 hs.1.1 hs.1.2).1.continuousWithinAt hs.2).mono inter_subset_right).norm
  obtain ⟨c, hcS, hmax⟩ := hS.exists_isMaxOn hne hcont
  have hle : ∀ s ∈ S, ‖V s‖ ≤ ‖V c‖ := fun s hs ↦ hmax hs
  have hmvi := T.norm_sub_le_of_hasDeltaDerivAt (f := V) (M := K * ‖V c‖) ha hcS.2 hcS.1.1
    (fun s hs has hsc ↦ ⟨V' s, (hV s hs has (hsc.le.trans hcS.1.2)).1,
      (hV s hs has (hsc.le.trans hcS.1.2)).2.trans
        (mul_le_mul_of_nonneg_left (hle s ⟨⟨has, hsc.le.trans hcS.1.2⟩, hs⟩) hK)⟩)
    (fun _ ↦ (hV c hcS.2 hcS.1.1 hcS.1.2).1.continuousWithinAt hcS.2)
  rw [h0, sub_zero] at hmvi
  have hM : 0 ≤ ‖V c‖ := norm_nonneg _
  have hca : c - a ≤ b - a := by linarith [hcS.1.2]
  have h1 : ‖V c‖ ≤ K * ‖V c‖ * (b - a) :=
    hmvi.trans (mul_le_mul_of_nonneg_left hca (mul_nonneg hK hM))
  have h2 : ‖V c‖ = 0 := by nlinarith
  exact norm_le_zero_iff.mp ((hle b ⟨⟨hab, le_rfl⟩, hb⟩).trans h2.le)

/-- Backward version of `eq_zero_of_local_fwd`: vanishing at `b` gives vanishing at `a`. -/
theorem eq_zero_of_local_bwd {V V' : ℝ → ℂ × ℂ} {K a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (hK : 0 ≤ K) (hKab : K * (b - a) < 1)
    (hV : ∀ s ∈ T, a ≤ s → s ≤ b → T.HasDeltaDerivAt V (V' s) s ∧ ‖V' s‖ ≤ K * ‖V s‖)
    (h0 : V b = 0) : V a = 0 := by
  set S : Set ℝ := Icc a b ∩ (T : Set ℝ) with hSdef
  have hS : IsCompact S := isCompact_Icc.inter_right T.isClosed
  have hne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hcont : ContinuousOn (fun s ↦ ‖V s‖) S := fun s hs ↦
    (((hV s hs.2 hs.1.1 hs.1.2).1.continuousWithinAt hs.2).mono inter_subset_right).norm
  obtain ⟨c, hcS, hmax⟩ := hS.exists_isMaxOn hne hcont
  have hle : ∀ s ∈ S, ‖V s‖ ≤ ‖V c‖ := fun s hs ↦ hmax hs
  have hmvi := T.norm_sub_le_of_hasDeltaDerivAt (f := V) (M := K * ‖V c‖) hcS.2 hb hcS.1.2
    (fun s hs hcs hsb ↦ ⟨V' s, (hV s hs (hcS.1.1.trans hcs) hsb.le).1,
      (hV s hs (hcS.1.1.trans hcs) hsb.le).2.trans
        (mul_le_mul_of_nonneg_left (hle s ⟨⟨hcS.1.1.trans hcs, hsb.le⟩, hs⟩) hK)⟩)
    (fun _ ↦ (hV b hb hab le_rfl).1.continuousWithinAt hb)
  rw [h0, zero_sub, norm_neg] at hmvi
  have hM : 0 ≤ ‖V c‖ := norm_nonneg _
  have hca : b - c ≤ b - a := by linarith [hcS.1.1]
  have h1 : ‖V c‖ ≤ K * ‖V c‖ * (b - a) :=
    hmvi.trans (mul_le_mul_of_nonneg_left hca (mul_nonneg hK hM))
  have h2 : ‖V c‖ = 0 := by nlinarith
  exact norm_le_zero_iff.mp ((hle a ⟨⟨le_rfl, hab⟩, ha⟩).trans h2.le)

/-- A function continuous within `T` at `t` that vanishes eventually along a nontrivial
one-sided filter vanishes at `t`. -/
theorem eq_zero_of_eventually {f : ℝ → ℂ} {X : Set ℝ} {t : ℝ}
    (hc : ContinuousWithinAt f (T : Set ℝ) t) (hne : (𝓝[(T : Set ℝ) ∩ X] t).NeBot)
    (hev : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ X] t, f s = 0) : f t = 0 :=
  tendsto_nhds_unique ((hc.mono inter_subset_left).tendsto)
    (tendsto_const_nhds.congr' (hev.mono fun _ hs ↦ hs.symm))

/-! ### The homogeneous case -/

/-- **Theorem 3.4** (uniqueness, homogeneous form). A solution of a regressive equation
`L₂ w = 0` with `w(t₀) = w^Δ(t₀) = 0` at `t₀ ∈ T^{κ²}` vanishes on `T^κ`. -/
theorem eq_zero_of_initial {p q w : ℝ → ℂ} (hp : T.IsRdContinuous p)
    (hq : T.IsRdContinuous q)
    (hreg : ∀ t ∈ T.kappa, 1 - (T.μ t : ℂ) * p t + (T.μ t : ℂ) ^ 2 * q t ≠ 0)
    (hw : IsSolution T p q 0 w) {t₀ : ℝ} (ht₀ : t₀ ∈ kappa2 T) (h₀ : w t₀ = 0)
    (h₁ : T.deltaDeriv w t₀ = 0) : ∀ t ∈ T.kappa, w t = 0 := by
  have ht₀T : t₀ ∈ T := ht₀.1.1
  let V : ℝ → ℂ × ℂ := fun s ↦ (w s, T.deltaDeriv w s)
  let V' : ℝ → ℂ × ℂ := fun s ↦ (T.deltaDeriv w s, T.deltaDeriv (T.deltaDeriv w) s)
  have hV0 : ∀ s, V s = 0 ↔ w s = 0 ∧ T.deltaDeriv w s = 0 := fun s ↦ by
    simp [V, Prod.ext_iff]
  have hDD : ∀ s ∈ kappa2 T,
      T.deltaDeriv (T.deltaDeriv w) s = -p s * T.deltaDeriv w s - q s * w s := by
    intro s hs
    have h := hw.2 s hs
    simp only [L2, Pi.zero_apply] at h
    linear_combination h
  have hderiv : ∀ s ∈ kappa2 T, T.HasDeltaDerivAt V (V' s) s := fun s hs ↦
    hasDeltaDerivAt_prodMk (hw.1.1 s hs.1).hasDeltaDerivAt (hw.1.2 s hs).hasDeltaDerivAt
  have hbound : ∀ s ∈ kappa2 T, ∀ C₁ C₂ : ℝ, ‖p s‖ ≤ C₁ → ‖q s‖ ≤ C₂ →
      ‖V' s‖ ≤ (1 + C₁ + C₂) * ‖V s‖ := by
    intro s hs C₁ C₂ hC₁ hC₂
    have hn1 : ‖w s‖ ≤ ‖V s‖ := by simp [V, Prod.norm_def]
    have hn2 : ‖T.deltaDeriv w s‖ ≤ ‖V s‖ := by simp [V, Prod.norm_def]
    have hVn : 0 ≤ ‖V s‖ := norm_nonneg _
    have hp0 : 0 ≤ ‖p s‖ := norm_nonneg _
    have hq0 : 0 ≤ ‖q s‖ := norm_nonneg _
    have hnorm : ‖V' s‖ = max ‖T.deltaDeriv w s‖ ‖T.deltaDeriv (T.deltaDeriv w) s‖ := by
      simp [V', Prod.norm_def]
    rw [hnorm, hDD s hs]
    refine max_le (by nlinarith) ?_
    calc ‖-p s * T.deltaDeriv w s - q s * w s‖
        ≤ ‖p s‖ * ‖T.deltaDeriv w s‖ + ‖q s‖ * ‖w s‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_neg, norm_mul]
      _ ≤ C₁ * ‖V s‖ + C₂ * ‖V s‖ := by
          gcongr
          · exact hp0.trans hC₁
          · exact hq0.trans hC₂
      _ ≤ (1 + C₁ + C₂) * ‖V s‖ := by nlinarith
  have hKbound : ∀ K : ℝ, 0 < K → ∀ a b : ℝ, b - a < 1 / (2 * K) → K * (b - a) < 1 := by
    intro K hK a b hab
    have h := mul_lt_mul_of_pos_left hab hK
    rw [show K * (1 / (2 * K)) = 1 / 2 by field_simp] at h
    linarith
  -- backward from `t₀`
  have hbwd : ∀ t ∈ T, t ≤ t₀ → w t = 0 ∧ T.deltaDeriv w t = 0 := by
    refine T.induction_left ht₀T ⟨h₀, h₁⟩ ?_ ?_ ?_
    · intro t htT htt₀ hls hS
      have hrT : T.ρ t ∈ T := T.rho_mem htT
      have hrt : T.ρ t < t := hls.rho_lt
      have hσr : T.σ (T.ρ t) = t := T.sigma_rho_of_isLeftScattered hls
      have hrk2 : T.ρ t ∈ kappa2 T := mem_kappa2_of_le hrT ht₀ (hrt.le.trans htt₀)
      have e1 := (hw.1.1 _ hrk2.1).hasDeltaDerivAt.apply_sigma hrT
      have e2 := (hw.1.2 _ hrk2).hasDeltaDerivAt.apply_sigma hrT
      rw [hσr, hS.1] at e1
      rw [hσr, hS.2, hDD _ hrk2] at e2
      simp only [Complex.real_smul] at e1 e2
      have hd := hreg _ hrk2.1
      have h2 : T.deltaDeriv w (T.ρ t) *
          (1 - (T.μ (T.ρ t) : ℂ) * p (T.ρ t) + (T.μ (T.ρ t) : ℂ) ^ 2 * q (T.ρ t)) = 0 := by
        linear_combination -e2 - (T.μ (T.ρ t) : ℂ) * q (T.ρ t) * e1
      have hDr : T.deltaDeriv w (T.ρ t) = 0 := (mul_eq_zero.mp h2).resolve_right hd
      rw [hDr] at e1
      exact ⟨by linear_combination -e1, hDr⟩
    · intro t htT htt₀ hld hS
      obtain ⟨lp, hlp⟩ := hp.exists_left_limit t hld
      obtain ⟨lq, hlq⟩ := hq.exists_left_limit t hld
      have hev : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Iio t] t, ‖p s‖ < ‖lp‖ + 1 ∧ ‖q s‖ < ‖lq‖ + 1 :=
        (hlp.norm.eventually (gt_mem_nhds (lt_add_one _))).and
          (hlq.norm.eventually (gt_mem_nhds (lt_add_one _)))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      set C₁ := max (‖lp‖ + 1) ‖p t‖ with hC₁
      set C₂ := max (‖lq‖ + 1) ‖q t‖ with hC₂
      have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (le_max_right _ _)
      have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (le_max_right _ _)
      set K := 1 + C₁ + C₂ with hK
      have hKpos : 0 < K := by positivity
      refine ⟨min δ (1 / (2 * K)), by positivity, fun s hsT hts hst ↦ ?_⟩
      have hd1 := min_le_left δ (1 / (2 * K))
      have hd2 := min_le_right δ (1 / (2 * K))
      have hVs : V s = 0 := by
        refine eq_zero_of_local_bwd (V' := V') (K := K) hsT htT hst.le hKpos.le
          (hKbound K hKpos s t (by linarith)) ?_ ((hV0 t).mpr hS)
        intro r hrT hsr hrt
        have hrk2 := mem_kappa2_of_le hrT ht₀ (hrt.trans htt₀)
        refine ⟨hderiv r hrk2, hbound r hrk2 C₁ C₂ ?_ ?_⟩ <;>
        · by_cases h : r < t
          · have hd : dist r t < δ := by
              rw [Real.dist_eq, abs_lt]; constructor <;> linarith
            have hb := hball hd ⟨hrT, h⟩
            first
              | exact hb.1.le.trans (le_max_left _ _)
              | exact hb.2.le.trans (le_max_left _ _)
          · have : r = t := le_antisymm hrt (not_lt.mp h)
            rw [this]
            exact le_max_right _ _
      exact (hV0 s).mp hVs
    · intro t htT htt₀ hrd hS
      have htk2 := mem_kappa2_of_le htT ht₀ htt₀.le
      have hne := (T.isRightDense_iff_nhdsWithin_Ioi_neBot htT).mp hrd
      have hev : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi t] t, w s = 0 ∧ T.deltaDeriv w s = 0 := by
        filter_upwards [(eventually_lt_nhds htt₀).filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with s hs hsmem
        exact hS s hsmem.1 hsmem.2 hs.le
      exact ⟨eq_zero_of_eventually ((hw.1.1 t htk2.1).hasDeltaDerivAt.continuousWithinAt htT)
          hne (hev.mono fun _ h ↦ h.1),
        eq_zero_of_eventually ((hw.1.2 t htk2).hasDeltaDerivAt.continuousWithinAt htT)
          hne (hev.mono fun _ h ↦ h.2)⟩
  -- forward from `t₀`
  have hfwd : ∀ t ∈ T, t₀ ≤ t →
      (t ∈ T.kappa → w t = 0 ∧ (t ∈ kappa2 T → T.deltaDeriv w t = 0)) := by
    refine T.induction_filter ht₀T (fun _ ↦ ⟨h₀, fun _ ↦ h₁⟩) ?_ ?_ ?_
    · intro t htT ht₀t hrs hS hσk
      by_cases htk2 : t ∈ kappa2 T
      · obtain ⟨hwt, hdt⟩ := hS htk2.1
        have hdt := hdt htk2
        have e1 := (hw.1.1 t htk2.1).hasDeltaDerivAt.apply_sigma htT
        have e2 := (hw.1.2 t htk2).hasDeltaDerivAt.apply_sigma htT
        rw [hDD t htk2, hwt, hdt] at e2
        rw [hwt, hdt] at e1
        exact ⟨by simpa using e1, fun _ ↦ by simpa using e2⟩
      · exact absurd ⟨T.mem_kappa_of_isRightScattered hrs, hσk⟩ htk2
    · intro t htT ht₀t hrd hS
      have htk : t ∈ T.kappa := T.mem_kappa_of_isRightDense hrd
      have htk2 : t ∈ kappa2 T := ⟨htk, by rw [hrd.sigma_eq]; exact htk⟩
      have hVt : V t = 0 := (hV0 t).mpr ⟨(hS htk).1, (hS htk).2 htk2⟩
      have hpc := hp.continuousWithinAt_of_sigma_eq t htT hrd.sigma_eq
      have hqc := hq.continuousWithinAt_of_sigma_eq t htT hrd.sigma_eq
      have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t,
          s ∈ kappa2 T ∧ ‖p s‖ < ‖p t‖ + 1 ∧ ‖q s‖ < ‖q t‖ + 1 :=
        (eventually_mem_kappa2 htk2).and
          ((hpc.norm.eventually (gt_mem_nhds (lt_add_one _))).and
            (hqc.norm.eventually (gt_mem_nhds (lt_add_one _))))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      set K := 1 + (‖p t‖ + 1) + (‖q t‖ + 1) with hK
      have hKpos : 0 < K := by positivity
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨min δ (1 / (2 * K)), by positivity, fun s hs hsmem ↦ ?_⟩
      have hd1 := min_le_left δ (1 / (2 * K))
      have hd2 := min_le_right δ (1 / (2 * K))
      rw [Real.dist_eq, abs_lt] at hs
      have hVs : V s = 0 := by
        refine eq_zero_of_local_fwd (V' := V') (K := K) htT hsmem.1 hsmem.2.le hKpos.le
          (hKbound K hKpos t s (by linarith)) ?_ hVt
        intro r hrT htr hrs
        have hd : dist r t < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        obtain ⟨hk2, hpr, hqr⟩ := hball hd hrT
        exact ⟨hderiv r hk2, hbound r hk2 _ _ hpr.le hqr.le⟩
      intro _
      have h := (hV0 s).mp hVs
      exact ⟨h.1, fun _ ↦ h.2⟩
    · intro t htT ht₀t hld hS htk
      have hne := (T.isLeftDense_iff_nhdsWithin_Iio_neBot htT).mp hld
      have hgt : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Iio t] t, t₀ < s :=
        (eventually_gt_nhds ht₀t).filter_mono nhdsWithin_le_nhds
      have hw0 : w t = 0 := by
        refine eq_zero_of_eventually ((hw.1.1 t htk).hasDeltaDerivAt.continuousWithinAt htT)
          hne ?_
        filter_upwards [hgt, self_mem_nhdsWithin] with s hs hsmem
        exact (hS s hsmem.1 hs.le hsmem.2 (T.mem_kappa_of_lt hsmem.1 htT hsmem.2)).1
      refine ⟨hw0, fun htk2 ↦ ?_⟩
      refine eq_zero_of_eventually ((hw.1.2 t htk2).hasDeltaDerivAt.continuousWithinAt htT)
        hne ?_
      filter_upwards [hgt, self_mem_nhdsWithin,
        (eventually_mem_kappa2 htk2).filter_mono (nhdsWithin_mono _ inter_subset_left)]
        with s hs hsmem hsk2
      exact (hS s hsmem.1 hs.le hsmem.2 hsk2.1).2 hsk2
  intro t htk
  rcases le_total t₀ t with h | h
  · exact (hfwd t htk.1 h htk).1
  · exact (hbwd t htk.1 h).1

/-- **Theorem 3.4** (uniqueness part). Two solutions of a regressive equation `L₂ y = f` with
the same initial data at `t₀ ∈ T^{κ²}` agree on `T^κ`. (The book takes `t₀ ∈ T^κ`; see
`FORMALIZATION_NOTES.md` for why `t₀ ∈ T^{κ²}` is needed with this definition of `T^{κ²}`.) -/
theorem IsSolution.eq_of_initial {p q f y z : ℝ → ℂ} (hreg : IsRegressiveEq T p q f)
    (hy : IsSolution T p q f y) (hz : IsSolution T p q f z) {t₀ : ℝ} (ht₀ : t₀ ∈ kappa2 T)
    (h₀ : y t₀ = z t₀) (h₁ : T.deltaDeriv y t₀ = T.deltaDeriv z t₀) :
    ∀ t ∈ T.kappa, y t = z t := by
  have hw : IsSolution T p q 0 (fun s ↦ 1 * y s + -1 * z s) := by
    refine ⟨hy.1.linear_comb hz.1 1 (-1), fun t ht ↦ ?_⟩
    rw [L2_linear_comb hy.1 hz.1 1 (-1) ht, hy.2 t ht, hz.2 t ht]
    simp
  have h := eq_zero_of_initial hreg.rdContinuous_p hreg.rdContinuous_q hreg.regressive hw ht₀
    (by simp [h₀]) (by rw [deltaDeriv_linear_comb hy.1 hz.1 1 (-1) ht₀.1, h₁]; ring)
  intro t ht
  have := h t ht
  linear_combination this

end BPCh3
