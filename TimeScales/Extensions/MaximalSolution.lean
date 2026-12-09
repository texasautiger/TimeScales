/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Extensions.Nonlinear

/-!
# Maximal solutions (Bohner & Peterson, §8.2)

Global theory for the initial value problem `x^Δ = f(t, x)`, `x(t₀) = x₀` (8.3).

* `TimeScale.Nonlinear.IsSolutionOn`: `x` solves the equation on an interval `J` if it is a
  solution on the time scale `[c, d] ∩ T` for every `[c, d] ⊆ J` with `c, d ∈ T`.
* `TimeScale.Nonlinear.IsSolution.glue` and `TimeScale.Nonlinear.IsSolution.restrict`: solutions
  on adjacent closed intervals glue, and restrict to closed subintervals.
* `TimeScale.Nonlinear.eq_of_isSolutionOn`: uniqueness on intervals (Theorem 8.20).
* `TimeScale.Nonlinear.IsMaximalSolution` (Definition 8.19),
  `TimeScale.Nonlinear.exists_isMaximalSolution` and `TimeScale.Nonlinear.IsMaximalSolution.unique`
  (Theorem 8.20): there is exactly one maximal solution.
* `TimeScale.Nonlinear.IsMaximalSolution.isOpen`, `.sigma_mem`, `.rho_mem` (Theorem 8.20): the
  maximal interval is open in `T` and contains `σ(t)` and `ρ(t)` with every `t`.
* `TimeScale.Nonlinear.IsMaximalSolution.forward_window` (Corollary 8.22) and
  `TimeScale.Nonlinear.IsMaximalSolution.backward_window` (its backward half, with a hypothesis
  on the backward jumps).
* `TimeScale.Nonlinear.IsMaximalSolution.forall_mem` (Theorem 8.24): under linear growth every
  solution exists on all of `T`; `forall_ge_mem` and `forall_le_mem` (Exercise 8.25) are the
  two halves.

The hypotheses of Theorem 8.20 are `IsLocallyRdContinuousFn` (rd-continuity of `t ↦ f(t, x(t))`
on every `[c, d] ∩ T`), `IsLocallyBoundedFn`, `IsLocallyLipschitzFn` and `IsRegressiveFn`. The
book asks rd-continuity on `T` only. On `[c, d] ∩ T` the right endpoint `d` is right-dense, so
rd-continuity there asks left continuity at `d`, which a function rd-continuous on `T` need not
have at a left-dense, right-scattered `d`. Without it, a solution on `T` restricted to `[c, d]`
need not solve the equation at `d`. Continuous `f` satisfy the hypothesis
(`isLocallyRdContinuousFn_of_continuousOn`).

Existence of the maximal solution needs only the uniqueness hypotheses (Lipschitz and
regressive): the maximal interval is the union of the intervals carrying a solution. The local
existence of Theorem 8.16 is used to show that it is open.
-/

@[expose] public section

open Set Filter Topology Metric

namespace TimeScale.Nonlinear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {T : TimeScale} {f : ℝ → X → X} {x y : ℝ → X}

/-! ### Solutions on closed intervals -/

section Restrict

/-- A derivative condition transfers to a time scale that agrees with the first one near `t`
and has the same forward jump at `t`. -/
theorem hasDeltaDerivAt_of_subset {S₁ S₂ : TimeScale} {U : Set ℝ} {t : ℝ} {v : X}
    (h : S₁.HasDeltaDerivAt x v t) (hσ : S₁.σ t = S₂.σ t) (hU : U ∈ 𝓝 t)
    (hsub : (S₂ : Set ℝ) ∩ U ⊆ S₁) : S₂.HasDeltaDerivAt x v t := by
  intro ε hε
  have h1 := h ε hε
  rw [eventually_nhdsWithin_iff] at h1 ⊢
  filter_upwards [h1, hU] with s hs hsU hsS
  rw [← hσ]
  exact hs (hsub ⟨hsS, hsU⟩)

/-- At a point `t` with `σ(t) = t` that is isolated in `S`, every vector is a derivative. -/
theorem hasDeltaDerivAt_of_eventually_eq {S : TimeScale} {t : ℝ} {v : X} (hσ : S.σ t = t)
    (hev : ∀ᶠ s in 𝓝[(S : Set ℝ)] t, s = t) : S.HasDeltaDerivAt x v t := by
  intro ε hε
  filter_upwards [hev] with s hs
  simp [hs, hσ]

/-- A point of `S` outside `S^κ` is an isolated maximum. -/
theorem eventually_eq_of_not_mem_kappa {S : TimeScale} {t : ℝ} (ht : t ∈ S)
    (htk : t ∉ S.kappa) : S.σ t = t ∧ ∀ᶠ s in 𝓝[(S : Set ℝ)] t, s = t := by
  rw [S.mem_kappa_iff] at htk
  push Not at htk
  obtain ⟨hmax, hnld⟩ := htk ht
  have hnrd : ¬S.IsRightDense t := fun hrd ↦ by
    obtain ⟨s, hsS, hts⟩ := hrd.exists_gt
    exact not_lt_of_ge (hmax.2 hsS) hts
  refine ⟨S.sigma_eq_self_of_isGreatest hmax, ?_⟩
  filter_upwards [S.eventually_le_of_not_isRightDense ht hnrd,
    S.eventually_ge_of_not_isLeftDense ht hnld] with s hle hge
  exact le_antisymm hle hge

/-- A solution has the right derivative at every point of `S`, not only on `S^κ`. -/
theorem IsSolution.hasDeltaDerivAt {S : TimeScale} (hx : IsSolution S f x) {t : ℝ}
    (ht : t ∈ S) : S.HasDeltaDerivAt x (f t (x t)) t := by
  by_cases htk : t ∈ S.kappa
  · exact hx t htk
  · obtain ⟨hσ, hev⟩ := eventually_eq_of_not_mem_kappa ht htk
    exact hasDeltaDerivAt_of_eventually_eq hσ hev

theorem isSolution_of_forall {S : TimeScale}
    (h : ∀ t ∈ S, S.HasDeltaDerivAt x (f t (x t)) t) : IsSolution S f x :=
  fun t ht ↦ h t (S.kappa_subset ht)

theorem IsSolution.continuousOn {S : TimeScale} (hx : IsSolution S f x) :
    ContinuousOn x (S : Set ℝ) :=
  S.continuousOn_of_hasDeltaDerivAt hx

theorem IsSolution.congr {S : TimeScale} (hx : IsSolution S f x)
    (h : ∀ t ∈ S, x t = y t) : IsSolution S f y := fun t ht ↦ by
  rw [← h t (S.kappa_subset ht)]
  exact (hx t ht).congr (S.kappa_subset ht) h

/-- **Gluing**: solutions on `[c, m]` and `[m, d]` give a solution on `[c, d]`. -/
theorem IsSolution.glue {c m d : ℝ} (hc : c ∈ T) (hm : m ∈ T) (hd : d ∈ T) (hcm : c ≤ m)
    (hmd : m ≤ d) (h1 : IsSolution (T.restrictIcc hc hcm) f x)
    (h2 : IsSolution (T.restrictIcc hm hmd) f x) :
    IsSolution (T.restrictIcc hc (hcm.trans hmd)) f x := by
  set S := T.restrictIcc hc (hcm.trans hmd)
  set S₁ := T.restrictIcc hc hcm
  set S₂ := T.restrictIcc hm hmd
  refine isSolution_of_forall fun t ht ↦ ?_
  obtain ⟨htT, hct, htd⟩ := ht
  rcases lt_trichotomy t m with htm | rfl | hmt
  · have hσ : S₁.σ t = S.σ t := by
      rw [T.sigma_restrictIcc_eq hc hm hcm ⟨htT, hct, htm⟩,
        T.sigma_restrictIcc_eq hc hd _ ⟨htT, hct, htm.trans_le hmd⟩]
    exact hasDeltaDerivAt_of_subset (h1.hasDeltaDerivAt ⟨htT, hct, htm.le⟩) hσ
      (Iio_mem_nhds htm) fun s ⟨hs, hsm⟩ ↦ ⟨hs.1, hs.2.1, le_of_lt hsm⟩
  · rcases hmd.eq_or_lt with rfl | hmd'
    · have hσ : S₁.σ t = S.σ t :=
        (T.sigma_restrictIcc_right hc hm hcm).trans (T.sigma_restrictIcc_right hc hm _).symm
      exact hasDeltaDerivAt_of_subset (h1.hasDeltaDerivAt ⟨htT, hct, le_rfl⟩) hσ
        univ_mem fun s ⟨hs, _⟩ ↦ hs
    · have hσ₂ : S₂.σ t = T.σ t := T.sigma_restrictIcc_eq hm hd hmd ⟨htT, le_rfl, hmd'⟩
      have hσ : S.σ t = T.σ t := T.sigma_restrictIcc_eq hc hd _ ⟨htT, hct, hmd'⟩
      have hD₂ := h2.hasDeltaDerivAt ⟨htT, le_rfl, hmd⟩
      intro ε hε
      have hsplit : (S : Set ℝ) ⊆ (S₁ : Set ℝ) ∪ S₂ := fun s ⟨hs, hcs, hsd⟩ ↦ by
        rcases le_total s t with hst | hts
        · exact Or.inl ⟨hs, hcs, hst⟩
        · exact Or.inr ⟨hs, hts, hsd⟩
      refine Filter.Eventually.filter_mono (nhdsWithin_mono _ hsplit) ?_
      rw [nhdsWithin_union, eventually_sup]
      refine ⟨?_, by rw [hσ, ← hσ₂]; exact hD₂ ε hε⟩
      rw [hσ]
      rcases T.sigma_eq_self_or_isRightScattered htT with hσT | hrs
      · have hD₁ := h1.hasDeltaDerivAt ⟨htT, hct, le_rfl⟩ ε hε
        rw [T.sigma_restrictIcc_right hc htT hcm] at hD₁
        rw [hσT]; exact hD₁
      · set v := f t (x t)
        have hμ : 0 < T.μ t := hrs.mu_pos
        have hap : x (T.σ t) = x t + T.μ t • v := by
          have := hD₂.apply_sigma ⟨htT, le_rfl, hmd⟩
          rwa [hσ₂, show S₂.μ t = T.μ t by simp [μ, hσ₂]] at this
        have hcont := (h1.hasDeltaDerivAt ⟨htT, hct, le_rfl⟩).continuousWithinAt
          ⟨htT, hct, le_rfl⟩
        rw [Metric.continuousWithinAt_iff] at hcont
        obtain ⟨δ, hδ, hδx⟩ := hcont (ε * T.μ t / 2) (by positivity)
        have hδ' : 0 < min δ (ε * T.μ t / (2 * (‖v‖ + 1))) := by positivity
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds t hδ'] with s hsb hsS
        rw [mem_ball, Real.dist_eq] at hsb
        have hst : s ≤ t := hsS.2.2
        have h1 : ‖x t - x s‖ < ε * T.μ t / 2 := by
          rw [norm_sub_rev, ← dist_eq_norm]
          exact hδx hsS (by rw [Real.dist_eq]; exact hsb.trans_le (min_le_left _ _))
        have h2 : |t - s| * ‖v‖ ≤ ε * T.μ t / 2 := by
          have hb : |t - s| ≤ ε * T.μ t / (2 * (‖v‖ + 1)) := by
            rw [abs_sub_comm]; exact (hsb.trans_le (min_le_right _ _)).le
          calc |t - s| * ‖v‖ ≤ ε * T.μ t / (2 * (‖v‖ + 1)) * (‖v‖ + 1) :=
                mul_le_mul hb (by linarith) (norm_nonneg _) (by positivity)
            _ = ε * T.μ t / 2 := by field_simp
        have hid : x (T.σ t) - x s - (T.σ t - s) • v = (x t - x s) - (t - s) • v := by
          rw [hap, ← T.add_mu t, add_sub_assoc, show t + T.μ t - s = (t - s) + T.μ t by ring,
            add_smul]; abel
        rw [hid]
        calc ‖(x t - x s) - (t - s) • v‖ ≤ ‖x t - x s‖ + ‖(t - s) • v‖ := norm_sub_le _ _
          _ ≤ ε * T.μ t := by rw [norm_smul, Real.norm_eq_abs]; linarith
          _ ≤ ε * |T.σ t - s| := by
              rw [abs_of_nonneg (by linarith [T.add_mu t])]
              exact mul_le_mul_of_nonneg_left (by linarith [T.add_mu t]) hε.le
  · have hσ : S₂.σ t = S.σ t := by
      rcases htd.eq_or_lt with rfl | htd'
      · rw [T.sigma_restrictIcc_right hm htT hmd, T.sigma_restrictIcc_right hc htT _]
      · rw [T.sigma_restrictIcc_eq hm hd hmd ⟨htT, hmt.le, htd'⟩,
          T.sigma_restrictIcc_eq hc hd _ ⟨htT, hct, htd'⟩]
    exact hasDeltaDerivAt_of_subset (h2.hasDeltaDerivAt ⟨htT, hmt.le, htd⟩) hσ
      (Ioi_mem_nhds hmt) fun s ⟨hs, hsm⟩ ↦ ⟨hs.1, le_of_lt hsm, hs.2.2⟩

/-- One step forward: at a right-scattered point, `x(σ(t)) = x(t) + μ(t) f(t, x(t))` makes `x`
a solution on `[t, σ(t)]`. -/
theorem isSolution_step {t : ℝ} (hrs : T.IsRightScattered t)
    (hx : x (T.σ t) = x t + T.μ t • f t (x t)) :
    IsSolution (T.restrictIcc hrs.mem (T.le_sigma t)) f x := by
  set S := T.restrictIcc hrs.mem (T.le_sigma t)
  have hσt : S.σ t = T.σ t :=
    T.sigma_restrictIcc_eq hrs.mem (T.sigma_mem hrs.mem) _ ⟨hrs.mem, le_rfl, hrs.lt_sigma⟩
  have hpts : ∀ s ∈ S, s = t ∨ s = T.σ t := fun s ⟨hs, hts, hsσ⟩ ↦ by
    rcases hts.eq_or_lt with rfl | hts'
    · exact Or.inl rfl
    rcases hsσ.eq_or_lt with h | h
    · exact Or.inr h
    · exact absurd hs (T.not_mem_of_lt_of_lt_sigma hts' h)
  refine isSolution_of_forall fun s hs ↦ ?_
  rcases hpts s hs with rfl | rfl
  · have hev : ∀ᶠ r in 𝓝[(S : Set ℝ)] s, r = s := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds hrs.lt_sigma] with r hr hrS
      rcases hpts r hrS with h | h
      · exact h
      · exact absurd h hr.ne
    have hrsS : S.IsRightScattered s := ⟨hs, hσt ▸ hrs.lt_sigma⟩
    rw [S.hasDeltaDerivAt_iff_of_isRightScattered hrsS]
    refine ⟨tendsto_const_nhds.congr' (hev.mono fun r hr ↦ by rw [hr]), ?_⟩
    have hμ : S.μ s = T.μ s := by simp [μ, hσt]
    rw [hσt, hμ, hx, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrs.mu_pos.ne', one_smul]
  · have hev : ∀ᶠ r in 𝓝[(S : Set ℝ)] (T.σ t), r = T.σ t := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds hrs.lt_sigma] with r hr hrS
      rcases hpts r hrS with h | h
      · exact absurd h (ne_of_gt hr)
      · exact h
    exact hasDeltaDerivAt_of_eventually_eq
      (T.sigma_restrictIcc_right hrs.mem (T.sigma_mem hrs.mem) _) hev

theorem hasDeltaDerivAt_smul_const (S : TimeScale) (w : X) (t : ℝ) :
    S.HasDeltaDerivAt (fun r : ℝ ↦ r • w) w t := by
  intro ε hε
  refine Eventually.of_forall fun s ↦ ?_
  rw [← sub_smul, sub_self, norm_zero]
  positivity

/-- The rd-continuity hypothesis used for maximal solutions: `t ↦ f(t, x(t))` is rd-continuous
on every closed interval `[c, d] ∩ T` for every `x` continuous there. This is Definition 8.14 (i)
applied to the time scales `[c, d] ∩ T`; it holds for instance when `f` is continuous
(`isLocallyRdContinuousFn_of_continuousOn`). -/
def IsLocallyRdContinuousFn (T : TimeScale) (f : ℝ → X → X) : Prop :=
  ∀ c d (hc : c ∈ T) (hcd : c ≤ d) (x : ℝ → X), ContinuousOn x (T.restrictIcc hc hcd) →
    (T.restrictIcc hc hcd).IsRdContinuous fun t ↦ f t (x t)

omit [NormedSpace ℝ X] in
theorem isLocallyRdContinuousFn_of_continuousOn
    (hf : ContinuousOn (Function.uncurry f) ((T : Set ℝ) ×ˢ univ)) :
    IsLocallyRdContinuousFn T f := fun _ _ _ _ _ hx ↦
  TimeScale.IsRdContinuous.of_continuousOn <|
    hf.comp (continuousOn_id.prodMk hx) fun _ ht ↦ ⟨ht.1, mem_univ _⟩

/-- **Restriction**: a solution on `[c, d]` is a solution on every `[c', d'] ⊆ [c, d]`. At a
right-scattered, left-dense right endpoint `d' < d` this needs the left continuity of
`t ↦ f(t, x(t))` at `d'`, which is where `IsLocallyRdContinuousFn` is used. -/
theorem IsSolution.restrict (hH : IsLocallyRdContinuousFn T f) {c d c' d' : ℝ} (hc : c ∈ T)
    (hd : d ∈ T) (hc' : c' ∈ T) (hd' : d' ∈ T) (hcd : c ≤ d) (hcd' : c' ≤ d') (h1 : c ≤ c')
    (h2 : d' ≤ d) (hx : IsSolution (T.restrictIcc hc hcd) f x) :
    IsSolution (T.restrictIcc hc' hcd') f x := by
  set S := T.restrictIcc hc hcd
  set S' := T.restrictIcc hc' hcd'
  have hsub : ∀ s ∈ (S' : Set ℝ) ∩ univ, s ∈ (S : Set ℝ) :=
    fun s ⟨⟨hs, hcs, hsd⟩, _⟩ ↦ ⟨hs, h1.trans hcs, hsd.trans h2⟩
  have hint : ∀ t ∈ S', t < d' → S'.HasDeltaDerivAt x (f t (x t)) t := by
    intro t ⟨htT, hct, htd⟩ htd'
    have hσ : S.σ t = S'.σ t := by
      rw [T.sigma_restrictIcc_eq hc hd hcd ⟨htT, h1.trans hct, htd'.trans_le h2⟩,
        T.sigma_restrictIcc_eq hc' hd' hcd' ⟨htT, hct, htd'⟩]
    exact hasDeltaDerivAt_of_subset (hx.hasDeltaDerivAt ⟨htT, h1.trans hct, htd.trans h2⟩) hσ
      univ_mem hsub
  refine isSolution_of_forall fun t ht ↦ ?_
  rcases ht.2.2.lt_or_eq with htd' | rfl
  · exact hint t ht htd'
  have hσ' : S'.σ t = t := T.sigma_restrictIcc_right hc' ht.1 hcd'
  have htS : t ∈ S := hsub t ⟨ht, mem_univ _⟩
  rcases h2.eq_or_lt with rfl | hdd
  · have hσ : S.σ t = S'.σ t := by rw [hσ', T.sigma_restrictIcc_right hc ht.1 hcd]
    exact hasDeltaDerivAt_of_subset (hx.hasDeltaDerivAt htS) hσ univ_mem hsub
  have hσS : S.σ t = T.σ t := T.sigma_restrictIcc_eq hc hd hcd ⟨ht.1, htS.2.1, hdd⟩
  rcases T.sigma_eq_self_or_isRightScattered ht.1 with hσT | _
  · exact hasDeltaDerivAt_of_subset (hx.hasDeltaDerivAt htS) (by rw [hσS, hσT, hσ'])
      univ_mem hsub
  -- right-scattered right endpoint: the left derivative is `f(t, x(t))` by left continuity
  set g : ℝ → X := fun s ↦ f s (x s)
  have hxc : ContinuousOn x (S' : Set ℝ) := hx.continuousOn.mono fun s hs ↦ hsub s ⟨hs, trivial⟩
  have hgc : ContinuousWithinAt g S' t :=
    (hH c' t hc' hcd' x hxc).continuousWithinAt_of_sigma_eq t ht hσ'
  intro ε hε
  rw [Metric.continuousWithinAt_iff] at hgc
  obtain ⟨δ, hδ, hδg⟩ := hgc ε hε
  rw [hσ', eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hsb hsS
  rw [mem_ball, Real.dist_eq] at hsb
  have hst : s ≤ t := hsS.2.2
  have hmvi := S'.norm_sub_le_of_hasDeltaDerivAt (f := fun r ↦ x r - r • g t) (M := ε) hsS ht hst
    (fun r hr hsr hrt ↦ ⟨g r - g t, (hint r hr hrt).sub (hasDeltaDerivAt_smul_const S' (g t) r),
      by
        rw [← dist_eq_norm]
        refine (hδg hr ?_).le
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hrt)]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at hsb
        linarith⟩)
    (fun _ ↦ (hxc t ht).sub (continuousWithinAt_id.smul continuousWithinAt_const))
  have hid : (x t - t • g t) - (x s - s • g t) = x t - x s - (t - s) • g t := by
    rw [sub_smul]; abel
  rw [hid] at hmvi
  rwa [abs_of_nonneg (sub_nonneg.mpr hst)]

end Restrict

/-! ### Solutions on intervals -/

section Intervals

/-- `x` solves `x^Δ = f(t, x)` on the interval `J`: it is a solution on the time scale
`[c, d] ∩ T` for every closed interval `[c, d] ⊆ J` with `c, d ∈ T`. -/
def IsSolutionOn (T : TimeScale) (f : ℝ → X → X) (J : Set ℝ) (x : ℝ → X) : Prop :=
  ∀ c d (hc : c ∈ T) (_ : d ∈ T) (hcd : c ≤ d), Icc c d ⊆ J →
    IsSolution (T.restrictIcc hc hcd) f x

theorem IsSolutionOn.mono {J J' : Set ℝ} (hx : IsSolutionOn T f J x) (h : J' ⊆ J) :
    IsSolutionOn T f J' x := fun c d hc hd hcd hsub ↦ hx c d hc hd hcd (hsub.trans h)

theorem IsSolutionOn.congr {J : Set ℝ} (hx : IsSolutionOn T f J x)
    (h : ∀ t ∈ T, t ∈ J → x t = y t) : IsSolutionOn T f J y :=
  fun c d hc hd hcd hsub ↦ (hx c d hc hd hcd hsub).congr fun t ht ↦
    h t ht.1 (hsub ⟨ht.2.1, ht.2.2⟩)

theorem isSolutionOn_Icc (hH : IsLocallyRdContinuousFn T f) {c d : ℝ} (hc : c ∈ T)
    (hd : d ∈ T) (hcd : c ≤ d) (hx : IsSolution (T.restrictIcc hc hcd) f x) :
    IsSolutionOn T f (Icc c d) x := fun _ _ hc' hd' hcd' hsub ↦
  hx.restrict hH hc hd hc' hd' hcd hcd' (hsub ⟨le_rfl, hcd'⟩).1 (hsub ⟨hcd', le_rfl⟩).2

/-- Solutions on two intervals that share a point of `T` combine to a solution on the union. -/
theorem IsSolutionOn.union {J₁ J₂ : Set ℝ} (hJ₁ : J₁.OrdConnected) (hJ₂ : J₂.OrdConnected)
    {r : ℝ} (hr : r ∈ T) (hr₁ : r ∈ J₁) (hr₂ : r ∈ J₂) (h₁ : IsSolutionOn T f J₁ x)
    (h₂ : IsSolutionOn T f J₂ x) : IsSolutionOn T f (J₁ ∪ J₂) x := by
  have key : ∀ u ∈ J₁ ∪ J₂, ∀ a b (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b),
      Icc a b ⊆ uIcc u r → IsSolution (T.restrictIcc ha hab) f x := by
    rintro u (hu | hu) a b ha hb hab hsub
    · exact h₁ a b ha hb hab (hsub.trans (hJ₁.uIcc_subset hu hr₁))
    · exact h₂ a b ha hb hab (hsub.trans (hJ₂.uIcc_subset hu hr₂))
  intro c d hc hd hcd hsub
  have hcJ := hsub ⟨le_rfl, hcd⟩
  have hdJ := hsub ⟨hcd, le_rfl⟩
  by_cases hrc : r < c
  · exact key d hdJ c d hc hd hcd ((Icc_subset_Icc_left hrc.le).trans Icc_subset_uIcc')
  by_cases hdr : d < r
  · exact key c hcJ c d hc hd hcd ((Icc_subset_Icc_right hdr.le).trans Icc_subset_uIcc)
  push Not at hrc hdr
  exact IsSolution.glue hc hr hd hrc hdr (key c hcJ c r hc hr hrc Icc_subset_uIcc)
    (key d hdJ r d hr hd hdr Icc_subset_uIcc')

omit [NormedSpace ℝ X] in
theorem IsLocallyLipschitzFn.restrictIcc (hL : IsLocallyLipschitzFn T f) {c d : ℝ} (hc : c ∈ T)
    (hcd : c ≤ d) : IsLocallyLipschitzFn (T.restrictIcc hc hcd) f := fun t ht z ↦ by
  obtain ⟨a, ha, b, hb, L, hL0, h⟩ := hL t ht.1 z
  exact ⟨a, ha, b, hb, L, hL0, fun s hs ↦ h s hs.1⟩

theorem IsRegressiveFn.restrictIcc (hreg : IsRegressiveFn T f) {c d : ℝ} (hc : c ∈ T)
    (hd : d ∈ T) (hcd : c ≤ d) : IsRegressiveFn (T.restrictIcc hc hcd) f := by
  intro t ht
  obtain ⟨htT, hct, htd⟩ := (T.restrictIcc hc hcd).kappa_subset ht
  rcases htd.lt_or_eq with htd' | rfl
  · unfold IsRegressiveFnAt
    rw [T.mu_restrictIcc_eq hc hd hcd ⟨htT, hct, htd'⟩]
    exact hreg t (T.mem_kappa_of_lt htT hd htd')
  · unfold IsRegressiveFnAt
    rw [T.mu_restrictIcc_right hc htT hcd]
    simp only [zero_smul, add_zero]
    exact Function.bijective_id

/-- **Uniqueness** (Theorem 8.20): solutions on two intervals that agree at a common point of
`T` agree on the intersection. -/
theorem eq_of_isSolutionOn (hL : IsLocallyLipschitzFn T f) (hreg : IsRegressiveFn T f)
    {J₁ J₂ : Set ℝ} (hJ₁ : J₁.OrdConnected) (hJ₂ : J₂.OrdConnected) {r : ℝ} (hr : r ∈ T)
    (hr₁ : r ∈ J₁) (hr₂ : r ∈ J₂) (hx : IsSolutionOn T f J₁ x) (hy : IsSolutionOn T f J₂ y)
    (h0 : x r = y r) {t : ℝ} (ht : t ∈ T) (ht₁ : t ∈ J₁) (ht₂ : t ∈ J₂) : x t = y t := by
  rcases le_total r t with hrt | htr
  · exact eqOn_of_isSolution (hL.restrictIcc hr hrt) (hreg.restrictIcc hr ht hrt)
      (hx r t hr ht hrt (hJ₁.out hr₁ ht₁)) (hy r t hr ht hrt (hJ₂.out hr₂ ht₂))
      ⟨hr, le_rfl, hrt⟩ h0 t ⟨ht, hrt, le_rfl⟩
  · exact eqOn_of_isSolution (hL.restrictIcc ht htr) (hreg.restrictIcc ht hr htr)
      (hx t r ht hr htr (hJ₁.out ht₁ hr₁)) (hy t r ht hr htr (hJ₂.out ht₂ hr₂))
      ⟨hr, htr, le_rfl⟩ h0 t ⟨ht, le_rfl, htr⟩

end Intervals

/-! ### Local existence on both sides of a point -/

section Existence

variable [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- The local boundedness condition of **Theorem 8.20**: every `(t, z) ∈ T × X` has a
neighborhood `I_a(t) × U_b(z)` on which `f` is bounded. -/
def IsLocallyBoundedFn (T : TimeScale) (f : ℝ → X → X) : Prop :=
  ∀ t ∈ T, ∀ z : X, ∃ a > 0, ∃ b > 0, ∃ M, ∀ s ∈ T, |s - t| < a → ∀ u ∈ ball z b, ‖f s u‖ ≤ M

omit [NormedSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] in
/-- A window `[t - α, t + α] × U_b(z)` as in Theorem 8.16, with `αM < b` and `αL < 1`. -/
theorem exists_window (hB : IsLocallyBoundedFn T f) (hL : IsLocallyLipschitzFn T f) {t : ℝ}
    (ht : t ∈ T) (z : X) :
    ∃ α > 0, ∃ b > 0, ∃ M ≥ 0, ∃ L ≥ 0, α * M < b ∧ α * L < 1 ∧ ∀ s ∈ T, |s - t| ≤ α →
      (∀ u ∈ ball z b, ‖f s u‖ ≤ M) ∧ ∀ u ∈ ball z b, ∀ v ∈ ball z b,
        ‖f s u - f s v‖ ≤ L * ‖u - v‖ := by
  obtain ⟨a₁, ha₁, b₁, hb₁, M, hM⟩ := hB t ht z
  obtain ⟨a₂, ha₂, b₂, hb₂, L, hL0, hLip⟩ := hL t ht z
  set b := min b₁ b₂
  set M₀ := max M 0
  have hb : 0 < b := lt_min hb₁ hb₂
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  set α := min (min a₁ a₂ / 2) (min (b / (2 * (M₀ + 1))) (1 / (2 * (L + 1))))
  have hα : 0 < α := by positivity
  have hα1 : α ≤ min a₁ a₂ / 2 := min_le_left _ _
  have hα2 : α ≤ b / (2 * (M₀ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hα3 : α ≤ 1 / (2 * (L + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have ha : α < min a₁ a₂ := by linarith [lt_min ha₁ ha₂]
  refine ⟨α, hα, b, hb, M₀, hM₀, L, hL0, ?_, ?_, fun s hs hst ↦ ⟨fun u hu ↦ ?_, ?_⟩⟩
  · calc α * M₀ ≤ b / (2 * (M₀ + 1)) * M₀ := mul_le_mul_of_nonneg_right hα2 hM₀
      _ < b := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  · calc α * L ≤ 1 / (2 * (L + 1)) * L := mul_le_mul_of_nonneg_right hα3 hL0
      _ < 1 := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  · exact (hM s hs (by linarith [min_le_left a₁ a₂]) u
      (ball_subset_ball (min_le_left _ _) hu)).trans
      (le_max_left _ _)
  · intro u hu v hv
    exact hLip s hs (by linarith [min_le_right a₁ a₂]) u (ball_subset_ball (min_le_right _ _) hu)
      v (ball_subset_ball (min_le_right _ _) hv)

/-- Local existence to the right of a right-dense point (Theorem 8.16). -/
theorem exists_solution_right (hH : IsLocallyRdContinuousFn T f) (hB : IsLocallyBoundedFn T f)
    (hL : IsLocallyLipschitzFn T f) {t : ℝ} (ht : T.IsRightDense t) (z : X) :
    ∃ d, ∃ (_ : d ∈ T) (htd : t < d), ∃ y : ℝ → X,
      IsSolution (T.restrictIcc ht.mem htd.le) f y ∧ y t = z := by
  obtain ⟨α, hα, b, hb, M, hM0, L, hL0, hαM, hαL, hloc⟩ := exists_window hB hL ht.mem z
  obtain ⟨d, hd, htd, hdα⟩ := (T.isRightDense_iff ht.mem).mp ht α hα
  have hS : ∀ s ∈ T.restrictIcc ht.mem htd.le, |s - t| ≤ α := fun s hs ↦ by
    rw [abs_of_nonneg (by linarith [hs.2.1])]; linarith [hs.2.2]
  obtain ⟨Q, ⟨hQ, hQ0, -⟩, -⟩ := exists_unique_solution (S := T.restrictIcc ht.mem htd.le)
    (x₀ := z) ⟨ht.mem, le_rfl, htd.le⟩ hS (fun x hx _ ↦ hH t d ht.mem htd.le x hx)
    (fun s hs ↦ (hloc s hs.1 (hS s hs)).1) (fun s hs ↦ (hloc s hs.1 (hS s hs)).2) hM0 hL0 hαM hαL
  exact ⟨d, hd, htd, Q, hQ, hQ0⟩

/-- Local existence to the left of a left-dense point (Theorem 8.16). -/
theorem exists_solution_left (hH : IsLocallyRdContinuousFn T f) (hB : IsLocallyBoundedFn T f)
    (hL : IsLocallyLipschitzFn T f) {t : ℝ} (ht : T.IsLeftDense t) (z : X) :
    ∃ c, ∃ (hc : c ∈ T) (hct : c < t), ∃ y : ℝ → X,
      IsSolution (T.restrictIcc hc hct.le) f y ∧ y t = z := by
  obtain ⟨α, hα, b, hb, M, hM0, L, hL0, hαM, hαL, hloc⟩ := exists_window hB hL ht.mem z
  obtain ⟨c, hc, hcα, hct⟩ := (T.isLeftDense_iff ht.mem).mp ht α hα
  have hS : ∀ s ∈ T.restrictIcc hc hct.le, |s - t| ≤ α := fun s hs ↦ by
    rw [abs_of_nonpos (by linarith [hs.2.2])]; linarith [hs.2.1]
  obtain ⟨Q, ⟨hQ, hQ0, -⟩, -⟩ := exists_unique_solution (S := T.restrictIcc hc hct.le)
    (x₀ := z) ⟨ht.mem, hct.le, le_rfl⟩ hS (fun x hx _ ↦ hH c t hc hct.le x hx)
    (fun s hs ↦ (hloc s hs.1 (hS s hs)).1) (fun s hs ↦ (hloc s hs.1 (hS s hs)).2) hM0 hL0 hαM hαL
  exact ⟨c, hc, hct, Q, hQ, hQ0⟩

end Existence

/-! ### Maximal solutions -/

section Maximal

/-- **Definition 8.19**: `x : I → X` is the *maximal solution* of `x^Δ = f(t, x)`, `x(t₀) = x₀`,
with maximal interval of existence `I`, if every solution `y` on an interval `J ∋ t₀` satisfies
`J ∩ T ⊆ I` and `y = x` on `J ∩ T`. -/
def IsMaximalSolution (T : TimeScale) (f : ℝ → X → X) (t₀ : ℝ) (x₀ : X) (I : Set ℝ)
    (x : ℝ → X) : Prop :=
  I.OrdConnected ∧ t₀ ∈ I ∧ IsSolutionOn T f I x ∧ x t₀ = x₀ ∧
    ∀ (J : Set ℝ) (y : ℝ → X), J.OrdConnected → t₀ ∈ J → IsSolutionOn T f J y → y t₀ = x₀ →
      ∀ t ∈ T, t ∈ J → t ∈ I ∧ y t = x t

omit [NormedSpace ℝ X] in
theorem ordConnected_union_of_mem {J₁ J₂ : Set ℝ} (hJ₁ : J₁.OrdConnected)
    (hJ₂ : J₂.OrdConnected) {r : ℝ} (hr₁ : r ∈ J₁) (hr₂ : r ∈ J₂) : (J₁ ∪ J₂).OrdConnected := by
  have key : ∀ a ∈ J₁ ∪ J₂, uIcc a r ⊆ J₁ ∪ J₂ := by
    rintro a (ha | ha)
    · exact (hJ₁.uIcc_subset ha hr₁).trans subset_union_left
    · exact (hJ₂.uIcc_subset ha hr₂).trans subset_union_right
  refine ⟨fun a ha b hb u hu ↦ ?_⟩
  rcases le_total u r with h | h
  · exact key a ha (Icc_subset_uIcc ⟨hu.1, h⟩)
  · exact key b hb (Icc_subset_uIcc' ⟨h, hu.2⟩)

theorem isSolutionOn_singleton (t₀ : ℝ) (x : ℝ → X) : IsSolutionOn T f {t₀} x := by
  intro c d hc hd hcd hsub
  have hc' : c = t₀ := hsub ⟨le_rfl, hcd⟩
  have hd' : d = t₀ := hsub ⟨hcd, le_rfl⟩
  refine isSolution_of_forall fun s ⟨_, hcs, hsd⟩ ↦ ?_
  have hsd' : s = d := le_antisymm hsd (by rw [hd', ← hc']; exact hcs)
  subst hsd'
  refine hasDeltaDerivAt_of_eventually_eq (T.sigma_restrictIcc_right hc hd hcd) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact le_antisymm hr.2.2 (by rw [hd', ← hc']; exact hr.2.1)

/-- Uniqueness of the maximal solution. -/
theorem IsMaximalSolution.unique {t₀ : ℝ} {x₀ : X} {I I' : Set ℝ}
    {x' : ℝ → X} (h : IsMaximalSolution T f t₀ x₀ I x) (h' : IsMaximalSolution T f t₀ x₀ I' x') :
    ∀ t ∈ T, (t ∈ I ↔ t ∈ I') ∧ (t ∈ I → x t = x' t) := fun t ht ↦
  ⟨⟨fun hI ↦ (h'.2.2.2.2 I x h.1 h.2.1 h.2.2.1 h.2.2.2.1 t ht hI).1,
    fun hI ↦ (h.2.2.2.2 I' x' h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 t ht hI).1⟩,
    fun hI ↦ (h'.2.2.2.2 I x h.1 h.2.1 h.2.2.1 h.2.2.2.1 t ht hI).2⟩

variable (hL : IsLocallyLipschitzFn T f) (hreg : IsRegressiveFn T f)
include hL hreg

/-- **Theorem 8.20 (existence of the maximal solution)**: under the uniqueness hypotheses
(local Lipschitz condition and regressivity), the solutions through `(t₀, x₀)` on intervals
combine into a maximal solution. -/
theorem exists_isMaximalSolution {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (x₀ : X) : ∃ I x, IsMaximalSolution T f t₀ x₀ I x := by
  let Good : Set ℝ → (ℝ → X) → Prop := fun J y ↦
    J.OrdConnected ∧ t₀ ∈ J ∧ IsSolutionOn T f J y ∧ y t₀ = x₀
  let I : Set ℝ := {t | ∃ J y, Good J y ∧ t ∈ J}
  let x : ℝ → X := fun t ↦
    open scoped Classical in if h : ∃ J y, Good J y ∧ t ∈ J then h.choose_spec.choose t else x₀
  have key : ∀ J y, Good J y → ∀ t ∈ T, t ∈ J → x t = y t := by
    intro J y hg t ht htJ
    have h : ∃ J y, Good J y ∧ t ∈ J := ⟨J, y, hg, htJ⟩
    have hspec := h.choose_spec.choose_spec
    simp only [x, h, ↓reduceDIte]
    exact eq_of_isSolutionOn hL hreg hspec.1.1 hg.1 ht₀ hspec.1.2.1 hg.2.1 hspec.1.2.2.1
      hg.2.2.1 (hspec.1.2.2.2.trans hg.2.2.2.symm) ht hspec.2 htJ
  have hsing : Good {t₀} (fun _ ↦ x₀) :=
    ⟨ordConnected_singleton, rfl, isSolutionOn_singleton t₀ _, rfl⟩
  have hgx : ∀ J y, Good J y → IsSolutionOn T f J x := fun J y hg ↦
    hg.2.2.1.congr fun t ht htJ ↦ (key J y hg t ht htJ).symm
  have hIcc : ∀ J₁ y₁ J₂ y₂, Good J₁ y₁ → Good J₂ y₂ → ∀ a ∈ J₁, ∀ b ∈ J₂,
      Icc a b ⊆ J₁ ∪ J₂ := fun J₁ y₁ J₂ y₂ h₁ h₂ a ha b hb ↦
    (ordConnected_union_of_mem h₁.1 h₂.1 h₁.2.1 h₂.2.1).out (Or.inl ha) (Or.inr hb)
  have hIord : I.OrdConnected := by
    refine ⟨fun a ⟨J₁, y₁, h₁, ha⟩ b ⟨J₂, y₂, h₂, hb⟩ u hu ↦ ?_⟩
    rcases hIcc J₁ y₁ J₂ y₂ h₁ h₂ a ha b hb hu with h | h
    · exact ⟨J₁, y₁, h₁, h⟩
    · exact ⟨J₂, y₂, h₂, h⟩
  have hxsol : IsSolutionOn T f I x := by
    intro c d hc hd hcd hsub
    obtain ⟨J₁, y₁, h₁, hcJ⟩ := hsub ⟨le_rfl, hcd⟩
    obtain ⟨J₂, y₂, h₂, hdJ⟩ := hsub ⟨hcd, le_rfl⟩
    exact ((hgx J₁ y₁ h₁).union h₁.1 h₂.1 ht₀ h₁.2.1 h₂.2.1 (hgx J₂ y₂ h₂)) c d hc hd hcd
      (hIcc J₁ y₁ J₂ y₂ h₁ h₂ c hcJ d hdJ)
  have hx₀ : x t₀ = x₀ := key _ _ hsing t₀ ht₀ rfl
  refine ⟨I, x, hIord, ⟨_, _, hsing, rfl⟩, hxsol, hx₀, fun J y hJ ht₀J hy hy₀ t ht htJ ↦
    ⟨⟨J, y, ⟨hJ, ht₀J, hy, hy₀⟩, htJ⟩, (key J y ⟨hJ, ht₀J, hy, hy₀⟩ t ht htJ).symm⟩⟩

/-- A solution through a point of the maximal interval stays inside it and agrees with the
maximal solution. -/
theorem IsMaximalSolution.extend {t₀ : ℝ} {x₀ : X} {I : Set ℝ}
    (h : IsMaximalSolution T f t₀ x₀ I x) {J : Set ℝ} (hJ : J.OrdConnected) {r : ℝ} (hr : r ∈ T)
    (hrI : r ∈ I) (hrJ : r ∈ J) (hy : IsSolutionOn T f J y) (hyr : y r = x r) :
    ∀ t ∈ T, t ∈ J → t ∈ I ∧ y t = x t := by
  obtain ⟨hI, ht₀I, hx, hx₀, hmax⟩ := h
  let z : ℝ → X := fun t ↦ open scoped Classical in if t ∈ I then x t else y t
  have hxy : ∀ t ∈ T, t ∈ I → t ∈ J → x t = y t := fun t ht htI htJ ↦
    eq_of_isSolutionOn hL hreg hI hJ hr hrI hrJ hx hy hyr.symm ht htI htJ
  have hzI : IsSolutionOn T f I z := hx.congr fun t _ htI ↦ by simp [z, htI]
  have hzJ : IsSolutionOn T f J z := hy.congr fun t ht htJ ↦ by
    by_cases htI : t ∈ I
    · simp [z, htI, hxy t ht htI htJ]
    · simp [z, htI]
  have hz := hzI.union hI hJ hr hrI hrJ hzJ
  have hz₀ : z t₀ = x₀ := by simp [z, ht₀I, hx₀]
  intro t ht htJ
  have := hmax (I ∪ J) z (ordConnected_union_of_mem hI hJ hrI hrJ) (Or.inl ht₀I) hz hz₀ t ht
    (Or.inr htJ)
  exact ⟨this.1, (hxy t ht this.1 htJ).symm⟩

/-- The maximal solution through `(t₀, x₀)` is also the maximal solution through every point
`(r, x(r))` of its graph. -/
theorem IsMaximalSolution.of_mem {t₀ : ℝ} {x₀ : X} {I : Set ℝ}
    (h : IsMaximalSolution T f t₀ x₀ I x) {r : ℝ} (hr : r ∈ T) (hrI : r ∈ I) :
    IsMaximalSolution T f r (x r) I x :=
  ⟨h.1, hrI, h.2.2.1, rfl, fun _ _ hJ hrJ hy hyr t ht htJ ↦
    h.extend hL hreg hJ hr hrI hrJ hy hyr t ht htJ⟩

end Maximal

/-! ### The maximal interval is open and closed under the jumps -/

section Open

variable [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable (hH : IsLocallyRdContinuousFn T f) (hL : IsLocallyLipschitzFn T f)
  (hreg : IsRegressiveFn T f)
include hH hL hreg

omit [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
/-- **Theorem 8.20**: the maximal interval contains `σ(t)` with every `t`, and
`x(σ(t)) = x(t) + μ(t) f(t, x(t))`. -/
theorem IsMaximalSolution.sigma_mem {t₀ : ℝ} {x₀ : X} {I : Set ℝ}
    (h : IsMaximalSolution T f t₀ x₀ I x) {t : ℝ} (ht : t ∈ T) (htI : t ∈ I) :
    T.σ t ∈ I ∧ x (T.σ t) = x t + T.μ t • f t (x t) := by
  rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
  · refine ⟨by rw [hσ]; exact htI, ?_⟩
    rw [show T.μ t = 0 from (T.mu_eq_zero_iff t).mpr hσ, zero_smul, add_zero, hσ]
  set y := Function.update x (T.σ t) (x t + T.μ t • f t (x t))
  have hne : t ≠ T.σ t := hrs.lt_sigma.ne
  have hyt : y t = x t := Function.update_of_ne hne _ _
  have hyσ : y (T.σ t) = y t + T.μ t • f t (y t) := by
    rw [hyt]; exact Function.update_self _ _ _
  have hJ := isSolutionOn_Icc hH ht (T.sigma_mem ht) (T.le_sigma t) (isSolution_step hrs hyσ)
  have := h.extend hL hreg ordConnected_Icc ht htI ⟨le_rfl, T.le_sigma t⟩ hJ hyt (T.σ t)
    (T.sigma_mem ht) ⟨T.le_sigma t, le_rfl⟩
  refine ⟨this.1, ?_⟩
  rw [← this.2]
  exact Function.update_self _ _ _

omit [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
/-- **Theorem 8.20** with **Theorem 8.18**: by regressivity, the maximal interval contains
`ρ(t)` with every `t`. -/
theorem IsMaximalSolution.rho_mem {t₀ : ℝ} {x₀ : X} {I : Set ℝ}
    (h : IsMaximalSolution T f t₀ x₀ I x) {t : ℝ} (ht : t ∈ T) (htI : t ∈ I) : T.ρ t ∈ I := by
  by_cases hls : T.IsLeftScattered t
  swap
  · have : T.ρ t = t := le_antisymm (T.rho_le t) (not_lt.mp fun h' ↦ hls ⟨ht, h'⟩)
    rwa [this]
  have hrs := T.isRightScattered_rho_of_isLeftScattered hls
  have hσρ : T.σ (T.ρ t) = t := T.sigma_rho_of_isLeftScattered hls
  obtain ⟨w, hw⟩ := (hreg (T.ρ t) (T.mem_kappa_of_isRightScattered hrs)).2 (x t)
  set y := Function.update x (T.ρ t) w
  have hne : T.σ (T.ρ t) ≠ T.ρ t := hrs.lt_sigma.ne'
  have hyσ : y (T.σ (T.ρ t)) = x (T.σ (T.ρ t)) := Function.update_of_ne hne _ _
  have hyρ : y (T.ρ t) = w := Function.update_self _ _ _
  have hstep : y (T.σ (T.ρ t)) = y (T.ρ t) + T.μ (T.ρ t) • f (T.ρ t) (y (T.ρ t)) := by
    rw [hyσ, hyρ, hσρ]; exact hw.symm
  have hJ := isSolutionOn_Icc hH hrs.mem (T.sigma_mem hrs.mem) (T.le_sigma _)
    (isSolution_step hrs hstep)
  have hσI : T.σ (T.ρ t) ∈ I := by rw [hσρ]; exact htI
  exact (h.extend hL hreg ordConnected_Icc (T.sigma_mem hrs.mem) hσI
    ⟨T.le_sigma _, le_rfl⟩ hJ hyσ (T.ρ t) hrs.mem ⟨le_rfl, T.le_sigma _⟩).1

/-- **Theorem 8.20**: the maximal interval of existence is open in `T`. -/
theorem IsMaximalSolution.isOpen (hB : IsLocallyBoundedFn T f) {t₀ : ℝ} {x₀ : X} {I : Set ℝ}
    (h : IsMaximalSolution T f t₀ x₀ I x) {t : ℝ} (ht : t ∈ T) (htI : t ∈ I) :
    ∃ ε > 0, ∀ s ∈ T, |s - t| < ε → s ∈ I := by
  have hR : ∃ ε > 0, ∀ s ∈ T, t ≤ s → s < t + ε → s ∈ I := by
    rcases T.isRightScattered_or_isRightDense_or_isGreatest ht with hrs | hrd | hmax
    · refine ⟨T.μ t, hrs.mu_pos, fun s hs hts hsε ↦ ?_⟩
      rcases hts.eq_or_lt with rfl | hlt
      · exact htI
      · exact absurd hs (T.not_mem_of_lt_of_lt_sigma hlt (by linarith [T.add_mu t]))
    · obtain ⟨d, hd, htd, y, hy, hyt⟩ := exists_solution_right hH hB hL hrd (x t)
      have := h.extend hL hreg ordConnected_Icc ht htI ⟨le_rfl, htd.le⟩
        (isSolutionOn_Icc hH hrd.mem hd htd.le hy) hyt
      exact ⟨d - t, by linarith, fun s hs hts hsd ↦ (this s hs ⟨hts, by linarith⟩).1⟩
    · exact ⟨1, one_pos, fun s hs hts _ ↦ by rw [le_antisymm (hmax.2 hs) hts]; exact htI⟩
  have hLft : ∃ ε > 0, ∀ s ∈ T, t - ε < s → s ≤ t → s ∈ I := by
    rcases T.isLeftScattered_or_isLeftDense_or_isLeast ht with hls | hld | hmin
    · refine ⟨t - T.ρ t, by linarith [hls.rho_lt], fun s hs hsε hst ↦ ?_⟩
      rcases hst.eq_or_lt with rfl | hlt
      · exact htI
      · exact absurd hs (T.not_mem_of_rho_lt_of_lt (by linarith) hlt)
    · obtain ⟨c, hc, hct, y, hy, hyt⟩ := exists_solution_left hH hB hL hld (x t)
      have := h.extend hL hreg ordConnected_Icc ht htI ⟨hct.le, le_rfl⟩
        (isSolutionOn_Icc hH hc hld.mem hct.le hy) hyt
      exact ⟨t - c, by linarith, fun s hs hsc hst ↦ (this s hs ⟨by linarith, hst⟩).1⟩
    · exact ⟨1, one_pos, fun s hs _ hst ↦ by rw [le_antisymm hst (hmin.2 hs)]; exact htI⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := hR
  obtain ⟨ε₂, hε₂, h₂⟩ := hLft
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s hs hst ↦ ?_⟩
  rcases le_total t s with hts | hst'
  · exact h₁ s hs hts (by
      rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hst; linarith [min_le_left ε₁ ε₂])
  · exact h₂ s hs (by
      rw [abs_of_nonpos (sub_nonpos.mpr hst')] at hst; linarith [min_le_right ε₁ ε₂]) hst'

end Open

/-! ### Corollary 8.22 -/

section Window

/-- At a left-dense right endpoint `d` with `σ(d) = d`, a function whose derivatives `g(r)` on
`[c, d)` are continuous at `d` has derivative `g(d)` at `d`. -/
theorem hasDeltaDerivAt_right_endpoint {S : TimeScale} {d : ℝ} (hd : d ∈ S) (hσ : S.σ d = d)
    (hmax : ∀ s ∈ S, s ≤ d) {g : ℝ → X} (hint : ∀ r ∈ S, r < d → S.HasDeltaDerivAt y (g r) r)
    (hyc : ContinuousWithinAt y S d) (hgc : ContinuousWithinAt g S d) :
    S.HasDeltaDerivAt y (g d) d := by
  intro ε hε
  rw [Metric.continuousWithinAt_iff] at hgc
  obtain ⟨δ, hδ, hδg⟩ := hgc ε hε
  rw [hσ, eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds d hδ] with s hsb hsS
  rw [mem_ball, Real.dist_eq] at hsb
  have hsd : s ≤ d := hmax s hsS
  have hmvi := S.norm_sub_le_of_hasDeltaDerivAt (f := fun r ↦ y r - r • g d) (M := ε) hsS hd hsd
    (fun r hr hsr hrd ↦ ⟨g r - g d, (hint r hr hrd).sub (hasDeltaDerivAt_smul_const S (g d) r),
      by
        rw [← dist_eq_norm]
        refine (hδg hr ?_).le
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hrd)]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsd)] at hsb
        linarith⟩)
    (fun _ ↦ hyc.sub (continuousWithinAt_id.smul continuousWithinAt_const))
  have hid : (y d - d • g d) - (y s - s • g d) = y d - y s - (d - s) • g d := by
    rw [sub_smul]; abel
  rw [hid] at hmvi
  rwa [abs_of_nonneg (sub_nonneg.mpr hsd)]

/-- At a right-dense left endpoint `c` with `σ(c) = c`, a function whose derivatives `g(r)` on
`(c, d]` are continuous at `c` has derivative `g(c)` at `c`. -/
theorem hasDeltaDerivAt_left_endpoint {S : TimeScale} {c : ℝ} (hc : c ∈ S) (hσ : S.σ c = c)
    (hmin : ∀ s ∈ S, c ≤ s) {g : ℝ → X} (hint : ∀ r ∈ S, c < r → S.HasDeltaDerivAt y (g r) r)
    (hyc : ContinuousWithinAt y S c) (hgc : ContinuousWithinAt g S c) :
    S.HasDeltaDerivAt y (g c) c := by
  intro ε hε
  rw [Metric.continuousWithinAt_iff] at hgc
  obtain ⟨δ, hδ, hδg⟩ := hgc ε hε
  rw [hσ, eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds c hδ] with s hsb hsS
  rw [mem_ball, Real.dist_eq] at hsb
  have hcs : c ≤ s := hmin s hsS
  rcases hcs.eq_or_lt with rfl | hcs'
  · simp
  set h : ℝ → X := fun r ↦ y r - r • g c
  have hbound : ∀ a ∈ S, c < a → a ≤ s → ‖h s - h a‖ ≤ ε * (s - a) := by
    intro a ha hca has
    refine S.norm_sub_le_of_hasDeltaDerivAt ha hsS has (fun r hr har hrs ↦
      ⟨g r - g c, (hint r hr (hca.trans_le har)).sub (hasDeltaDerivAt_smul_const S (g c) r), ?_⟩)
      fun _ ↦ ?_
    · rw [← dist_eq_norm]
      refine (hδg hr ?_).le
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      rw [abs_of_nonneg (by linarith)] at hsb
      linarith
    · have := (hint s hsS hcs').continuousWithinAt hsS
      exact this.sub (continuousWithinAt_id.smul continuousWithinAt_const)
  have hrd : S.IsRightDense c := ⟨hc, hσ, s, hsS, hcs'⟩
  have := (S.isRightDense_iff_nhdsWithin_Ioi_neBot hc).mp hrd
  have hlim : Tendsto (fun a ↦ ‖h s - h a‖) (𝓝[(S : Set ℝ) ∩ Ioi c] c) (𝓝 ‖h s - h c‖) :=
    (tendsto_const_nhds.sub ((hyc.sub (continuousWithinAt_id.smul
      continuousWithinAt_const)).tendsto.mono_left (nhdsWithin_mono _ inter_subset_left))).norm
  have hle : ‖h s - h c‖ ≤ ε * (s - c) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hcs')] with a ha has
    have hca : c < a := ha.2
    exact (hbound a ha.1 hca has.le).trans (mul_le_mul_of_nonneg_left (by linarith) hε.le)
  have hid : y c - y s - (c - s) • g c = -(h s - h c) := by
    simp only [h, sub_smul]; abel
  rw [hid, norm_neg, abs_of_nonpos (by linarith)]
  linarith

/-- The mean value inequality along a solution on `[a, b]`. -/
theorem IsSolution.norm_sub_le {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hx : IsSolution (T.restrictIcc ha hab) f x) {M : ℝ}
    (hM : ∀ r ∈ T, a ≤ r → r < b → ‖f r (x r)‖ ≤ M) : ‖x b - x a‖ ≤ M * (b - a) :=
  (T.restrictIcc ha hab).norm_sub_le_of_hasDeltaDerivAt ⟨ha, le_rfl, hab⟩ ⟨hb, hab, le_rfl⟩ hab
    (fun r hr har hrb ↦ ⟨_, hx.hasDeltaDerivAt hr, hM r hr.1 har hrb⟩)
    (fun _ ↦ hx.continuousOn b ⟨hb, hab, le_rfl⟩)

variable [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable (hH : IsLocallyRdContinuousFn T f) (hB : IsLocallyBoundedFn T f)
  (hL : IsLocallyLipschitzFn T f) (hreg : IsRegressiveFn T f)
include hH hB hL hreg

/-- **Corollary 8.22** (forward half): if `‖f‖ ≤ M` on `[t₀, t₀ + α] × U_b(x₀)` with `αM < b`,
then the maximal solution exists on `[t₀, t₀ + α]`, with `‖x(t) - x₀‖ ≤ M (t - t₀)`. Unlike
Theorem 8.16, no condition `αL < 1` is needed. -/
theorem IsMaximalSolution.forward_window {t₀ : ℝ} {x₀ : X} {I : Set ℝ}
    (h : IsMaximalSolution T f t₀ x₀ I x) (ht₀ : t₀ ∈ T) {α b M : ℝ} (hM0 : 0 ≤ M)
    (hαM : α * M < b) (hM : ∀ s ∈ T, t₀ ≤ s → s ≤ t₀ + α → ∀ u ∈ ball x₀ b, ‖f s u‖ ≤ M) :
    ∀ t ∈ T, t₀ ≤ t → t ≤ t₀ + α → t ∈ I ∧ ‖x t - x₀‖ ≤ M * (t - t₀) := by
  have hball : ∀ t z, t ≤ t₀ + α → ‖z - x₀‖ ≤ M * (t - t₀) → z ∈ ball x₀ b := fun t z ht hz ↦ by
    rw [mem_ball, dist_eq_norm]
    calc ‖z - x₀‖ ≤ M * (t - t₀) := hz
      _ ≤ M * α := mul_le_mul_of_nonneg_left (by linarith) hM0
      _ < b := by linarith
  have key := T.induction ht₀ (S := fun t ↦ t ≤ t₀ + α → t ∈ I ∧ ‖x t - x₀‖ ≤ M * (t - t₀))
    (fun _ ↦ ⟨h.2.1, by simp [h.2.2.2.1]⟩) ?hrs ?hrd ?hld
  · exact fun t ht h1 h2 ↦ key t ht h1 h2
  case hrs =>
    intro t ht htt₀ hrs hSt hσ
    have htα : t ≤ t₀ + α := hrs.lt_sigma.le.trans hσ
    obtain ⟨htI, hbd⟩ := hSt htα
    obtain ⟨hσI, hxσ⟩ := h.sigma_mem hH hL hreg ht htI
    refine ⟨hσI, ?_⟩
    have hf := hM t ht htt₀ htα (x t) (hball t (x t) htα hbd)
    rw [hxσ, ← T.add_mu t]
    calc ‖x t + T.μ t • f t (x t) - x₀‖ = ‖(x t - x₀) + T.μ t • f t (x t)‖ := by abel_nf
      _ ≤ ‖x t - x₀‖ + ‖T.μ t • f t (x t)‖ := norm_add_le _ _
      _ = ‖x t - x₀‖ + T.μ t * ‖f t (x t)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (T.mu_nonneg t)]
      _ ≤ M * (t - t₀) + T.μ t * M := add_le_add hbd
          (mul_le_mul_of_nonneg_left hf (T.mu_nonneg t))
      _ = M * (t + T.μ t - t₀) := by ring
  case hrd =>
    intro t ht htt₀ hrd hSt
    by_cases hlt : t < t₀ + α
    swap
    · exact ⟨1, one_pos, fun s _ hts _ hs ↦ absurd hs (by linarith)⟩
    obtain ⟨htI, hbd⟩ := hSt hlt.le
    obtain ⟨ε, hε, hεI⟩ := h.isOpen hH hL hreg hB ht htI
    obtain ⟨d, hd, htd, hdε⟩ := (T.isRightDense_iff ht).mp hrd ε hε
    have hId : Icc t d ⊆ I :=
      h.1.out htI (hεI d hd (by rw [abs_of_pos (by linarith)]; linarith))
    have hsol := h.2.2.1 t d ht hd htd.le hId
    have hxc := hsol.continuousOn t ⟨ht, le_rfl, htd.le⟩
    have hη : 0 < b - ‖x t - x₀‖ := by
      have := hball t (x t) hlt.le hbd
      rw [mem_ball, dist_eq_norm] at this; linarith
    rw [Metric.continuousWithinAt_iff] at hxc
    obtain ⟨δ₁, hδ₁, hδx⟩ := hxc _ hη
    refine ⟨min (min δ₁ (d - t)) (t₀ + α - t), lt_min (lt_min hδ₁ (by linarith)) (by linarith),
      fun s hs hts hsδ hsα ↦ ?_⟩
    have hm1 := min_le_left (min δ₁ (d - t)) (t₀ + α - t)
    have hm2 := min_le_left δ₁ (d - t)
    have hm3 := min_le_right δ₁ (d - t)
    have hsδ₁ : s - t < δ₁ := by linarith
    have hsd : s < d := by linarith
    refine ⟨hId ⟨hts.le, hsd.le⟩, ?_⟩
    have hmvi := (h.2.2.1 t s ht hs hts.le
      ((Icc_subset_Icc_right hsd.le).trans hId)).norm_sub_le ht hs hts.le (M := M)
      fun r hr htr hrs ↦ by
        refine hM r hr (htt₀.trans htr) (by linarith) _ ?_
        have h1 : dist (x r) (x t) < b - ‖x t - x₀‖ :=
          hδx ⟨hr, htr, by linarith⟩ (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
        rw [mem_ball, dist_eq_norm]
        rw [dist_eq_norm] at h1
        calc ‖x r - x₀‖ = ‖(x r - x t) + (x t - x₀)‖ := by abel_nf
          _ ≤ ‖x r - x t‖ + ‖x t - x₀‖ := norm_add_le _ _
          _ < b := by linarith
    calc ‖x s - x₀‖ = ‖(x s - x t) + (x t - x₀)‖ := by abel_nf
      _ ≤ ‖x s - x t‖ + ‖x t - x₀‖ := norm_add_le _ _
      _ ≤ M * (s - t) + M * (t - t₀) := add_le_add hmvi hbd
      _ = M * (s - t₀) := by ring
  case hld =>
    intro t ht ht₀t hld hprev htα
    have hprev' : ∀ s ∈ T, t₀ ≤ s → s < t → s ∈ I ∧ ‖x s - x₀‖ ≤ M * (s - t₀) :=
      fun s hs h1 h2 ↦ hprev s hs h1 h2 (by linarith)
    -- `x` is `M`-Lipschitz on `[t₀, t)`
    have hlip : ∀ s₁ ∈ T, ∀ s₂ ∈ T, t₀ ≤ s₁ → s₁ ≤ s₂ → s₂ < t →
        ‖x s₂ - x s₁‖ ≤ M * (s₂ - s₁) := by
      intro s₁ hs₁ s₂ hs₂ h1 h12 h2
      have hsub : Icc s₁ s₂ ⊆ I :=
        h.1.out (hprev' s₁ hs₁ h1 (by linarith)).1 (hprev' s₂ hs₂ (by linarith) h2).1
      refine (h.2.2.1 s₁ s₂ hs₁ hs₂ h12 hsub).norm_sub_le hs₁ hs₂ h12 fun r hr h1r hr2 ↦ ?_
      have := hprev' r hr (by linarith) (by linarith)
      exact hM r hr (by linarith) (by linarith) _ (hball r (x r) (by linarith) this.2)
    -- the left limit `w` of `x` at `t`
    set F := 𝓝[(T : Set ℝ) ∩ Iio t] t
    have hFne : F.NeBot := (T.isLeftDense_iff_nhdsWithin_Iio_neBot ht).mp hld
    have hFt₀ : ∀ᶠ s in F, t₀ ≤ s := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀t)] with s hs using le_of_lt hs
    have hFmem : ∀ᶠ s in F, s ∈ T ∧ s < t := by
      filter_upwards [self_mem_nhdsWithin] with s hs using hs
    have hcauchy : Cauchy (map x F) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
      have hδ : 0 < ε / (M + 1) := by positivity
      have hFδ : ∀ᶠ s in F, t - ε / (M + 1) < s := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : t - ε / (M + 1) < t))]
          with s hs using hs
      refine ⟨x '' {s | s ∈ T ∧ s < t ∧ t₀ ≤ s ∧ t - ε / (M + 1) < s},
        image_mem_map (by filter_upwards [hFmem, hFt₀, hFδ] with s h1 h2 h3 using
          ⟨h1.1, h1.2, h2, h3⟩), ?_⟩
      rintro _ ⟨s₁, ⟨hs₁, hs₁t, hs₁₀, hs₁δ⟩, rfl⟩ _ ⟨s₂, ⟨hs₂, hs₂t, hs₂₀, hs₂δ⟩, rfl⟩
      have hbound : ∀ a ∈ T, ∀ c ∈ T, t₀ ≤ a → a ≤ c → c < t → t - ε / (M + 1) < a →
          dist (x a) (x c) < ε := fun a ha c hc h1 h2 h3 h4 ↦ by
        rw [dist_comm, dist_eq_norm]
        calc ‖x c - x a‖ ≤ M * (c - a) := hlip a ha c hc h1 h2 h3
          _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left (by linarith) hM0
          _ < ε := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      rcases le_total s₁ s₂ with h12 | h21
      · exact hbound s₁ hs₁ s₂ hs₂ hs₁₀ h12 hs₂t hs₁δ
      · rw [dist_comm]; exact hbound s₂ hs₂ s₁ hs₁ hs₂₀ h21 hs₁t hs₂δ
    obtain ⟨w, hw⟩ := CompleteSpace.complete hcauchy
    have hw' : Tendsto x F (𝓝 w) := hw
    -- the extension `y` of `x` by `w` at `t` is a solution on `[t₀, t]`
    set y := Function.update x t w
    have hyx : ∀ s, s ≠ t → y s = x s := fun s hs ↦ Function.update_of_ne hs _ _
    have hyt : y t = w := Function.update_self _ _ _
    set S := T.restrictIcc ht₀ ht₀t.le
    have hint : ∀ r ∈ S, r < t → S.HasDeltaDerivAt y (f r (y r)) r := by
      intro r ⟨hrT, ht₀r, _⟩ hrt
      have hσt : T.σ r < t := by
        rcases T.sigma_eq_self_or_isRightScattered hrT with hσ | hrs
        · rw [hσ]; exact hrt
        · refine lt_of_le_of_ne (T.sigma_le_of_lt ht hrt) fun hσ ↦ ?_
          have := T.isLeftScattered_sigma_of_isRightScattered hrs
          rw [hσ] at this
          exact absurd hld.rho_eq this.rho_lt.ne
      obtain ⟨s', hs', hrs', hs't, hσs'⟩ : ∃ s' ∈ T, r < s' ∧ s' < t ∧ T.σ r ≤ s' := by
        rcases T.sigma_eq_self_or_isRightScattered hrT with hσ | hrs
        · obtain ⟨s', hs', h1, h2⟩ := (T.isRightDense_iff hrT).mp ⟨hrT, hσ, t, ht, hrt⟩
            (t - r) (by linarith)
          exact ⟨s', hs', h1, by linarith, by rw [hσ]; exact h1.le⟩
        · exact ⟨T.σ r, T.sigma_mem hrT, hrs.lt_sigma, hσt, le_rfl⟩
      have hsub : Icc t₀ s' ⊆ I := h.1.out h.2.1 (hprev' s' hs' (by linarith) hs't).1
      have hx' := (h.2.2.1 t₀ s' ht₀ hs' (by linarith) hsub).hasDeltaDerivAt ⟨hrT, ht₀r, hrs'.le⟩
      have hσ₁ : (T.restrictIcc ht₀ (by linarith : t₀ ≤ s')).σ r = S.σ r := by
        rw [T.sigma_restrictIcc_eq ht₀ hs' _ ⟨hrT, ht₀r, hrs'⟩,
          T.sigma_restrictIcc_eq ht₀ ht _ ⟨hrT, ht₀r, hrt⟩]
      have hS := hasDeltaDerivAt_of_subset hx' hσ₁ (Iio_mem_nhds hrs')
        fun s ⟨hs, hss'⟩ ↦ ⟨hs.1, hs.2.1, le_of_lt hss'⟩
      rw [← hyx r hrt.ne] at hS
      refine hS.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hrt)] with s hs
        exact (hyx s hs.ne).symm
      · rw [T.sigma_restrictIcc_eq ht₀ ht _ ⟨hrT, ht₀r, hrt⟩]
        exact (hyx _ hσt.ne).symm
    have hyct : ContinuousWithinAt y S t := by
      rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, hyt]
      have hsubF : (S : Set ℝ) \ {t} ⊆ (T : Set ℝ) ∩ Iio t := fun s hs ↦
        ⟨hs.1.1, lt_of_le_of_ne hs.1.2.2 hs.2⟩
      refine (hw'.mono_left (nhdsWithin_mono _ hsubF)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hyx s hs.2).symm
    have hyc : ContinuousOn y S := fun r hr ↦ by
      rcases hr.2.2.lt_or_eq with hrt | rfl
      · exact (hint r hr hrt).continuousWithinAt hr
      · exact hyct
    have hσS : S.σ t = t := T.sigma_restrictIcc_right ht₀ ht _
    have hgc : ContinuousWithinAt (fun r ↦ f r (y r)) S t :=
      (hH t₀ t ht₀ ht₀t.le y hyc).continuousWithinAt_of_sigma_eq t ⟨ht, ht₀t.le, le_rfl⟩ hσS
    have hysol : IsSolution S f y := isSolution_of_forall fun r hr ↦ by
      rcases hr.2.2.lt_or_eq with hrt | rfl
      · exact hint r hr hrt
      · exact hasDeltaDerivAt_right_endpoint hr hσS (fun s hs ↦ hs.2.2) hint hyct hgc
    have hext := h.extend hL hreg ordConnected_Icc ht₀ h.2.1 ⟨le_rfl, ht₀t.le⟩
      (isSolutionOn_Icc hH ht₀ ht ht₀t.le hysol) (hyx t₀ ht₀t.ne) t ht ⟨ht₀t.le, le_rfl⟩
    refine ⟨hext.1, ?_⟩
    rw [← hext.2, hyt]
    refine le_of_tendsto (hw'.sub_const x₀).norm ?_
    filter_upwards [hFmem, hFt₀] with s hs hst₀
    exact (hprev' s hs.1 hst₀ hs.2).2.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hM0)

/-- **Corollary 8.22** (backward half), under a hypothesis `hjump` on the backward jumps: if
`‖f‖ ≤ M` on `[t₀ - α, t₀] × U_b(x₀)` with `αM < b`, and every backward jump
`w + μ(s) f(s, w) = z` from a point `z` with `‖z - x₀‖ ≤ M (t₀ - σ(s))` lands in `U_b(x₀)`, then
the maximal solution exists on `[t₀ - α, t₀]`. Without `hjump` the backward jump given by
regressivity can leave the ball. -/
theorem IsMaximalSolution.backward_window {t₀ : ℝ} {x₀ : X} {I : Set ℝ}
    (h : IsMaximalSolution T f t₀ x₀ I x) (ht₀ : t₀ ∈ T) {α b M : ℝ} (hM0 : 0 ≤ M)
    (hαM : α * M < b) (hM : ∀ s ∈ T, t₀ - α ≤ s → s ≤ t₀ → ∀ u ∈ ball x₀ b, ‖f s u‖ ≤ M)
    (hjump : ∀ s ∈ T, t₀ - α ≤ s → s < t₀ → T.IsRightScattered s → ∀ z w : X,
      ‖z - x₀‖ ≤ M * (t₀ - T.σ s) → w + T.μ s • f s w = z → w ∈ ball x₀ b) :
    ∀ t ∈ T, t₀ - α ≤ t → t ≤ t₀ → t ∈ I ∧ ‖x t - x₀‖ ≤ M * (t₀ - t) := by
  have hball : ∀ t z, t₀ - α ≤ t → ‖z - x₀‖ ≤ M * (t₀ - t) → z ∈ ball x₀ b := fun t z ht hz ↦ by
    rw [mem_ball, dist_eq_norm]
    calc ‖z - x₀‖ ≤ M * (t₀ - t) := hz
      _ ≤ M * α := mul_le_mul_of_nonneg_left (by linarith) hM0
      _ < b := by linarith
  have key := T.induction_left ht₀
    (S := fun t ↦ t₀ - α ≤ t → t ∈ I ∧ ‖x t - x₀‖ ≤ M * (t₀ - t))
    (fun _ ↦ ⟨h.2.1, by simp [h.2.2.2.1]⟩) ?hls ?hld ?hrd
  · exact fun t ht h1 h2 ↦ key t ht h2 h1
  case hls =>
    intro t ht htt₀ hls hSt hρ
    obtain ⟨htI, hbd⟩ := hSt (hρ.trans (T.rho_le t))
    have hrs := T.isRightScattered_rho_of_isLeftScattered hls
    have hσρ : T.σ (T.ρ t) = t := T.sigma_rho_of_isLeftScattered hls
    have hρI := h.rho_mem hH hL hreg ht htI
    have hstep := (h.sigma_mem hH hL hreg hrs.mem hρI).2
    rw [hσρ] at hstep
    have hw := hjump (T.ρ t) hrs.mem hρ (hls.rho_lt.trans_le htt₀) hrs (x t) (x (T.ρ t))
      (by rw [hσρ]; exact hbd) hstep.symm
    refine ⟨hρI, ?_⟩
    have hf := hM (T.ρ t) hrs.mem hρ (hls.rho_lt.le.trans htt₀) _ hw
    have hμ : T.μ (T.ρ t) = t - T.ρ t := by rw [μ, hσρ]
    calc ‖x (T.ρ t) - x₀‖ = ‖(x t - x₀) - T.μ (T.ρ t) • f (T.ρ t) (x (T.ρ t))‖ := by
          rw [hstep]; abel_nf
      _ ≤ ‖x t - x₀‖ + ‖T.μ (T.ρ t) • f (T.ρ t) (x (T.ρ t))‖ := norm_sub_le _ _
      _ = ‖x t - x₀‖ + T.μ (T.ρ t) * ‖f (T.ρ t) (x (T.ρ t))‖ := by
          rw [norm_smul, Real.norm_of_nonneg (T.mu_nonneg _)]
      _ ≤ M * (t₀ - t) + T.μ (T.ρ t) * M :=
          add_le_add hbd (mul_le_mul_of_nonneg_left hf (T.mu_nonneg _))
      _ = M * (t₀ - T.ρ t) := by rw [hμ]; ring
  case hld =>
    intro t ht htt₀ hld hSt
    by_cases hlt : t₀ - α < t
    swap
    · exact ⟨1, one_pos, fun s _ _ hst hs ↦ absurd hs (by linarith)⟩
    obtain ⟨htI, hbd⟩ := hSt hlt.le
    obtain ⟨ε, hε, hεI⟩ := h.isOpen hH hL hreg hB ht htI
    obtain ⟨c, hc, hcε, hct⟩ := (T.isLeftDense_iff ht).mp hld ε hε
    have hIc : Icc c t ⊆ I :=
      h.1.out (hεI c hc (by rw [abs_of_neg (by linarith)]; linarith)) htI
    have hsol := h.2.2.1 c t hc ht hct.le hIc
    have hxc := hsol.continuousOn t ⟨ht, hct.le, le_rfl⟩
    have hη : 0 < b - ‖x t - x₀‖ := by
      have := hball t (x t) hlt.le hbd
      rw [mem_ball, dist_eq_norm] at this; linarith
    rw [Metric.continuousWithinAt_iff] at hxc
    obtain ⟨δ₁, hδ₁, hδx⟩ := hxc _ hη
    have hm1 := min_le_left (min δ₁ (t - c)) (t - (t₀ - α))
    have hm2 := min_le_left δ₁ (t - c)
    have hm3 := min_le_right δ₁ (t - c)
    refine ⟨min (min δ₁ (t - c)) (t - (t₀ - α)), lt_min (lt_min hδ₁ (by linarith))
      (by linarith), fun s hs hsδ hst hsα ↦ ?_⟩
    have hcs : c < s := by linarith
    refine ⟨hIc ⟨hcs.le, hst.le⟩, ?_⟩
    have hmvi := (h.2.2.1 s t hs ht hst.le
      ((Icc_subset_Icc_left hcs.le).trans hIc)).norm_sub_le hs ht hst.le (M := M)
      fun r hr hsr hrt ↦ by
        refine hM r hr (by linarith) (by linarith) _ ?_
        have h1 : dist (x r) (x t) < b - ‖x t - x₀‖ :=
          hδx ⟨hr, by linarith, hrt.le⟩
            (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
        rw [mem_ball, dist_eq_norm]
        rw [dist_eq_norm] at h1
        calc ‖x r - x₀‖ = ‖(x r - x t) + (x t - x₀)‖ := by abel_nf
          _ ≤ ‖x r - x t‖ + ‖x t - x₀‖ := norm_add_le _ _
          _ < b := by linarith
    calc ‖x s - x₀‖ = ‖(x t - x₀) - (x t - x s)‖ := by abel_nf
      _ ≤ ‖x t - x₀‖ + ‖x t - x s‖ := norm_sub_le _ _
      _ ≤ M * (t₀ - t) + M * (t - s) := add_le_add hbd hmvi
      _ = M * (t₀ - s) := by ring
  case hrd =>
    intro t ht htt₀ hrd hprev htα
    have hprev' : ∀ s ∈ T, t < s → s ≤ t₀ → s ∈ I ∧ ‖x s - x₀‖ ≤ M * (t₀ - s) :=
      fun s hs h1 h2 ↦ hprev s hs h1 h2 (by linarith)
    have hlip : ∀ s₁ ∈ T, ∀ s₂ ∈ T, t < s₁ → s₁ ≤ s₂ → s₂ ≤ t₀ →
        ‖x s₂ - x s₁‖ ≤ M * (s₂ - s₁) := by
      intro s₁ hs₁ s₂ hs₂ h1 h12 h2
      have hsub : Icc s₁ s₂ ⊆ I :=
        h.1.out (hprev' s₁ hs₁ h1 (by linarith)).1 (hprev' s₂ hs₂ (by linarith) h2).1
      refine (h.2.2.1 s₁ s₂ hs₁ hs₂ h12 hsub).norm_sub_le hs₁ hs₂ h12 fun r hr h1r hr2 ↦ ?_
      have := hprev' r hr (by linarith) (by linarith)
      exact hM r hr (by linarith) (by linarith) _ (hball r (x r) (by linarith) this.2)
    set F := 𝓝[(T : Set ℝ) ∩ Ioi t] t
    have hFne : F.NeBot := (T.isRightDense_iff_nhdsWithin_Ioi_neBot ht).mp hrd
    have hFt₀ : ∀ᶠ s in F, s ≤ t₀ := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htt₀)] with s hs using le_of_lt hs
    have hFmem : ∀ᶠ s in F, s ∈ T ∧ t < s := by
      filter_upwards [self_mem_nhdsWithin] with s hs using hs
    have hcauchy : Cauchy (map x F) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
      have hFδ : ∀ᶠ s in F, s < t + ε / (M + 1) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by
          have : 0 < ε / (M + 1) := by positivity
          linarith : t < t + ε / (M + 1)))] with s hs using hs
      refine ⟨x '' {s | s ∈ T ∧ t < s ∧ s ≤ t₀ ∧ s < t + ε / (M + 1)},
        image_mem_map (by filter_upwards [hFmem, hFt₀, hFδ] with s h1 h2 h3 using
          ⟨h1.1, h1.2, h2, h3⟩), ?_⟩
      rintro _ ⟨s₁, ⟨hs₁, hs₁t, hs₁₀, hs₁δ⟩, rfl⟩ _ ⟨s₂, ⟨hs₂, hs₂t, hs₂₀, hs₂δ⟩, rfl⟩
      have hbound : ∀ a ∈ T, ∀ c ∈ T, t < a → a ≤ c → c ≤ t₀ → c < t + ε / (M + 1) →
          dist (x a) (x c) < ε := fun a ha c hc h1 h2 h3 h4 ↦ by
        rw [dist_comm, dist_eq_norm]
        calc ‖x c - x a‖ ≤ M * (c - a) := hlip a ha c hc h1 h2 h3
          _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left (by linarith) hM0
          _ < ε := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      rcases le_total s₁ s₂ with h12 | h21
      · exact hbound s₁ hs₁ s₂ hs₂ hs₁t h12 hs₂₀ hs₂δ
      · rw [dist_comm]; exact hbound s₂ hs₂ s₁ hs₁ hs₂t h21 hs₁₀ hs₁δ
    obtain ⟨w, hw⟩ := CompleteSpace.complete hcauchy
    have hw' : Tendsto x F (𝓝 w) := hw
    set y := Function.update x t w
    have hyx : ∀ s, s ≠ t → y s = x s := fun s hs ↦ Function.update_of_ne hs _ _
    have hyt : y t = w := Function.update_self _ _ _
    set S := T.restrictIcc ht htt₀.le
    have hσS : S.σ t = t := by
      rw [T.sigma_restrictIcc_eq ht ht₀ _ ⟨ht, le_rfl, htt₀⟩]; exact hrd.sigma_eq
    have hint : ∀ r ∈ S, t < r → S.HasDeltaDerivAt y (f r (y r)) r := by
      intro r ⟨hrT, _, hrt₀⟩ htr
      obtain ⟨r', hr', htr', hr'r⟩ := (T.isRightDense_iff ht).mp hrd (r - t) (by linarith)
      have hr'r : r' < r := by linarith
      have hsub : Icc r' t₀ ⊆ I := h.1.out (hprev' r' hr' htr' (by linarith)).1 h.2.1
      have hx' := (h.2.2.1 r' t₀ hr' ht₀ (by linarith) hsub).hasDeltaDerivAt
        ⟨hrT, hr'r.le, hrt₀⟩
      have hσ₁ : (T.restrictIcc hr' (by linarith : r' ≤ t₀)).σ r = S.σ r := by
        rcases hrt₀.lt_or_eq with hlt | rfl
        · rw [T.sigma_restrictIcc_eq hr' ht₀ _ ⟨hrT, hr'r.le, hlt⟩,
            T.sigma_restrictIcc_eq ht ht₀ _ ⟨hrT, htr.le, hlt⟩]
        · rw [T.sigma_restrictIcc_right hr' hrT _, T.sigma_restrictIcc_right ht hrT _]
      have hS := hasDeltaDerivAt_of_subset hx' hσ₁ (Ioi_mem_nhds hr'r)
        fun s ⟨hs, hss'⟩ ↦ ⟨hs.1, le_of_lt hss', hs.2.2⟩
      rw [← hyx r htr.ne'] at hS
      refine hS.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds htr)] with s hs
        exact (hyx s hs.ne').symm
      · exact (hyx _ (lt_of_lt_of_le htr (S.le_sigma r)).ne').symm
    have hyct : ContinuousWithinAt y S t := by
      rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, hyt]
      have hsubF : (S : Set ℝ) \ {t} ⊆ (T : Set ℝ) ∩ Ioi t := fun s hs ↦
        ⟨hs.1.1, lt_of_le_of_ne hs.1.2.1 (Ne.symm hs.2)⟩
      refine (hw'.mono_left (nhdsWithin_mono _ hsubF)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hyx s hs.2).symm
    have hyc : ContinuousOn y S := fun r hr ↦ by
      rcases hr.2.1.lt_or_eq with htr | rfl
      · exact (hint r hr htr).continuousWithinAt hr
      · exact hyct
    have hgc : ContinuousWithinAt (fun r ↦ f r (y r)) S t :=
      (hH t t₀ ht htt₀.le y hyc).continuousWithinAt_of_sigma_eq t ⟨ht, le_rfl, htt₀.le⟩ hσS
    have hysol : IsSolution S f y := isSolution_of_forall fun r hr ↦ by
      rcases hr.2.1.lt_or_eq with htr | rfl
      · exact hint r hr htr
      · exact hasDeltaDerivAt_left_endpoint hr hσS (fun s hs ↦ hs.2.1) hint hyct hgc
    have hext := h.extend hL hreg ordConnected_Icc ht₀ h.2.1 ⟨htt₀.le, le_rfl⟩
      (isSolutionOn_Icc hH ht ht₀ htt₀.le hysol) (hyx t₀ htt₀.ne') t ht ⟨le_rfl, htt₀.le⟩
    refine ⟨hext.1, ?_⟩
    rw [← hext.2, hyt]
    refine le_of_tendsto (hw'.sub_const x₀).norm ?_
    filter_upwards [hFmem, hFt₀] with s hs hst₀
    exact (hprev' s hs.1 hs.2 hst₀).2.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hM0)

/-- **Theorem 8.24** (forward half): if `‖f(t, x)‖ ≤ p(t)‖x‖ + q(t)` with `p, q ≥ 0` continuous,
then the maximal solution exists on all of `[t₀, ∞) ∩ T`. The book asks `p, q > 0`; only
continuity is used. -/
theorem IsMaximalSolution.forall_ge_mem {t₀ : ℝ} {x₀ : X} {I : Set ℝ}
    (h : IsMaximalSolution T f t₀ x₀ I x) (ht₀ : t₀ ∈ T) {p q : ℝ → ℝ}
    (hp : ContinuousOn p T) (hq : ContinuousOn q T)
    (hgrowth : ∀ t ∈ T, ∀ u, ‖f t u‖ ≤ p t * ‖u‖ + q t) :
    ∀ t ∈ T, t₀ ≤ t → t ∈ I := by
  refine T.induction ht₀ (S := (· ∈ I)) h.2.1
    (fun t ht _ _ hSt ↦ (h.sigma_mem hH hL hreg ht hSt).1) (fun t ht _ _ hSt ↦ ?_) ?_
  · obtain ⟨ε, hε, hεI⟩ := h.isOpen hH hL hreg hB ht hSt
    exact ⟨ε, hε, fun s hs hts hsε ↦ hεI s hs (by rw [abs_of_pos (by linarith)]; linarith)⟩
  intro t ht ht₀t hld hprev
  have hK : IsCompact ((T : Set ℝ) ∩ Icc t₀ t) := isCompact_Icc.inter_left T.isClosed
  obtain ⟨P, hP⟩ := hK.exists_bound_of_continuousOn (hp.mono inter_subset_left)
  obtain ⟨Q, hQ⟩ := hK.exists_bound_of_continuousOn (hq.mono inter_subset_left)
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP t₀ ⟨ht₀, le_rfl, ht₀t.le⟩)
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ t₀ ⟨ht₀, le_rfl, ht₀t.le⟩)
  set δ := 1 / (2 * (P + 1))
  have hδ : 0 < δ := by positivity
  have hδP : δ * P < 1 / 2 := by
    simp only [δ]; rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨r, hr, hrt', hrt⟩ := (T.isLeftDense_iff ht).mp hld (min δ (t - t₀))
    (lt_min hδ (by linarith))
  have hrt₀ : t₀ ≤ r := by linarith [min_le_right δ (t - t₀)]
  have hαδ : t - r < δ := by linarith [min_le_left δ (t - t₀)]
  have hrI : r ∈ I := hprev r hr hrt₀ hrt
  have hmaxr := h.of_mem hL hreg hr hrI
  set b := 2 * δ * (P * ‖x r‖ + Q) + 1
  have hb : 0 < b := by positivity
  set M := P * (‖x r‖ + b) + Q
  have hM0 : 0 ≤ M := by positivity
  have hαM : (t - r) * M < b := by
    have hb_def : δ * (P * ‖x r‖ + Q) = (b - 1) / 2 := by simp only [b]; ring
    calc (t - r) * M ≤ δ * M := mul_le_mul_of_nonneg_right hαδ.le hM0
      _ = δ * (P * ‖x r‖ + Q) + (δ * P) * b := by ring
      _ ≤ (b - 1) / 2 + 1 / 2 * b :=
          add_le_add hb_def.le (mul_le_mul_of_nonneg_right hδP.le hb.le)
      _ < b := by linarith
  have hM : ∀ s ∈ T, r ≤ s → s ≤ r + (t - r) → ∀ u ∈ ball (x r) b, ‖f s u‖ ≤ M := by
    intro s hs hrs hst u hu
    have hsK : s ∈ (T : Set ℝ) ∩ Icc t₀ t := ⟨hs, by linarith, by linarith⟩
    have hu' : ‖u‖ ≤ ‖x r‖ + b := by
      rw [mem_ball, dist_eq_norm] at hu
      calc ‖u‖ = ‖(u - x r) + x r‖ := by abel_nf
        _ ≤ ‖u - x r‖ + ‖x r‖ := norm_add_le _ _
        _ ≤ ‖x r‖ + b := by linarith
    have hps : p s ≤ P := (le_abs_self _).trans (hP s hsK)
    have hqs : q s ≤ Q := (le_abs_self _).trans (hQ s hsK)
    calc ‖f s u‖ ≤ p s * ‖u‖ + q s := hgrowth s hs u
      _ ≤ P * (‖x r‖ + b) + Q :=
          add_le_add (mul_le_mul hps hu' (norm_nonneg _) hP0) hqs
  exact (hmaxr.forward_window hH hB hL hreg hr hM0 hαM hM t ht hrt.le (by linarith)).1

/-- **Theorem 8.24** (backward half, Exercise 8.25): under the linear growth bound the maximal
solution also exists on all of `(-∞, t₀] ∩ T`. Near a right-dense point the graininess is small,
so the backward jumps `w + μ f(s, w) = z` stay bounded. -/
theorem IsMaximalSolution.forall_le_mem {t₀ : ℝ} {x₀ : X} {I : Set ℝ}
    (h : IsMaximalSolution T f t₀ x₀ I x) (ht₀ : t₀ ∈ T) {p q : ℝ → ℝ}
    (hp : ContinuousOn p T) (hq : ContinuousOn q T)
    (hgrowth : ∀ t ∈ T, ∀ u, ‖f t u‖ ≤ p t * ‖u‖ + q t) :
    ∀ t ∈ T, t ≤ t₀ → t ∈ I := by
  refine T.induction_left ht₀ (S := (· ∈ I)) h.2.1
    (fun t ht _ _ hSt ↦ h.rho_mem hH hL hreg ht hSt) (fun t ht _ _ hSt ↦ ?_) ?_
  · obtain ⟨ε, hε, hεI⟩ := h.isOpen hH hL hreg hB ht hSt
    exact ⟨ε, hε, fun s hs hsε hst ↦ hεI s hs (by rw [abs_of_neg (by linarith)]; linarith)⟩
  intro t ht htt₀ hrd hprev
  have hK : IsCompact ((T : Set ℝ) ∩ Icc t t₀) := isCompact_Icc.inter_left T.isClosed
  obtain ⟨P, hP⟩ := hK.exists_bound_of_continuousOn (hp.mono inter_subset_left)
  obtain ⟨Q, hQ⟩ := hK.exists_bound_of_continuousOn (hq.mono inter_subset_left)
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP t ⟨ht, le_rfl, htt₀.le⟩)
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ t ⟨ht, le_rfl, htt₀.le⟩)
  set δ := 1 / (4 * (P + 1))
  have hδ : 0 < δ := by positivity
  have hδP : δ * P < 1 / 4 := by
    simp only [δ]; rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨r, hr, htr, hrt'⟩ := (T.isRightDense_iff ht).mp hrd (min δ (t₀ - t))
    (lt_min hδ (by linarith))
  have hrt₀ : r ≤ t₀ := by linarith [min_le_right δ (t₀ - t)]
  set α := r - t
  have hα0 : 0 ≤ α := by simp only [α]; linarith
  have hαδ : α < δ := by simp only [α]; linarith [min_le_left δ (t₀ - t)]
  have hαP : α * P ≤ 1 / 4 := by nlinarith
  have hrI : r ∈ I := hprev r hr htr hrt₀
  have hmaxr := h.of_mem hL hreg hr hrI
  set c := α * (P * ‖x r‖ + Q)
  have hc : 0 ≤ c := by positivity
  set b := 4 * c + 1
  have hb : 0 < b := by positivity
  set M := P * (‖x r‖ + b) + Q
  have hM0 : 0 ≤ M := by positivity
  have hαM_eq : α * M = c + α * P * b := by simp only [M, c]; ring
  have hαPb : α * P * b ≤ 1 / 4 * b := mul_le_mul_of_nonneg_right hαP hb.le
  have hαM : α * M < b := by linarith
  have hKs : ∀ s ∈ T, r - α ≤ s → s ≤ r → s ∈ (T : Set ℝ) ∩ Icc t t₀ :=
    fun s hs h1 h2 ↦ ⟨hs, by simp only [α] at h1; linarith, by linarith⟩
  have hf : ∀ s ∈ T, r - α ≤ s → s ≤ r → ∀ u, ‖f s u‖ ≤ P * ‖u‖ + Q := fun s hs h1 h2 u ↦
    (hgrowth s hs u).trans (add_le_add (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hP s (hKs s hs h1 h2))) (norm_nonneg _))
      ((le_abs_self _).trans (hQ s (hKs s hs h1 h2))))
  have hM : ∀ s ∈ T, r - α ≤ s → s ≤ r → ∀ u ∈ ball (x r) b, ‖f s u‖ ≤ M := by
    intro s hs h1 h2 u hu
    have hu' : ‖u‖ ≤ ‖x r‖ + b := by
      rw [mem_ball, dist_eq_norm] at hu
      calc ‖u‖ = ‖(u - x r) + x r‖ := by abel_nf
        _ ≤ ‖u - x r‖ + ‖x r‖ := norm_add_le _ _
        _ ≤ ‖x r‖ + b := by linarith
    exact (hf s hs h1 h2 u).trans (add_le_add_left (mul_le_mul_of_nonneg_left hu' hP0) _)
  have hjump : ∀ s ∈ T, r - α ≤ s → s < r → T.IsRightScattered s → ∀ z w : X,
      ‖z - x r‖ ≤ M * (r - T.σ s) → w + T.μ s • f s w = z → w ∈ ball (x r) b := by
    intro s hs h1 h2 _ z w hz hw
    have hσr : T.σ s ≤ r := T.sigma_le_of_lt hr h2
    have hμ : T.μ s ≤ α := by
      have := T.add_mu s; simp only [α] at h1 ⊢; linarith
    have hμ0 := T.mu_nonneg s
    set D := ‖w - x r‖
    have hD0 : 0 ≤ D := norm_nonneg _
    have hfw : ‖f s w‖ ≤ P * D + (P * ‖x r‖ + Q) := by
      have hw' : ‖w‖ ≤ D + ‖x r‖ := by
        calc ‖w‖ = ‖(w - x r) + x r‖ := by abel_nf
          _ ≤ D + ‖x r‖ := norm_add_le _ _
      calc ‖f s w‖ ≤ P * ‖w‖ + Q := hf s hs h1 h2.le w
        _ ≤ P * (D + ‖x r‖) + Q := add_le_add_left (mul_le_mul_of_nonneg_left hw' hP0) _
        _ = _ := by ring
    have hσs : s ≤ T.σ s := T.le_sigma s
    have hrσ : r - T.σ s ≤ α := by simp only [α] at h1 ⊢; linarith
    have hzb : ‖z - x r‖ ≤ α * M :=
      hz.trans (by rw [mul_comm M]; exact mul_le_mul_of_nonneg_right hrσ hM0)
    have hDle : D ≤ α * M + T.μ s * ‖f s w‖ := by
      have : w - x r = (z - x r) - T.μ s • f s w := by rw [← hw]; abel
      calc D = ‖(z - x r) - T.μ s • f s w‖ := by simp only [D]; rw [this]
        _ ≤ ‖z - x r‖ + ‖T.μ s • f s w‖ := norm_sub_le _ _
        _ = ‖z - x r‖ + T.μ s * ‖f s w‖ := by rw [norm_smul, Real.norm_of_nonneg hμ0]
        _ ≤ α * M + T.μ s * ‖f s w‖ := by linarith
    have h3 : T.μ s * ‖f s w‖ ≤ α * P * D + c := by
      calc T.μ s * ‖f s w‖ ≤ α * (P * D + (P * ‖x r‖ + Q)) :=
            mul_le_mul hμ hfw (norm_nonneg _) hα0
        _ = α * P * D + c := by simp only [c]; ring
    have h4 : α * P * D ≤ 1 / 4 * D := mul_le_mul_of_nonneg_right hαP hD0
    rw [mem_ball, dist_eq_norm]
    show D < b
    have hb' : c = (b - 1) / 4 := by simp only [b]; ring
    linarith
  exact (hmaxr.backward_window hH hB hL hreg hr hM0 hαM hM hjump t ht
    (by simp only [α]; linarith) htr.le).1

/-- **Theorem 8.24**: if `‖f(t, x)‖ ≤ p(t)‖x‖ + q(t)` with `p, q` continuous, every solution
exists on all of `T`: the maximal interval contains `T`. -/
theorem IsMaximalSolution.forall_mem {t₀ : ℝ} {x₀ : X} {I : Set ℝ}
    (h : IsMaximalSolution T f t₀ x₀ I x) (ht₀ : t₀ ∈ T) {p q : ℝ → ℝ}
    (hp : ContinuousOn p T) (hq : ContinuousOn q T)
    (hgrowth : ∀ t ∈ T, ∀ u, ‖f t u‖ ≤ p t * ‖u‖ + q t) : ∀ t ∈ T, t ∈ I := fun t ht ↦ by
  rcases le_total t₀ t with h1 | h1
  · exact h.forall_ge_mem hH hB hL hreg ht₀ hp hq hgrowth t ht h1
  · exact h.forall_le_mem hH hB hL hreg ht₀ hp hq hgrowth t ht h1

end Window

end TimeScale.Nonlinear
