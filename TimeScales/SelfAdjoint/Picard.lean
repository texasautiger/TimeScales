/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.Basic

/-!
# A linear first order system in integral form (auxiliary to Theorem 4.5)

We study the system `u^Δ = c₁ v`, `v^Δ = c₂ u + c₃ v + f` with rd-continuous coefficients,
written as the integral equations
`u(t) = u(a) + ∫_a^t c₁ v Δs`, `v(t) = v(a) + ∫_a^t (c₂ u + c₃ v + f) Δs` for `t ≥ a`.

## Main statements

* `TimeScale.SelfAdjoint.IntSol.eq_zero_fwd`, `TimeScale.SelfAdjoint.IntSol.eq_zero_bwd`:
  uniqueness forward and backward
  (the backward direction needs `1 + μ c₃ - μ² c₁ c₂ ≠ 0`).
* `TimeScale.SelfAdjoint.exists_intSol`: existence forward from `a`, by Picard iteration in the
  weighted norm
  `sup |X(t)| / e_{2K}(t, a)`.

The integral form is used (instead of `Δ`-derivatives) because a solution constructed forward
from a left-dense point `a` only has a one-sided derivative there.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

variable {T : TimeScale} {c₁ c₂ c₃ f : ℝ → ℝ}

/-- `(u, v)` solves the system in integral form forward from `a`. -/
def IntSol (T : TimeScale) (c₁ c₂ c₃ f : ℝ → ℝ) (a : ℝ) (u v : ℝ → ℝ) : Prop :=
  ContinuousOn u (T : Set ℝ) ∧ ContinuousOn v (T : Set ℝ) ∧ ∀ t ∈ T, a ≤ t →
    u t = u a + T.deltaIntegral (fun s ↦ c₁ s * v s) a t ∧
    v t = v a + T.deltaIntegral (fun s ↦ c₂ s * u s + c₃ s * v s + f s) a t

/-- Standing hypotheses on the coefficients. -/
structure SysCoeffs (T : TimeScale) (c₁ c₂ c₃ f : ℝ → ℝ) : Prop where
  h₁ : T.IsRdContinuous c₁
  h₂ : T.IsRdContinuous c₂
  h₃ : T.IsRdContinuous c₃
  hf : T.IsRdContinuous f

theorem SysCoeffs.rd₁ (hc : SysCoeffs T c₁ c₂ c₃ f) {v : ℝ → ℝ}
    (hv : ContinuousOn v (T : Set ℝ)) : T.IsRdContinuous (fun s ↦ c₁ s * v s) :=
  hc.h₁.mul (IsRdContinuous.of_continuousOn hv)

theorem SysCoeffs.rd₂ (hc : SysCoeffs T c₁ c₂ c₃ f) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (T : Set ℝ)) (hv : ContinuousOn v (T : Set ℝ)) :
    T.IsRdContinuous (fun s ↦ c₂ s * u s + c₃ s * v s + f s) :=
  ((hc.h₂.mul (IsRdContinuous.of_continuousOn hu)).add
    (hc.h₃.mul (IsRdContinuous.of_continuousOn hv))).add hc.hf

theorem SysCoeffs.homogeneous (hc : SysCoeffs T c₁ c₂ c₃ f) :
    SysCoeffs T c₁ c₂ c₃ (fun _ ↦ 0) :=
  ⟨hc.h₁, hc.h₂, hc.h₃, isRdContinuous_const T 0⟩

/-- An integral solution from `a` is one from any later `a'`. -/
theorem IntSol.rebase (hc : SysCoeffs T c₁ c₂ c₃ f) {a a' : ℝ} {u v : ℝ → ℝ}
    (h : IntSol T c₁ c₂ c₃ f a u v) (ha : a ∈ T) (ha' : a' ∈ T) (haa' : a ≤ a') :
    IntSol T c₁ c₂ c₃ f a' u v := by
  refine ⟨h.1, h.2.1, fun t ht ha't ↦ ?_⟩
  obtain ⟨e1, e2⟩ := h.2.2 t ht (haa'.trans ha't)
  obtain ⟨e1', e2'⟩ := h.2.2 a' ha' haa'
  have i1 := T.deltaIntegral_add_adjacent (hc.rd₁ h.2.1) ha ha' ht
  have i2 := T.deltaIntegral_add_adjacent (hc.rd₂ h.1 h.2.1) ha ha' ht
  constructor
  · rw [e1, e1', ← i1]; ring
  · rw [e2, e2', ← i2]; ring

/-- The jump relation at a point `t ≥ a`. -/
theorem IntSol.sigma (hc : SysCoeffs T c₁ c₂ c₃ f) {a : ℝ} {u v : ℝ → ℝ}
    (h : IntSol T c₁ c₂ c₃ f a u v) (ha : a ∈ T) {t : ℝ} (ht : t ∈ T) (hat : a ≤ t) :
    u (T.σ t) = u t + T.μ t * (c₁ t * v t) ∧
      v (T.σ t) = v t + T.μ t * (c₂ t * u t + c₃ t * v t + f t) := by
  have h' := h.rebase hc ha ht hat
  obtain ⟨e1, e2⟩ := h'.2.2 (T.σ t) (T.sigma_mem ht) (T.le_sigma t)
  rw [T.deltaIntegral_sigma _ ht, smul_eq_mul] at e1 e2
  exact ⟨e1, e2⟩

/-- Linear combinations of integral solutions. -/
theorem IntSol.linear_comb {f' : ℝ → ℝ} (hc : SysCoeffs T c₁ c₂ c₃ f)
    (hc' : SysCoeffs T c₁ c₂ c₃ f') {a : ℝ} (ha : a ∈ T) {u v u' v' : ℝ → ℝ}
    (h : IntSol T c₁ c₂ c₃ f a u v) (h' : IntSol T c₁ c₂ c₃ f' a u' v') (α β : ℝ) :
    IntSol T c₁ c₂ c₃ (fun s ↦ α * f s + β * f' s) a (fun s ↦ α * u s + β * u' s)
      (fun s ↦ α * v s + β * v' s) := by
  refine ⟨(continuousOn_const.mul h.1).add (continuousOn_const.mul h'.1),
    (continuousOn_const.mul h.2.1).add (continuousOn_const.mul h'.2.1), fun t ht hat ↦ ?_⟩
  obtain ⟨e1, e2⟩ := h.2.2 t ht hat
  obtain ⟨e1', e2'⟩ := h'.2.2 t ht hat
  have l1 := T.deltaIntegral_add ((hc.rd₁ h.2.1).const_mul α)
    ((hc'.rd₁ h'.2.1).const_mul β) ha ht
  have l2 := T.deltaIntegral_add ((hc.rd₂ h.1 h.2.1).const_mul α)
    ((hc'.rd₂ h'.1 h'.2.1).const_mul β) ha ht
  rw [T.deltaIntegral_const_mul, T.deltaIntegral_const_mul] at l1 l2
  constructor
  · have : (fun s ↦ c₁ s * (α * v s + β * v' s)) =
        fun s ↦ α * (c₁ s * v s) + β * (c₁ s * v' s) := by funext s; ring
    beta_reduce
    rw [this, l1, e1, e1']
    ring
  · have : (fun s ↦ c₂ s * (α * u s + β * u' s) + c₃ s * (α * v s + β * v' s) +
        (α * f s + β * f' s)) = fun s ↦ α * (c₂ s * u s + c₃ s * v s + f s) +
          β * (c₂ s * u' s + c₃ s * v' s + f' s) := by funext s; ring
    beta_reduce
    rw [this, l2, e2, e2']
    ring

/-- The difference of two integral solutions solves the homogeneous system. -/
theorem IntSol.sub (hc : SysCoeffs T c₁ c₂ c₃ f) {a : ℝ} (ha : a ∈ T) {u v u' v' : ℝ → ℝ}
    (h : IntSol T c₁ c₂ c₃ f a u v) (h' : IntSol T c₁ c₂ c₃ f a u' v') :
    IntSol T c₁ c₂ c₃ (fun _ ↦ 0) a (fun s ↦ u s - u' s) (fun s ↦ v s - v' s) := by
  have H := h.linear_comb hc hc ha h' 1 (-1)
  have e0 : (fun s ↦ 1 * f s + -1 * f s) = fun _ ↦ (0 : ℝ) := by funext s; ring
  have eu : (fun s ↦ 1 * u s + -1 * u' s) = fun s ↦ u s - u' s := by funext s; ring
  have ev : (fun s ↦ 1 * v s + -1 * v' s) = fun s ↦ v s - v' s := by funext s; ring
  rwa [e0, eu, ev] at H

/-! ### Local estimates -/

/-- Norm of the pair. -/
noncomputable def pnorm (u v : ℝ → ℝ) (t : ℝ) : ℝ := max |u t| |v t|

theorem continuousOn_pnorm {S : Set ℝ} {u v : ℝ → ℝ} (hu : ContinuousOn u S)
    (hv : ContinuousOn v S) : ContinuousOn (pnorm u v) S :=
  fun x hx ↦ ((hu x hx).abs).max ((hv x hx).abs)

/-- The increment of a homogeneous integral solution over `[s, t]` is bounded by
`K (t - s) N`, where `N` bounds the pair on `[s, t)`. -/
theorem IntSol.incr_le (hc : SysCoeffs T c₁ c₂ c₃ (fun _ ↦ 0)) {a : ℝ} {u v : ℝ → ℝ}
    (h : IntSol T c₁ c₂ c₃ (fun _ ↦ 0) a u v) (ha : a ∈ T) {s t K N : ℝ} (hs : s ∈ T)
    (ht : t ∈ T) (has : a ≤ s) (hst : s ≤ t) (hK : 0 ≤ K)
    (hb₁ : ∀ r ∈ T, s ≤ r → r < t → |c₁ r| ≤ K)
    (hb₂ : ∀ r ∈ T, s ≤ r → r < t → |c₂ r| + |c₃ r| ≤ K)
    (hN : ∀ r ∈ T, s ≤ r → r < t → pnorm u v r ≤ N) :
    |u t - u s| ≤ K * N * (t - s) ∧ |v t - v s| ≤ K * N * (t - s) := by
  have h' := h.rebase hc ha hs has
  obtain ⟨e1, e2⟩ := h'.2.2 t ht hst
  have hN0 : ∀ r ∈ T, s ≤ r → r < t → 0 ≤ N := fun r hr hsr hrt ↦
    (le_max_left _ _).trans' (abs_nonneg _) |>.trans (hN r hr hsr hrt)
  constructor
  · rw [e1, add_sub_cancel_left, ← Real.norm_eq_abs]
    refine T.norm_deltaIntegral_le_of_norm_le (M := K * N) hs ht hst fun r ⟨hr, hsr, hrt⟩ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hb₁ r hr hsr hrt) ((le_max_right _ _).trans (hN r hr hsr hrt))
      (abs_nonneg _) hK
  · rw [e2, add_sub_cancel_left, ← Real.norm_eq_abs]
    refine T.norm_deltaIntegral_le_of_norm_le (M := K * N) hs ht hst fun r ⟨hr, hsr, hrt⟩ ↦ ?_
    simp only [Real.norm_eq_abs, add_zero]
    have hu := (le_max_left _ _).trans (hN r hr hsr hrt)
    have hv := (le_max_right _ _).trans (hN r hr hsr hrt)
    calc |c₂ r * u r + c₃ r * v r| ≤ |c₂ r| * |u r| + |c₃ r| * |v r| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |c₂ r| * N + |c₃ r| * N := by gcongr
      _ = (|c₂ r| + |c₃ r|) * N := by ring
      _ ≤ K * N := mul_le_mul_of_nonneg_right (hb₂ r hr hsr hrt) (hN0 r hr hsr hrt)

/-- Local forward estimate: a homogeneous integral solution vanishing at `s` vanishes on
`[s, t]` when `K (t - s) < 1`. -/
theorem IntSol.eq_zero_local_fwd (hc : SysCoeffs T c₁ c₂ c₃ (fun _ ↦ 0)) {a : ℝ}
    {u v : ℝ → ℝ} (h : IntSol T c₁ c₂ c₃ (fun _ ↦ 0) a u v) (ha : a ∈ T) {s t K : ℝ}
    (hs : s ∈ T) (ht : t ∈ T) (has : a ≤ s) (hst : s ≤ t) (hK : 0 ≤ K)
    (hKst : K * (t - s) < 1)
    (hb₁ : ∀ r ∈ T, s ≤ r → r < t → |c₁ r| ≤ K)
    (hb₂ : ∀ r ∈ T, s ≤ r → r < t → |c₂ r| + |c₃ r| ≤ K) (hu0 : u s = 0) (hv0 : v s = 0) :
    u t = 0 ∧ v t = 0 := by
  set S : Set ℝ := Icc s t ∩ (T : Set ℝ)
  have hS : IsCompact S := isCompact_Icc.inter_right T.isClosed
  have hne : S.Nonempty := ⟨s, ⟨le_rfl, hst⟩, hs⟩
  obtain ⟨c, hcS, hmax⟩ := hS.exists_isMaxOn hne
    ((continuousOn_pnorm h.1 h.2.1).mono inter_subset_right)
  have hle : ∀ r ∈ S, pnorm u v r ≤ pnorm u v c := fun r hr ↦ hmax hr
  have hinc := h.incr_le hc ha hs hcS.2 has hcS.1.1 hK
    (fun r hr hsr hrc ↦ hb₁ r hr hsr (hrc.trans_le hcS.1.2))
    (fun r hr hsr hrc ↦ hb₂ r hr hsr (hrc.trans_le hcS.1.2))
    (N := pnorm u v c) (fun r hr hsr hrc ↦ hle r ⟨⟨hsr, hrc.le.trans hcS.1.2⟩, hr⟩)
  rw [hu0, sub_zero] at hinc
  rw [hv0, sub_zero] at hinc
  have hN0 : 0 ≤ pnorm u v c := (abs_nonneg _).trans (le_max_left _ _)
  have hcs : c - s ≤ t - s := by linarith [hcS.1.2]
  have h1 : pnorm u v c ≤ K * pnorm u v c * (t - s) :=
    (max_le hinc.1 hinc.2).trans (mul_le_mul_of_nonneg_left hcs (mul_nonneg hK hN0))
  have h2 : pnorm u v c = 0 := by nlinarith
  have h3 := (hle t ⟨⟨hst, le_rfl⟩, ht⟩).trans h2.le
  exact ⟨abs_nonpos_iff.mp ((le_max_left _ _).trans h3),
    abs_nonpos_iff.mp ((le_max_right _ _).trans h3)⟩

/-- Local backward estimate. -/
theorem IntSol.eq_zero_local_bwd (hc : SysCoeffs T c₁ c₂ c₃ (fun _ ↦ 0)) {a : ℝ}
    {u v : ℝ → ℝ} (h : IntSol T c₁ c₂ c₃ (fun _ ↦ 0) a u v) (ha : a ∈ T) {s t K : ℝ}
    (hs : s ∈ T) (ht : t ∈ T) (has : a ≤ s) (hst : s ≤ t) (hK : 0 ≤ K)
    (hKst : K * (t - s) < 1)
    (hb₁ : ∀ r ∈ T, s ≤ r → r < t → |c₁ r| ≤ K)
    (hb₂ : ∀ r ∈ T, s ≤ r → r < t → |c₂ r| + |c₃ r| ≤ K) (hu0 : u t = 0) (hv0 : v t = 0) :
    u s = 0 ∧ v s = 0 := by
  set S : Set ℝ := Icc s t ∩ (T : Set ℝ)
  have hS : IsCompact S := isCompact_Icc.inter_right T.isClosed
  have hne : S.Nonempty := ⟨s, ⟨le_rfl, hst⟩, hs⟩
  obtain ⟨c, hcS, hmax⟩ := hS.exists_isMaxOn hne
    ((continuousOn_pnorm h.1 h.2.1).mono inter_subset_right)
  have hle : ∀ r ∈ S, pnorm u v r ≤ pnorm u v c := fun r hr ↦ hmax hr
  have hinc := h.incr_le hc ha hcS.2 ht (has.trans hcS.1.1) hcS.1.2 hK
    (fun r hr hcr hrt ↦ hb₁ r hr (hcS.1.1.trans hcr) hrt)
    (fun r hr hcr hrt ↦ hb₂ r hr (hcS.1.1.trans hcr) hrt)
    (N := pnorm u v c) (fun r hr hcr hrt ↦ hle r ⟨⟨hcS.1.1.trans hcr, hrt.le⟩, hr⟩)
  rw [hu0, zero_sub, abs_neg] at hinc
  rw [hv0, zero_sub, abs_neg] at hinc
  have hN0 : 0 ≤ pnorm u v c := (abs_nonneg _).trans (le_max_left _ _)
  have hcs : t - c ≤ t - s := by linarith [hcS.1.1]
  have h1 : pnorm u v c ≤ K * pnorm u v c * (t - s) :=
    (max_le hinc.1 hinc.2).trans (mul_le_mul_of_nonneg_left hcs (mul_nonneg hK hN0))
  have h2 : pnorm u v c = 0 := by nlinarith
  have h3 := (hle s ⟨⟨le_rfl, hst⟩, hs⟩).trans h2.le
  exact ⟨abs_nonpos_iff.mp ((le_max_left _ _).trans h3),
    abs_nonpos_iff.mp ((le_max_right _ _).trans h3)⟩

theorem small_K' {K : ℝ} (hK : 0 < K) {x : ℝ} (hx : x < 1 / (2 * K)) : K * x < 1 := by
  have h := mul_lt_mul_of_pos_left hx hK
  rw [show K * (1 / (2 * K)) = 1 / 2 by field_simp] at h
  linarith

theorem eq_zero_of_eventually'' {g : ℝ → ℝ} {X : Set ℝ} {t : ℝ}
    (hg : ContinuousWithinAt g (T : Set ℝ) t) (hne : (𝓝[(T : Set ℝ) ∩ X] t).NeBot)
    (hev : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ X] t, g s = 0) : g t = 0 :=
  tendsto_nhds_unique ((hg.mono inter_subset_left).tendsto)
    (tendsto_const_nhds.congr' (hev.mono fun _ hs ↦ hs.symm))

/-! ### Uniqueness -/

/-- Forward uniqueness: a homogeneous integral solution vanishing at `s₀ ≥ a` vanishes on
`[s₀, ∞)`. -/
theorem IntSol.eq_zero_fwd (hc : SysCoeffs T c₁ c₂ c₃ (fun _ ↦ 0)) {a : ℝ} {u v : ℝ → ℝ}
    (h : IntSol T c₁ c₂ c₃ (fun _ ↦ 0) a u v) (ha : a ∈ T) {s₀ : ℝ} (hs₀ : s₀ ∈ T)
    (has₀ : a ≤ s₀) (hu0 : u s₀ = 0) (hv0 : v s₀ = 0) :
    ∀ t ∈ T, s₀ ≤ t → u t = 0 ∧ v t = 0 := by
  refine T.induction hs₀ ⟨hu0, hv0⟩ ?_ ?_ ?_
  · intro t htT hs₀t _ hS
    obtain ⟨e1, e2⟩ := h.sigma hc ha htT (has₀.trans hs₀t)
    rw [e1, e2, hS.1, hS.2]
    simp
  · intro t htT hs₀t hrd hS
    have hσ := hrd.sigma_eq
    have hc1 := (hc.h₁.continuousWithinAt_of_sigma_eq t htT hσ).abs
    have hc2 := (hc.h₂.continuousWithinAt_of_sigma_eq t htT hσ).abs
    have hc3 := (hc.h₃.continuousWithinAt_of_sigma_eq t htT hσ).abs
    have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t,
        |c₁ s| < |c₁ t| + 1 ∧ |c₂ s| < |c₂ t| + 1 ∧ |c₃ s| < |c₃ t| + 1 :=
      (hc1.eventually (gt_mem_nhds (lt_add_one _))).and
        ((hc2.eventually (gt_mem_nhds (lt_add_one _))).and
          (hc3.eventually (gt_mem_nhds (lt_add_one _))))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set K := (|c₁ t| + 1) + (|c₂ t| + 1) + (|c₃ t| + 1) with hK
    have hKpos : 0 < K := by positivity
    refine ⟨min δ (1 / (2 * K)), by positivity, fun s hsT hts hst ↦ ?_⟩
    have hd1 := min_le_left δ (1 / (2 * K))
    have hd2 := min_le_right δ (1 / (2 * K))
    have hb : ∀ r ∈ T, t ≤ r → r < s →
        |c₁ r| < |c₁ t| + 1 ∧ |c₂ r| < |c₂ t| + 1 ∧ |c₃ r| < |c₃ t| + 1 := by
      intro r hr htr hrs
      refine hball ?_ hr
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    exact h.eq_zero_local_fwd hc ha htT hsT (has₀.trans hs₀t) hts.le hKpos.le
      (small_K' hKpos (by linarith))
      (fun r hr htr hrs ↦ by
        have := hb r hr htr hrs
        linarith [abs_nonneg (c₂ t), abs_nonneg (c₃ t)])
      (fun r hr htr hrs ↦ by
        have := hb r hr htr hrs
        linarith [abs_nonneg (c₁ t)])
      hS.1 hS.2
  · intro t htT hs₀t hld hS
    have hne := (T.isLeftDense_iff_nhdsWithin_Iio_neBot htT).mp hld
    have hev : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Iio t] t, u s = 0 ∧ v s = 0 := by
      filter_upwards [(eventually_gt_nhds hs₀t).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs hsmem
      exact hS s hsmem.1 hs.le hsmem.2
    exact ⟨eq_zero_of_eventually'' (h.1 t htT) hne (hev.mono fun _ h ↦ h.1),
      eq_zero_of_eventually'' (h.2.1 t htT) hne (hev.mono fun _ h ↦ h.2)⟩

/-- Backward uniqueness: a homogeneous integral solution vanishing at `t₀ ≥ a` vanishes on
`[a, t₀]`, provided `1 + μ c₃ - μ² c₁ c₂ ≠ 0`. -/
theorem IntSol.eq_zero_bwd (hc : SysCoeffs T c₁ c₂ c₃ (fun _ ↦ 0)) {a : ℝ} {u v : ℝ → ℝ}
    (h : IntSol T c₁ c₂ c₃ (fun _ ↦ 0) a u v) (ha : a ∈ T)
    (hreg : ∀ s ∈ T, 1 + T.μ s * c₃ s - T.μ s ^ 2 * c₁ s * c₂ s ≠ 0) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) (hu0 : u t₀ = 0) (hv0 : v t₀ = 0) :
    ∀ t ∈ T, a ≤ t → t ≤ t₀ → u t = 0 ∧ v t = 0 := by
  suffices H : ∀ t ∈ T, t ≤ t₀ → (a ≤ t → u t = 0 ∧ v t = 0) from
    fun t ht hat htt₀ ↦ H t ht htt₀ hat
  refine T.induction_left ht₀ (fun _ ↦ ⟨hu0, hv0⟩) ?_ ?_ ?_
  · intro t htT htt₀ hls hS har
    have hrT : T.ρ t ∈ T := T.rho_mem htT
    have hrt : T.ρ t < t := hls.rho_lt
    have hσr : T.σ (T.ρ t) = t := T.sigma_rho_of_isLeftScattered hls
    obtain ⟨hut, hvt⟩ := hS (har.trans hrt.le)
    obtain ⟨e1, e2⟩ := h.sigma hc ha hrT har
    rw [hσr, hut] at e1
    rw [hσr, hvt, add_zero] at e2
    have hd := hreg _ hrT
    set r := T.ρ t
    have hvr : v r * (1 + T.μ r * c₃ r - T.μ r ^ 2 * c₁ r * c₂ r) = 0 := by
      linear_combination -e2 + T.μ r * c₂ r * e1
    have hv : v r = 0 := (mul_eq_zero.mp hvr).resolve_right hd
    refine ⟨?_, hv⟩
    rw [hv] at e1
    linear_combination -e1
  · intro t htT htt₀ hld hS
    obtain ⟨l1, hl1⟩ := hc.h₁.exists_left_limit t hld
    obtain ⟨l2, hl2⟩ := hc.h₂.exists_left_limit t hld
    obtain ⟨l3, hl3⟩ := hc.h₃.exists_left_limit t hld
    have hev : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Iio t] t,
        |c₁ s| < |l1| + 1 ∧ |c₂ s| < |l2| + 1 ∧ |c₃ s| < |l3| + 1 :=
      (hl1.abs.eventually (gt_mem_nhds (lt_add_one _))).and
        ((hl2.abs.eventually (gt_mem_nhds (lt_add_one _))).and
          (hl3.abs.eventually (gt_mem_nhds (lt_add_one _))))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set K := (|l1| + 1) + (|l2| + 1) + (|l3| + 1) with hK
    have hKpos : 0 < K := by positivity
    refine ⟨min δ (1 / (2 * K)), by positivity, fun s hsT hts hst has ↦ ?_⟩
    have hd1 := min_le_left δ (1 / (2 * K))
    have hd2 := min_le_right δ (1 / (2 * K))
    obtain ⟨hut, hvt⟩ := hS (has.trans hst.le)
    have hb : ∀ r ∈ T, s ≤ r → r < t →
        |c₁ r| < |l1| + 1 ∧ |c₂ r| < |l2| + 1 ∧ |c₃ r| < |l3| + 1 := by
      intro r hr hsr hrt
      refine hball ?_ ⟨hr, hrt⟩
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    exact h.eq_zero_local_bwd hc ha hsT htT has hst.le hKpos.le
      (small_K' hKpos (by linarith))
      (fun r hr hsr hrt ↦ by
        have := hb r hr hsr hrt
        linarith [abs_nonneg l2, abs_nonneg l3])
      (fun r hr hsr hrt ↦ by
        have := hb r hr hsr hrt
        linarith [abs_nonneg l1])
      hut hvt
  · intro t htT htt₀ hrd hS hat
    have hne := (T.isRightDense_iff_nhdsWithin_Ioi_neBot htT).mp hrd
    have hev : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi t] t, u s = 0 ∧ v s = 0 := by
      filter_upwards [(eventually_lt_nhds htt₀).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs hsmem
      exact hS s hsmem.1 hsmem.2 hs.le (hat.trans hsmem.2.le)
    exact ⟨eq_zero_of_eventually'' (h.1 t htT) hne (hev.mono fun _ h ↦ h.1),
      eq_zero_of_eventually'' (h.2.1 t htT) hne (hev.mono fun _ h ↦ h.2)⟩

/-! ### Existence: Picard iteration -/

/-- A real sequence with `|d n| ≤ C / 2ⁿ` is summable, with tails bounded by `2C / 2ⁿ`. -/
theorem summable_tail_le {d : ℕ → ℝ} {C : ℝ} (hd : ∀ n, |d n| ≤ C / 2 ^ n) :
    Summable d ∧ ∀ n, |∑' k, d k - ∑ k ∈ Finset.range n, d k| ≤ 2 * C / 2 ^ n := by
  have hpow : ∀ n : ℕ, C / 2 ^ n = C * (1 / 2) ^ n := fun n ↦ by
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hg : Summable (fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ n) := summable_geometric_two.mul_left C
  have hs : Summable d := hg.of_norm_bounded fun n ↦ by
    rw [Real.norm_eq_abs, ← hpow]; exact hd n
  refine ⟨hs, fun n ↦ ?_⟩
  have htail := hs.sum_add_tsum_nat_add n
  have hsn : Summable (fun k ↦ d (k + n)) := (summable_nat_add_iff n).mpr hs
  have hgn : Summable (fun k : ℕ ↦ C / 2 ^ n * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left _
  rw [← htail, add_sub_cancel_left]
  have hnorm : Summable (fun k ↦ ‖d (k + n)‖) := hgn.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ by
      rw [Real.norm_eq_abs]
      refine (hd (k + n)).trans (le_of_eq ?_)
      rw [hpow, hpow, pow_add]; ring
  calc |∑' k, d (k + n)| = ‖∑' k, d (k + n)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖d (k + n)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, C / 2 ^ n * (1 / 2 : ℝ) ^ k := by
        refine hnorm.tsum_le_tsum (fun k ↦ ?_) hgn
        rw [Real.norm_eq_abs]
        refine (hd (k + n)).trans (le_of_eq ?_)
        rw [hpow, hpow, pow_add]; ring
    _ = 2 * C / 2 ^ n := by rw [tsum_mul_left, tsum_geometric_two]; ring

/-- The Picard iterates for the system, started at `a` with data `(ua, va)`, and frozen to the
left of `a`. -/
noncomputable def picard (T : TimeScale) (c₁ c₂ c₃ f : ℝ → ℝ) (a ua va : ℝ) :
    ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun _ ↦ ua, fun _ ↦ va)
  | n + 1 =>
    (fun t ↦ ua + T.deltaIntegral (fun s ↦ c₁ s * (picard T c₁ c₂ c₃ f a ua va n).2 s) a
        (max t a),
     fun t ↦ va + T.deltaIntegral (fun s ↦ c₂ s * (picard T c₁ c₂ c₃ f a ua va n).1 s +
        c₃ s * (picard T c₁ c₂ c₃ f a ua va n).2 s + f s) a (max t a))

section Picard

variable {a ua va : ℝ}

local notation "P" => picard T c₁ c₂ c₃ f a ua va

theorem continuousOn_deltaIntegral_max {g : ℝ → ℝ} (hg : T.IsRdContinuous g) (ha : a ∈ T) :
    ContinuousOn (fun t ↦ T.deltaIntegral g a (max t a)) (T : Set ℝ) := by
  have hF : ContinuousOn (fun t ↦ T.deltaIntegral g a t) (T : Set ℝ) := fun t ht ↦
    (T.hasDeltaDerivAt_deltaIntegral hg ha ht).continuousWithinAt ht
  refine hF.comp (continuous_id.max continuous_const).continuousOn fun t ht ↦ ?_
  rcases max_choice t a with h | h <;> simp only [h] <;> assumption

theorem picard_continuousOn (hc : SysCoeffs T c₁ c₂ c₃ f) (ha : a ∈ T) (n : ℕ) :
    ContinuousOn (P n).1 (T : Set ℝ) ∧ ContinuousOn (P n).2 (T : Set ℝ) := by
  induction n with
  | zero => exact ⟨continuousOn_const, continuousOn_const⟩
  | succ n ih =>
    exact ⟨continuousOn_const.add (continuousOn_deltaIntegral_max (hc.rd₁ ih.2) ha),
      continuousOn_const.add (continuousOn_deltaIntegral_max (hc.rd₂ ih.1 ih.2) ha)⟩

theorem picard_of_le (n : ℕ) {t : ℝ} (hta : t ≤ a) : (P n).1 t = ua ∧ (P n).2 t = va := by
  cases n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n =>
    constructor <;> simp [picard, max_eq_right hta]

theorem picard_succ_eq (n : ℕ) {t : ℝ} (hat : a ≤ t) :
    (P (n + 1)).1 t = ua + T.deltaIntegral (fun s ↦ c₁ s * (P n).2 s) a t ∧
      (P (n + 1)).2 t = va + T.deltaIntegral
        (fun s ↦ c₂ s * (P n).1 s + c₃ s * (P n).2 s + f s) a t := by
  constructor <;> simp only [picard, max_eq_left hat]

/-- Successive differences of the iterates. -/
theorem picard_diff_succ (hc : SysCoeffs T c₁ c₂ c₃ f) (ha : a ∈ T) (n : ℕ) {t : ℝ}
    (ht : t ∈ T) (hat : a ≤ t) :
    (P (n + 2)).1 t - (P (n + 1)).1 t =
        T.deltaIntegral (fun s ↦ c₁ s * ((P (n + 1)).2 s - (P n).2 s)) a t ∧
      (P (n + 2)).2 t - (P (n + 1)).2 t =
        T.deltaIntegral (fun s ↦ c₂ s * ((P (n + 1)).1 s - (P n).1 s) +
          c₃ s * ((P (n + 1)).2 s - (P n).2 s)) a t := by
  obtain ⟨h1, h2⟩ := picard_continuousOn hc ha (n + 1)
  obtain ⟨g1, g2⟩ := picard_continuousOn hc ha n
  obtain ⟨e1, e2⟩ := picard_succ_eq (T := T) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (f := f)
    (ua := ua) (va := va) (n + 1) hat
  obtain ⟨e1', e2'⟩ := picard_succ_eq (T := T) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (f := f)
    (ua := ua) (va := va) n hat
  rw [e1, e2, e1', e2', add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
    ← T.deltaIntegral_sub (hc.rd₁ h2) (hc.rd₁ g2) ha ht,
    ← T.deltaIntegral_sub (hc.rd₂ h1 h2) (hc.rd₂ g1 g2) ha ht]
  constructor
  · congr 1; funext s; ring
  · congr 1; funext s; ring

/-! The weight `w(t) = e_{2K}(t, a)`. -/

theorem weight_props {K : ℝ} (hK : 0 < K) (ha : a ∈ T) :
    (∀ t ∈ T, 0 < T.deltaExpReal (fun _ ↦ 2 * K) t a) ∧
    ContinuousOn (fun t ↦ T.deltaExpReal (fun _ ↦ 2 * K) t a) (T : Set ℝ) ∧
    (∀ t ∈ T, T.deltaIntegral (fun s ↦ K * T.deltaExpReal (fun _ ↦ 2 * K) s a) a t =
      (T.deltaExpReal (fun _ ↦ 2 * K) t a - 1) / 2) ∧
    (∀ t ∈ T, a ≤ t → 1 ≤ T.deltaExpReal (fun _ ↦ 2 * K) t a) := by
  set w := fun t ↦ T.deltaExpReal (fun _ ↦ 2 * K) t a with hw
  have hpos : T.IsPosRegressive (fun _ ↦ 2 * K) :=
    ⟨isRdContinuous_const T _, fun t _ ↦ by have := T.mu_nonneg t; positivity⟩
  have hreg := hpos.isRegressive
  have hcont : ContinuousOn w (T : Set ℝ) := T.continuousOn_deltaExpReal hreg ha
  have hrd : T.IsRdContinuous (fun s ↦ K * w s) :=
    (IsRdContinuous.of_continuousOn hcont).const_mul K
  have hint : ∀ t ∈ T, T.deltaIntegral (fun s ↦ K * w s) a t = (w t - 1) / 2 := by
    intro t ht
    rw [T.deltaIntegral_eq_sub_of_hasDeltaDerivAt (F := fun s ↦ 1 / 2 * w s) hrd
      (fun s hs ↦ ?_) ha ht]
    · simp only [hw, T.deltaExpReal_self]; ring
    · have := (T.hasDeltaDerivAt_deltaExpReal hreg ha (T.kappa_subset hs)).const_mul (1 / 2)
      convert this using 1
      ring
  refine ⟨fun t ht ↦ T.deltaExpReal_pos hpos ht ha, hcont, hint, fun t ht hat ↦ ?_⟩
  have h0 : T.deltaIntegral (fun _ ↦ (0 : ℝ)) a t ≤ T.deltaIntegral (fun s ↦ K * w s) a t :=
    T.deltaIntegral_mono (isRdContinuous_const T 0) hrd ha ht hat fun s hs ↦
      (mul_pos hK (T.deltaExpReal_pos hpos hs.1 ha)).le
  rw [T.deltaIntegral_const ha ht, smul_zero, hint t ht] at h0
  change 1 ≤ w t
  linarith

/-- The weighted estimate for the differences of the iterates on `[a, b]`. -/
theorem picard_diff_le (hc : SysCoeffs T c₁ c₂ c₃ f) (ha : a ∈ T) {b K M : ℝ} (hK : 0 < K)
    (hb₁ : ∀ r ∈ T, a ≤ r → r ≤ b → |c₁ r| ≤ K)
    (hb₂ : ∀ r ∈ T, a ≤ r → r ≤ b → |c₂ r| + |c₃ r| ≤ K)
    (hM : ∀ r ∈ T, a ≤ r → r ≤ b →
      |(P 1).1 r - (P 0).1 r| ≤ M ∧ |(P 1).2 r - (P 0).2 r| ≤ M) (n : ℕ) :
    ∀ t ∈ T, a ≤ t → t ≤ b →
      |(P (n + 1)).1 t - (P n).1 t| ≤ M * T.deltaExpReal (fun _ ↦ 2 * K) t a / 2 ^ n ∧
      |(P (n + 1)).2 t - (P n).2 t| ≤ M * T.deltaExpReal (fun _ ↦ 2 * K) t a / 2 ^ n := by
  obtain ⟨wpos, wcont, wint, wge⟩ := weight_props (T := T) hK ha
  set w := fun t ↦ T.deltaExpReal (fun _ ↦ 2 * K) t a with hw
  have hM0 : ∀ r ∈ T, a ≤ r → r ≤ b → 0 ≤ M := fun r hr har hrb ↦
    (abs_nonneg _).trans (hM r hr har hrb).1
  induction n with
  | zero =>
    intro t ht hat htb
    have hM0' := hM0 t ht hat htb
    have hwt := wge t ht hat
    have : M ≤ M * w t / 2 ^ 0 := by rw [pow_zero, div_one]; nlinarith
    exact ⟨(hM t ht hat htb).1.trans this, (hM t ht hat htb).2.trans this⟩
  | succ n ih =>
    intro t ht hat htb
    obtain ⟨d1, d2⟩ := picard_diff_succ hc ha n ht hat
    obtain ⟨h1, h2⟩ := picard_continuousOn hc ha (n + 1)
    obtain ⟨g1, g2⟩ := picard_continuousOn hc ha n
    have r1 : T.IsRdContinuous (fun s ↦ (P (n + 1)).1 s - (P n).1 s) :=
      IsRdContinuous.of_continuousOn (h1.sub g1)
    have r2 : T.IsRdContinuous (fun s ↦ (P (n + 1)).2 s - (P n).2 s) :=
      IsRdContinuous.of_continuousOn (h2.sub g2)
    have hrw : T.IsRdContinuous (fun s ↦ M / 2 ^ n * (K * w s)) :=
      ((IsRdContinuous.of_continuousOn wcont).const_mul K).const_mul _
    have hM0' := hM0 t ht hat htb
    have hfin : M / 2 ^ n * ((w t - 1) / 2) ≤ M * w t / 2 ^ (n + 1) := by
      have e : M / 2 ^ n * ((w t - 1) / 2) = M * (w t - 1) / 2 ^ (n + 1) := by
        rw [pow_succ]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    constructor
    · rw [d1, ← Real.norm_eq_abs]
      refine (T.norm_deltaIntegral_le_deltaIntegral_norm hat).trans ?_
      refine (T.deltaIntegral_mono (hc.h₁.mul r2).norm hrw ha ht hat fun r hr ↦ ?_).trans ?_
      · have hr' := ih r hr.1 hr.2.1 (hr.2.2.le.trans htb)
        rw [Real.norm_eq_abs, abs_mul]
        calc |c₁ r| * |(P (n + 1)).2 r - (P n).2 r| ≤ K * (M * w r / 2 ^ n) :=
              mul_le_mul (hb₁ r hr.1 hr.2.1 (hr.2.2.le.trans htb)) hr'.2 (abs_nonneg _)
                hK.le
          _ = M / 2 ^ n * (K * w r) := by ring
      · rw [T.deltaIntegral_const_mul, wint t ht]
        exact hfin
    · rw [d2, ← Real.norm_eq_abs]
      refine (T.norm_deltaIntegral_le_deltaIntegral_norm hat).trans ?_
      refine (T.deltaIntegral_mono ((hc.h₂.mul r1).add (hc.h₃.mul r2)).norm hrw ha ht hat
        fun r hr ↦ ?_).trans ?_
      · have hr' := ih r hr.1 hr.2.1 (hr.2.2.le.trans htb)
        have hb := hb₂ r hr.1 hr.2.1 (hr.2.2.le.trans htb)
        have hwr := (wpos r hr.1).le
        have hMr : 0 ≤ M * w r / 2 ^ n := by positivity
        rw [Real.norm_eq_abs]
        calc |c₂ r * ((P (n + 1)).1 r - (P n).1 r) + c₃ r * ((P (n + 1)).2 r - (P n).2 r)|
            ≤ |c₂ r| * |(P (n + 1)).1 r - (P n).1 r| +
                |c₃ r| * |(P (n + 1)).2 r - (P n).2 r| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ |c₂ r| * (M * w r / 2 ^ n) + |c₃ r| * (M * w r / 2 ^ n) := by
              gcongr
              · exact hr'.1
              · exact hr'.2
          _ = (|c₂ r| + |c₃ r|) * (M * w r / 2 ^ n) := by ring
          _ ≤ K * (M * w r / 2 ^ n) := mul_le_mul_of_nonneg_right hb hMr
          _ = M / 2 ^ n * (K * w r) := by ring
      · rw [T.deltaIntegral_const_mul, wint t ht]
        exact hfin


theorem tendsto_div_two_pow (D : ℝ) : Tendsto (fun n : ℕ ↦ D / 2 ^ n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

theorem tendsto_of_abs_sub_le {x B : ℕ → ℝ} {L : ℝ} (h : ∀ n, |x n - L| ≤ B n)
    (hB : Tendsto B atTop (𝓝 0)) : Tendsto x atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by rw [Real.norm_eq_abs]; exact h n) hB

/-- Uniform geometric bound for the differences on `(-∞, b]`. -/
theorem picard_diff_unif (hc : SysCoeffs T c₁ c₂ c₃ f) (ha : a ∈ T) {b : ℝ} (_hab : a ≤ b) :
    ∃ C, 0 ≤ C ∧ ∀ n, ∀ t ∈ T, t ≤ b →
      |(P (n + 1)).1 t - (P n).1 t| ≤ C / 2 ^ n ∧ |(P (n + 1)).2 t - (P n).2 t| ≤ C / 2 ^ n := by
  obtain ⟨M₁, hM₁, hb₁⟩ := hc.h₁.exists_norm_le_on_Icc a b
  obtain ⟨M₂, hM₂, hb₂⟩ := hc.h₂.exists_norm_le_on_Icc a b
  obtain ⟨M₃, hM₃, hb₃⟩ := hc.h₃.exists_norm_le_on_Icc a b
  set K := M₁ + M₂ + M₃ + 1 with hKdef
  have hK : 0 < K := by positivity
  obtain ⟨h1, h2⟩ := picard_continuousOn (ua := ua) (va := va) hc ha 1
  obtain ⟨g1, g2⟩ := picard_continuousOn (ua := ua) (va := va) hc ha 0
  obtain ⟨M₄, hM₄, hb₄⟩ :=
    (IsRdContinuous.of_continuousOn (h1.sub g1)).exists_norm_le_on_Icc a b
  obtain ⟨M₅, hM₅, hb₅⟩ :=
    (IsRdContinuous.of_continuousOn (h2.sub g2)).exists_norm_le_on_Icc a b
  obtain ⟨wpos, wcont, -, -⟩ := weight_props (T := T) hK ha
  obtain ⟨W, hW, hbW⟩ := (IsRdContinuous.of_continuousOn wcont).exists_norm_le_on_Icc a b
  set M := max M₄ M₅ with hMdef
  have hM0 : 0 ≤ M := le_max_of_le_left hM₄
  have hest := picard_diff_le (ua := ua) (va := va) hc ha (b := b) (M := M) hK
    (fun r hr har hrb ↦ by
      have := hb₁ r ⟨hr, har, hrb⟩; rw [Real.norm_eq_abs] at this; linarith)
    (fun r hr har hrb ↦ by
      have e2 := hb₂ r ⟨hr, har, hrb⟩
      have e3 := hb₃ r ⟨hr, har, hrb⟩
      rw [Real.norm_eq_abs] at e2 e3; linarith)
    (fun r hr har hrb ↦ ⟨by
      have := hb₄ r ⟨hr, har, hrb⟩; rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _), by
      have := hb₅ r ⟨hr, har, hrb⟩; rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_right _ _)⟩)
  refine ⟨M * W, mul_nonneg hM0 hW, fun n t ht htb ↦ ?_⟩
  have hCn : 0 ≤ M * W / 2 ^ n := by positivity
  rcases le_or_gt t a with hta | hat
  · obtain ⟨e1, e2⟩ := picard_of_le (T := T) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (f := f)
      (ua := ua) (va := va) (n + 1) hta
    obtain ⟨e1', e2'⟩ := picard_of_le (T := T) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (f := f)
      (ua := ua) (va := va) n hta
    simp only [e1, e2, e1', e2', sub_self, abs_zero]
    exact ⟨hCn, hCn⟩
  · obtain ⟨d1, d2⟩ := hest n t ht hat.le htb
    have hwt : T.deltaExpReal (fun _ ↦ 2 * K) t a ≤ W := by
      have := hbW t ⟨ht, hat.le, htb⟩
      rw [Real.norm_eq_abs, abs_of_pos (wpos t ht)] at this
      exact this
    have : M * T.deltaExpReal (fun _ ↦ 2 * K) t a / 2 ^ n ≤ M * W / 2 ^ n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwt hM0) (by positivity)
    exact ⟨d1.trans this, d2.trans this⟩

end Picard

/-- The limit of the Picard iterates. -/
noncomputable def picardLim (T : TimeScale) (c₁ c₂ c₃ f : ℝ → ℝ) (a ua va : ℝ) :
    (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun t ↦ ua + ∑' n, ((picard T c₁ c₂ c₃ f a ua va (n + 1)).1 t -
      (picard T c₁ c₂ c₃ f a ua va n).1 t),
    fun t ↦ va + ∑' n, ((picard T c₁ c₂ c₃ f a ua va (n + 1)).2 t -
      (picard T c₁ c₂ c₃ f a ua va n).2 t))

section Limit

variable {a ua va : ℝ}

local notation "P" => picard T c₁ c₂ c₃ f a ua va
local notation "Q" => picardLim T c₁ c₂ c₃ f a ua va

theorem picardLim_sub_le (hc : SysCoeffs T c₁ c₂ c₃ f) (ha : a ∈ T) {b : ℝ} (hab : a ≤ b) :
    ∃ C, 0 ≤ C ∧ ∀ n, ∀ t ∈ T, t ≤ b →
      |Q.1 t - (P n).1 t| ≤ 2 * C / 2 ^ n ∧ |Q.2 t - (P n).2 t| ≤ 2 * C / 2 ^ n := by
  obtain ⟨C, hC, hd⟩ := picard_diff_unif (ua := ua) (va := va) hc ha hab
  refine ⟨C, hC, fun n t ht htb ↦ ?_⟩
  obtain ⟨-, t1⟩ := summable_tail_le (fun k ↦ (hd k t ht htb).1)
  obtain ⟨-, t2⟩ := summable_tail_le (fun k ↦ (hd k t ht htb).2)
  have s1 := Finset.sum_range_sub (fun k ↦ (P k).1 t) n
  have s2 := Finset.sum_range_sub (fun k ↦ (P k).2 t) n
  have q1 : Q.1 t - (P n).1 t = ∑' k, ((P (k + 1)).1 t - (P k).1 t) -
      ∑ k ∈ Finset.range n, ((P (k + 1)).1 t - (P k).1 t) := by
    rw [s1]; simp only [picardLim, picard]; ring
  have q2 : Q.2 t - (P n).2 t = ∑' k, ((P (k + 1)).2 t - (P k).2 t) -
      ∑ k ∈ Finset.range n, ((P (k + 1)).2 t - (P k).2 t) := by
    rw [s2]; simp only [picardLim, picard]; ring
  rw [q1, q2]
  exact ⟨t1 n, t2 n⟩

theorem picardLim_continuousOn (hc : SysCoeffs T c₁ c₂ c₃ f) (ha : a ∈ T) :
    ContinuousOn Q.1 (T : Set ℝ) ∧ ContinuousOn Q.2 (T : Set ℝ) := by
  have key : ∀ t ∈ T, ∃ b, a ≤ b ∧ t ≤ b ∧ (T : Set ℝ) ∩ Iic b ∈ 𝓝[(T : Set ℝ)] t := by
    intro t ht
    by_cases hex : ∃ s ∈ T, t < s
    · obtain ⟨s, -, hts⟩ := hex
      refine ⟨max s a, le_max_right _ _, (hts.le.trans (le_max_left _ _)), ?_⟩
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (Iic_mem_nhds (hts.trans_le (le_max_left _ _))))
    · push Not at hex
      refine ⟨max t a, le_max_right _ _, le_max_left _ _, ?_⟩
      exact Filter.mem_of_superset self_mem_nhdsWithin fun s hs ↦
        ⟨hs, (hex s hs).trans (le_max_left _ _)⟩
  have hunif : ∀ b, a ≤ b →
      ContinuousOn Q.1 ((T : Set ℝ) ∩ Iic b) ∧ ContinuousOn Q.2 ((T : Set ℝ) ∩ Iic b) := by
    intro b hab
    obtain ⟨C, hC, hb⟩ := picardLim_sub_le (ua := ua) (va := va) hc ha hab
    have hev : ∀ ε > 0, ∀ᶠ n in atTop, 2 * C / 2 ^ n < ε := fun ε hε ↦
      (tendsto_div_two_pow (2 * C)).eventually (gt_mem_nhds hε)
    have hcont : ∀ n, ContinuousOn (P n).1 ((T : Set ℝ) ∩ Iic b) ∧
        ContinuousOn (P n).2 ((T : Set ℝ) ∩ Iic b) := fun n ↦
      ⟨(picard_continuousOn hc ha n).1.mono inter_subset_left,
        (picard_continuousOn hc ha n).2.mono inter_subset_left⟩
    constructor
    · refine TendstoUniformlyOn.continuousOn (F := fun n ↦ (P n).1) (p := atTop) ?_
        (Frequently.of_forall fun n ↦ (hcont n).1)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hev ε hε] with n hn x hx
      rw [Real.dist_eq]
      exact (hb n x hx.1 hx.2).1.trans_lt hn
    · refine TendstoUniformlyOn.continuousOn (F := fun n ↦ (P n).2) (p := atTop) ?_
        (Frequently.of_forall fun n ↦ (hcont n).2)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hev ε hε] with n hn x hx
      rw [Real.dist_eq]
      exact (hb n x hx.1 hx.2).2.trans_lt hn
  constructor
  · intro t ht
    obtain ⟨b, hab, htb, hS⟩ := key t ht
    exact ((hunif b hab).1 t ⟨ht, htb⟩).mono_of_mem_nhdsWithin hS
  · intro t ht
    obtain ⟨b, hab, htb, hS⟩ := key t ht
    exact ((hunif b hab).2 t ⟨ht, htb⟩).mono_of_mem_nhdsWithin hS

theorem picardLim_initial : Q.1 a = ua ∧ Q.2 a = va := by
  have h : ∀ n, (P (n + 1)).1 a - (P n).1 a = 0 ∧ (P (n + 1)).2 a - (P n).2 a = 0 := by
    intro n
    obtain ⟨e1, e2⟩ := picard_of_le (T := T) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (f := f)
      (ua := ua) (va := va) (n + 1) le_rfl
    obtain ⟨e1', e2'⟩ := picard_of_le (T := T) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (f := f)
      (ua := ua) (va := va) n le_rfl
    rw [e1, e2, e1', e2']; simp
  have z1 : (fun n ↦ (P (n + 1)).1 a - (P n).1 a) = fun _ ↦ 0 := funext fun n ↦ (h n).1
  have z2 : (fun n ↦ (P (n + 1)).2 a - (P n).2 a) = fun _ ↦ 0 := funext fun n ↦ (h n).2
  constructor
  · change ua + ∑' n, ((P (n + 1)).1 a - (P n).1 a) = ua
    rw [z1, tsum_zero, add_zero]
  · change va + ∑' n, ((P (n + 1)).2 a - (P n).2 a) = va
    rw [z2, tsum_zero, add_zero]

theorem exists_intSol_aux (hc : SysCoeffs T c₁ c₂ c₃ f) (ha : a ∈ T) :
    ∃ u v, IntSol T c₁ c₂ c₃ f a u v ∧ u a = ua ∧ v a = va := by
  obtain ⟨hQ1, hQ2⟩ := picardLim_continuousOn (ua := ua) (va := va) hc ha
  obtain ⟨i1, i2⟩ := picardLim_initial (T := T) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (f := f)
    (a := a) (ua := ua) (va := va)
  refine ⟨Q.1, Q.2, ⟨hQ1, hQ2, fun t ht hat ↦ ?_⟩, i1, i2⟩
  rw [i1, i2]
  obtain ⟨C, hC, hb⟩ := picardLim_sub_le (ua := ua) (va := va) hc ha hat
  obtain ⟨K₁, hK₁, hk₁⟩ := hc.h₁.exists_norm_le_on_Icc a t
  obtain ⟨K₂, hK₂, hk₂⟩ := hc.h₂.exists_norm_le_on_Icc a t
  obtain ⟨K₃, hK₃, hk₃⟩ := hc.h₃.exists_norm_le_on_Icc a t
  -- the iterates at `t`
  have lim1 : Tendsto (fun n ↦ (P (n + 1)).1 t) atTop (𝓝 (Q.1 t)) := by
    refine tendsto_of_abs_sub_le (B := fun n ↦ 2 * C / 2 ^ (n + 1)) (fun n ↦ ?_) ?_
    · rw [abs_sub_comm]; exact (hb (n + 1) t ht le_rfl).1
    · exact (tendsto_div_two_pow (2 * C)).comp (tendsto_add_atTop_nat 1)
  have lim2 : Tendsto (fun n ↦ (P (n + 1)).2 t) atTop (𝓝 (Q.2 t)) := by
    refine tendsto_of_abs_sub_le (B := fun n ↦ 2 * C / 2 ^ (n + 1)) (fun n ↦ ?_) ?_
    · rw [abs_sub_comm]; exact (hb (n + 1) t ht le_rfl).2
    · exact (tendsto_div_two_pow (2 * C)).comp (tendsto_add_atTop_nat 1)
  have hcP := picard_continuousOn (ua := ua) (va := va) hc ha
  constructor
  · refine tendsto_nhds_unique lim1 ?_
    have e : (fun n ↦ (P (n + 1)).1 t) =
        fun n ↦ ua + T.deltaIntegral (fun s ↦ c₁ s * (P n).2 s) a t := by
      funext n; exact (picard_succ_eq n hat).1
    rw [e]
    refine tendsto_const_nhds.add (tendsto_of_abs_sub_le
      (B := fun n ↦ K₁ * (2 * C) * (t - a) / 2 ^ n) (fun n ↦ ?_) (tendsto_div_two_pow _))
    rw [← T.deltaIntegral_sub (hc.rd₁ (hcP n).2) (hc.rd₁ hQ2) ha ht, ← Real.norm_eq_abs]
    refine (T.norm_deltaIntegral_le_of_norm_le (M := K₁ * (2 * C / 2 ^ n)) ha ht hat
      fun r hr ↦ ?_).trans (le_of_eq (by ring))
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul (hk₁ r ⟨hr.1, hr.2.1, hr.2.2.le⟩) (hb n r hr.1 hr.2.2.le).2
      (abs_nonneg _) hK₁
  · refine tendsto_nhds_unique lim2 ?_
    have e : (fun n ↦ (P (n + 1)).2 t) =
        fun n ↦ va + T.deltaIntegral (fun s ↦ c₂ s * (P n).1 s + c₃ s * (P n).2 s + f s) a t := by
      funext n; exact (picard_succ_eq n hat).2
    rw [e]
    refine tendsto_const_nhds.add (tendsto_of_abs_sub_le
      (B := fun n ↦ (K₂ + K₃) * (2 * C) * (t - a) / 2 ^ n) (fun n ↦ ?_)
      (tendsto_div_two_pow _))
    rw [← T.deltaIntegral_sub (hc.rd₂ (hcP n).1 (hcP n).2) (hc.rd₂ hQ1 hQ2) ha ht,
      ← Real.norm_eq_abs]
    refine (T.norm_deltaIntegral_le_of_norm_le (M := (K₂ + K₃) * (2 * C / 2 ^ n)) ha ht hat
      fun r hr ↦ ?_).trans (le_of_eq (by ring))
    have b1 := (hb n r hr.1 hr.2.2.le).1
    have b2 := (hb n r hr.1 hr.2.2.le).2
    rw [abs_sub_comm] at b1 b2
    have k2 := hk₂ r ⟨hr.1, hr.2.1, hr.2.2.le⟩
    have k3 := hk₃ r ⟨hr.1, hr.2.1, hr.2.2.le⟩
    rw [Real.norm_eq_abs] at k2 k3 ⊢
    have hB : 0 ≤ 2 * C / 2 ^ n := by positivity
    calc |c₂ r * (P n).1 r + c₃ r * (P n).2 r + f r - (c₂ r * Q.1 r + c₃ r * Q.2 r + f r)|
        = |c₂ r * ((P n).1 r - Q.1 r) + c₃ r * ((P n).2 r - Q.2 r)| := by ring_nf
      _ ≤ |c₂ r| * |(P n).1 r - Q.1 r| + |c₃ r| * |(P n).2 r - Q.2 r| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ K₂ * (2 * C / 2 ^ n) + K₃ * (2 * C / 2 ^ n) := by
          gcongr
      _ = (K₂ + K₃) * (2 * C / 2 ^ n) := by ring

end Limit

/-- **Existence** of an integral solution forward from `a`. -/
theorem exists_intSol (hc : SysCoeffs T c₁ c₂ c₃ f) {a : ℝ} (ha : a ∈ T) (ua va : ℝ) :
    ∃ u v, IntSol T c₁ c₂ c₃ f a u v ∧ u a = ua ∧ v a = va :=
  exists_intSol_aux (ua := ua) (va := va) hc ha


/-! ### Global solutions -/

theorem IntSol.lin_hom (hc : SysCoeffs T c₁ c₂ c₃ (fun _ ↦ 0)) {a : ℝ} (ha : a ∈ T)
    {u v u' v' : ℝ → ℝ} (h : IntSol T c₁ c₂ c₃ (fun _ ↦ 0) a u v)
    (h' : IntSol T c₁ c₂ c₃ (fun _ ↦ 0) a u' v') (α β : ℝ) :
    IntSol T c₁ c₂ c₃ (fun _ ↦ 0) a (fun s ↦ α * u s + β * u' s)
      (fun s ↦ α * v s + β * v' s) := by
  have H := h.linear_comb hc hc ha h' α β
  have e : (fun _ : ℝ ↦ α * (0 : ℝ) + β * 0) = fun _ ↦ 0 := by funext; ring
  simp only [mul_zero, add_zero] at H
  convert H using 1

theorem IntSol.add_hom (hc : SysCoeffs T c₁ c₂ c₃ f) {a : ℝ} (ha : a ∈ T)
    {u v u' v' : ℝ → ℝ} (h : IntSol T c₁ c₂ c₃ f a u v)
    (h' : IntSol T c₁ c₂ c₃ (fun _ ↦ 0) a u' v') :
    IntSol T c₁ c₂ c₃ f a (fun s ↦ u s + u' s) (fun s ↦ v s + v' s) := by
  have H := h.linear_comb hc hc.homogeneous ha h' 1 1
  simp only [one_mul, mul_zero, add_zero] at H
  exact H

/-- For a regressive system, the initial value problem with data at `t₀` has an integral
solution forward from any `a ≤ t₀`. -/
theorem exists_intSol_target (hc : SysCoeffs T c₁ c₂ c₃ f)
    (hreg : ∀ s ∈ T, 1 + T.μ s * c₃ s - T.μ s ^ 2 * c₁ s * c₂ s ≠ 0) {a t₀ : ℝ} (ha : a ∈ T)
    (ht₀ : t₀ ∈ T) (hat₀ : a ≤ t₀) (u₀ v₀ : ℝ) :
    ∃ u v, IntSol T c₁ c₂ c₃ f a u v ∧ u t₀ = u₀ ∧ v t₀ = v₀ := by
  have hc0 := hc.homogeneous
  obtain ⟨x₁, y₁, h₁, hx₁, hy₁⟩ := exists_intSol hc0 ha 1 0
  obtain ⟨x₂, y₂, h₂, hx₂, hy₂⟩ := exists_intSol hc0 ha 0 1
  obtain ⟨z, w, hz, -, -⟩ := exists_intSol hc ha 0 0
  have zero_at : ∀ {U V : ℝ → ℝ}, IntSol T c₁ c₂ c₃ (fun _ ↦ 0) a U V → U t₀ = 0 →
      V t₀ = 0 → U a = 0 ∧ V a = 0 := fun hW hU hV ↦
    hW.eq_zero_bwd hc0 ha hreg ht₀ hU hV a ha le_rfl hat₀
  have hD : x₁ t₀ * y₂ t₀ - x₂ t₀ * y₁ t₀ ≠ 0 := by
    intro hD
    obtain ⟨e1, e2⟩ := zero_at (h₁.lin_hom hc0 ha h₂ (y₂ t₀) (-y₁ t₀))
      (by linear_combination hD) (by ring)
    obtain ⟨e3, e4⟩ := zero_at (h₁.lin_hom hc0 ha h₂ (x₂ t₀) (-x₁ t₀))
      (by ring) (by linear_combination -hD)
    simp only [hx₁, hy₁, hx₂, hy₂] at e1 e2 e3 e4
    have h21 : y₁ t₀ = 0 := by linarith
    have h11 : x₁ t₀ = 0 := by linarith
    obtain ⟨f1, -⟩ := zero_at h₁ h11 h21
    rw [hx₁] at f1
    exact one_ne_zero f1
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = ((u₀ - z t₀) * y₂ t₀ - x₂ t₀ * (v₀ - w t₀)) /
      (x₁ t₀ * y₂ t₀ - x₂ t₀ * y₁ t₀) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (x₁ t₀ * (v₀ - w t₀) - (u₀ - z t₀) * y₁ t₀) /
      (x₁ t₀ * y₂ t₀ - x₂ t₀ * y₁ t₀) := ⟨_, rfl⟩
  have k1 : α * x₁ t₀ + β * x₂ t₀ = u₀ - z t₀ := by
    rw [hα, hβ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
    ring
  have k2 : α * y₁ t₀ + β * y₂ t₀ = v₀ - w t₀ := by
    rw [hα, hβ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
    ring
  refine ⟨_, _, hz.add_hom hc ha (h₁.lin_hom hc0 ha h₂ α β), ?_, ?_⟩
  · linear_combination k1
  · linear_combination k2

/-- Two solutions from `a` and `a'` (both `≤ t₀`) with the same values at `t₀` agree on
`[max a a', ∞)`. -/
theorem IntSol.agree (hc : SysCoeffs T c₁ c₂ c₃ f)
    (hreg : ∀ s ∈ T, 1 + T.μ s * c₃ s - T.μ s ^ 2 * c₁ s * c₂ s ≠ 0) {a a' t₀ : ℝ}
    (ha : a ∈ T) (ha' : a' ∈ T) (ht₀ : t₀ ∈ T) (hat₀ : a ≤ t₀) (ha't₀ : a' ≤ t₀)
    {u v u' v' : ℝ → ℝ} (h : IntSol T c₁ c₂ c₃ f a u v) (h' : IntSol T c₁ c₂ c₃ f a' u' v')
    (hu : u t₀ = u' t₀) (hv : v t₀ = v' t₀) :
    ∀ s ∈ T, a ≤ s → a' ≤ s → u s = u' s ∧ v s = v' s := by
  wlog hle : a ≤ a' generalizing a a' u v u' v'
  · intro s hs has ha's
    have := this ha' ha ha't₀ hat₀ h' h hu.symm hv.symm (le_of_not_ge hle) s hs ha's has
    exact ⟨this.1.symm, this.2.symm⟩
  have hc0 := hc.homogeneous
  have hW := (h.rebase hc ha ha' hle).sub hc ha' h'
  obtain ⟨z1, z2⟩ := hW.eq_zero_bwd hc0 ha' hreg ht₀ (sub_eq_zero.mpr hu) (sub_eq_zero.mpr hv)
    a' ha' le_rfl ha't₀
  intro s hs _ ha's
  obtain ⟨e1, e2⟩ := hW.eq_zero_fwd hc0 ha' ha' le_rfl z1 z2 s hs ha's
  exact ⟨sub_eq_zero.mp e1, sub_eq_zero.mp e2⟩

/-- **Global existence** for a regressive system: a solution on all of `T` with prescribed
values at `t₀`. -/
theorem exists_global_sol (hc : SysCoeffs T c₁ c₂ c₃ f)
    (hreg : ∀ s ∈ T, 1 + T.μ s * c₃ s - T.μ s ^ 2 * c₁ s * c₂ s ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (u₀ v₀ : ℝ) :
    ∃ u v, u t₀ = u₀ ∧ v t₀ = v₀ ∧ ∀ t ∈ T,
      T.HasDeltaDerivAt u (c₁ t * v t) t ∧
        T.HasDeltaDerivAt v (c₂ t * u t + c₃ t * v t + f t) t := by
  have hZ : ∀ a ∈ T, a ≤ t₀ → ∃ uv : (ℝ → ℝ) × (ℝ → ℝ),
      IntSol T c₁ c₂ c₃ f a uv.1 uv.2 ∧ uv.1 t₀ = u₀ ∧ uv.2 t₀ = v₀ := by
    intro a ha hat₀
    obtain ⟨u, v, h, hu, hv⟩ := exists_intSol_target hc hreg ha ht₀ hat₀ u₀ v₀
    exact ⟨(u, v), h, hu, hv⟩
  choose! Z hZ using hZ
  have hA : ∀ t ∈ T, ∃ a ∈ T, a ≤ t₀ ∧ a ≤ t ∧ (a < t ∨ ∀ s ∈ T, t ≤ s) := by
    intro t ht
    rcases lt_or_ge t₀ t with h | h
    · exact ⟨t₀, ht₀, le_rfl, h.le, Or.inl h⟩
    · by_cases hex : ∃ s ∈ T, s < t
      · obtain ⟨s, hs, hst⟩ := hex
        exact ⟨s, hs, hst.le.trans h, hst.le, Or.inl hst⟩
      · push Not at hex
        exact ⟨t, ht, h, le_rfl, Or.inr hex⟩
  choose! A hA using hA
  have agree : ∀ a ∈ T, a ≤ t₀ → ∀ a' ∈ T, a' ≤ t₀ → ∀ s ∈ T, a ≤ s → a' ≤ s →
      (Z a).1 s = (Z a').1 s ∧ (Z a).2 s = (Z a').2 s := by
    intro a ha hat₀ a' ha' ha't₀
    exact (hZ a ha hat₀).1.agree hc hreg ha ha' ht₀ hat₀ ha't₀ (hZ a' ha' ha't₀).1
      ((hZ a ha hat₀).2.1.trans (hZ a' ha' ha't₀).2.1.symm)
      ((hZ a ha hat₀).2.2.trans (hZ a' ha' ha't₀).2.2.symm)
  set u : ℝ → ℝ := fun t ↦ (Z (A t)).1 t
  set v : ℝ → ℝ := fun t ↦ (Z (A t)).2 t
  have loc : ∀ t ∈ T, ∀ s ∈ T, A t ≤ s → u s = (Z (A t)).1 s ∧ v s = (Z (A t)).2 s := by
    intro t ht s hs hAs
    obtain ⟨hAtT, hAt₀, -, -⟩ := hA t ht
    obtain ⟨hAsT, hAs₀, hAss, -⟩ := hA s hs
    exact agree _ hAsT hAs₀ _ hAtT hAt₀ s hs hAss hAs
  refine ⟨u, v, ?_, ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hAT, hA₀, -, -⟩ := hA t₀ ht₀
    exact (hZ _ hAT hA₀).2.1
  · obtain ⟨hAT, hA₀, -, -⟩ := hA t₀ ht₀
    exact (hZ _ hAT hA₀).2.2
  obtain ⟨hAT, hA₀, hAt, hAor⟩ := hA t ht
  set a := A t
  obtain ⟨hI, -, -⟩ := hZ a hAT hA₀
  have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, s ∈ T ∧ a ≤ s := by
    rcases hAor with h | h
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds] with s hs has
      exact ⟨hs, has.le⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨hs, hAt.trans (h s hs)⟩
  have hσ : a ≤ T.σ t := hAt.trans (T.le_sigma t)
  have hσT := T.sigma_mem ht
  obtain ⟨lu, lv⟩ := loc t ht t ht hAt
  constructor
  · have hd := (T.hasDeltaDerivAt_const ((Z a).1 a) t).add
      (T.hasDeltaDerivAt_deltaIntegral (hc.rd₁ hI.2.1) hAT ht)
    rw [zero_add, ← lv] at hd
    refine hd.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hev] with s hs
      rw [(loc t ht s hs.1 hs.2).1, (hI.2.2 s hs.1 hs.2).1]
    · rw [(loc t ht _ hσT hσ).1, (hI.2.2 _ hσT hσ).1]
  · have hd := (T.hasDeltaDerivAt_const ((Z a).2 a) t).add
      (T.hasDeltaDerivAt_deltaIntegral (hc.rd₂ hI.1 hI.2.1) hAT ht)
    rw [zero_add, ← lu, ← lv] at hd
    refine hd.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hev] with s hs
      rw [(loc t ht s hs.1 hs.2).2, (hI.2.2 s hs.1 hs.2).2]
    · rw [(loc t ht _ hσT hσ).2, (hI.2.2 _ hσT hσ).2]

end TimeScale.SelfAdjoint
