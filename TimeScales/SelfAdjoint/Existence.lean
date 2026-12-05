/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.Picard

/-!
# Existence and uniqueness for initial value problems (Bohner & Peterson, Theorem 4.5)

The book obtains Theorem 4.5 from Corollary 7.12 (and Theorem 8.20). We prove it directly by
writing `Lx = f` as the first order system for `(x, p x^Δ)`:
`x^Δ = y / p`, `y^Δ = -q (x + μ y / p) + f`.

* Uniqueness, forward and backward, follows from a Gronwall-type estimate for the pair, as in
  `TimeScales.SecondOrder.Uniqueness`.
* Forward existence on `[t₀, b]` follows from Picard iteration in a weighted sup norm.
* Backward existence follows from forward existence and uniqueness: for `a < t₀` the map from
  the data at `a` to the data at `t₀` is linear and injective on `ℝ²`, hence onto.

## Main statements

* `TimeScale.SelfAdjoint.IsSolution.eq_of_initial` (Theorem 4.5, uniqueness).
* `TimeScale.SelfAdjoint.exists_isSolution` (Theorem 4.5, existence on all of `T`).
* `TimeScale.SelfAdjoint.IsSolutionOn.eq_of_initial`: uniqueness on `[a, σ²(b)]`, used for boundary
  value
  problems.

## Implementation notes

The book takes `t₀ ∈ T`. The value `x^Δ(t₀)` is only determined by `x` when `t₀ ∈ T^κ` (at a
left-scattered maximum every number is a `Δ`-derivative), so we take `t₀ ∈ T^κ`, as in
Chapter 3.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

variable {T : TimeScale}

/-! ### Uniqueness for a linear first order system in the plane

`u^Δ = c₁ v`, `v^Δ = c₂ u + c₃ v` with rd-continuous coefficients. -/

section Core

variable {u v c₁ c₂ c₃ : ℝ → ℝ}

/-- The system holds at `s`. -/
def SysAt (T : TimeScale) (u v c₁ c₂ c₃ : ℝ → ℝ) (s : ℝ) : Prop :=
  T.HasDeltaDerivAt u (c₁ s * v s) s ∧ T.HasDeltaDerivAt v (c₂ s * u s + c₃ s * v s) s

theorem hasDeltaDerivAt_pair {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : T.HasDeltaDerivAt f f' t) (hg : T.HasDeltaDerivAt g g' t) :
    T.HasDeltaDerivAt (fun s ↦ (f s, g s)) (f', g') t := by
  intro ε hε
  filter_upwards [hf ε hε, hg ε hε] with s h1 h2
  rw [Prod.norm_def]
  exact max_le (by simpa using h1) (by simpa using h2)

theorem norm_sys_le {s C₁ C₂ C₃ : ℝ} (h₁ : |c₁ s| ≤ C₁) (h₂ : |c₂ s| ≤ C₂) (h₃ : |c₃ s| ≤ C₃) :
    ‖((c₁ s * v s, c₂ s * u s + c₃ s * v s) : ℝ × ℝ)‖ ≤
      (1 + C₁ + C₂ + C₃) * ‖((u s, v s) : ℝ × ℝ)‖ := by
  have hu : |u s| ≤ ‖((u s, v s) : ℝ × ℝ)‖ := by simp [Prod.norm_def]
  have hv : |v s| ≤ ‖((u s, v s) : ℝ × ℝ)‖ := by simp [Prod.norm_def]
  have hN : 0 ≤ ‖((u s, v s) : ℝ × ℝ)‖ := norm_nonneg _
  have a1 : 0 ≤ |c₁ s| := abs_nonneg _
  have a2 : 0 ≤ |c₂ s| := abs_nonneg _
  have a3 : 0 ≤ |c₃ s| := abs_nonneg _
  have hu0 : 0 ≤ |u s| := abs_nonneg _
  have hv0 : 0 ≤ |v s| := abs_nonneg _
  rw [Prod.norm_def]
  simp only [Real.norm_eq_abs]
  refine max_le ?_ ?_
  · rw [abs_mul]
    have := mul_le_mul h₁ hv hv0 (a1.trans h₁)
    nlinarith
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e2 := mul_le_mul h₂ hu hu0 (a2.trans h₂)
    have e3 := mul_le_mul h₃ hv hv0 (a3.trans h₃)
    nlinarith

/-- Local estimate (forward): if `V(a) = 0` and `‖V^Δ‖ ≤ K‖V‖` on `[a, b)`, `K(b - a) < 1`,
then `V(b) = 0`. -/
theorem eq_zero_of_local_fwd' {V V' : ℝ → ℝ × ℝ} {K a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (hK : 0 ≤ K) (hKab : K * (b - a) < 1)
    (hV : ∀ s ∈ T, a ≤ s → s < b → T.HasDeltaDerivAt V (V' s) s ∧ ‖V' s‖ ≤ K * ‖V s‖)
    (hc : ∀ s ∈ T, a ≤ s → s ≤ b → ContinuousWithinAt V (T : Set ℝ) s)
    (h0 : V a = 0) : V b = 0 := by
  set S : Set ℝ := Icc a b ∩ (T : Set ℝ) with hSdef
  have hS : IsCompact S := isCompact_Icc.inter_right T.isClosed
  have hne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hcont : ContinuousOn (fun s ↦ ‖V s‖) S := fun s hs ↦
    ((hc s hs.2 hs.1.1 hs.1.2).mono inter_subset_right).norm
  obtain ⟨c, hcS, hmax⟩ := hS.exists_isMaxOn hne hcont
  have hle : ∀ s ∈ S, ‖V s‖ ≤ ‖V c‖ := fun s hs ↦ hmax hs
  have hmvi := T.norm_sub_le_of_hasDeltaDerivAt (f := V) (M := K * ‖V c‖) ha hcS.2 hcS.1.1
    (fun s hs has hsc ↦ ⟨V' s, (hV s hs has (hsc.trans_le hcS.1.2)).1,
      (hV s hs has (hsc.trans_le hcS.1.2)).2.trans
        (mul_le_mul_of_nonneg_left (hle s ⟨⟨has, hsc.le.trans hcS.1.2⟩, hs⟩) hK)⟩)
    (fun _ ↦ hc c hcS.2 hcS.1.1 hcS.1.2)
  rw [h0, sub_zero] at hmvi
  have hM : 0 ≤ ‖V c‖ := norm_nonneg _
  have hca : c - a ≤ b - a := by linarith [hcS.1.2]
  have h1 : ‖V c‖ ≤ K * ‖V c‖ * (b - a) :=
    hmvi.trans (mul_le_mul_of_nonneg_left hca (mul_nonneg hK hM))
  have h2 : ‖V c‖ = 0 := by nlinarith
  exact norm_le_zero_iff.mp ((hle b ⟨⟨hab, le_rfl⟩, hb⟩).trans h2.le)

/-- Local estimate (backward). -/
theorem eq_zero_of_local_bwd' {V V' : ℝ → ℝ × ℝ} {K a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (hK : 0 ≤ K) (hKab : K * (b - a) < 1)
    (hV : ∀ s ∈ T, a ≤ s → s < b → T.HasDeltaDerivAt V (V' s) s ∧ ‖V' s‖ ≤ K * ‖V s‖)
    (hc : ∀ s ∈ T, a ≤ s → s ≤ b → ContinuousWithinAt V (T : Set ℝ) s)
    (h0 : V b = 0) : V a = 0 := by
  set S : Set ℝ := Icc a b ∩ (T : Set ℝ) with hSdef
  have hS : IsCompact S := isCompact_Icc.inter_right T.isClosed
  have hne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hcont : ContinuousOn (fun s ↦ ‖V s‖) S := fun s hs ↦
    ((hc s hs.2 hs.1.1 hs.1.2).mono inter_subset_right).norm
  obtain ⟨c, hcS, hmax⟩ := hS.exists_isMaxOn hne hcont
  have hle : ∀ s ∈ S, ‖V s‖ ≤ ‖V c‖ := fun s hs ↦ hmax hs
  have hmvi := T.norm_sub_le_of_hasDeltaDerivAt (f := V) (M := K * ‖V c‖) hcS.2 hb hcS.1.2
    (fun s hs hcs hsb ↦ ⟨V' s, (hV s hs (hcS.1.1.trans hcs) hsb).1,
      (hV s hs (hcS.1.1.trans hcs) hsb).2.trans
        (mul_le_mul_of_nonneg_left (hle s ⟨⟨hcS.1.1.trans hcs, hsb.le⟩, hs⟩) hK)⟩)
    (fun _ ↦ hc b hb hab le_rfl)
  rw [h0, zero_sub, norm_neg] at hmvi
  have hM : 0 ≤ ‖V c‖ := norm_nonneg _
  have hca : b - c ≤ b - a := by linarith [hcS.1.1]
  have h1 : ‖V c‖ ≤ K * ‖V c‖ * (b - a) :=
    hmvi.trans (mul_le_mul_of_nonneg_left hca (mul_nonneg hK hM))
  have h2 : ‖V c‖ = 0 := by nlinarith
  exact norm_le_zero_iff.mp ((hle a ⟨⟨le_rfl, hab⟩, ha⟩).trans h2.le)

theorem eq_zero_of_eventually' {f : ℝ → ℝ} {X : Set ℝ} {t : ℝ}
    (hc : ContinuousWithinAt f (T : Set ℝ) t) (hne : (𝓝[(T : Set ℝ) ∩ X] t).NeBot)
    (hev : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ X] t, f s = 0) : f t = 0 :=
  tendsto_nhds_unique ((hc.mono inter_subset_left).tendsto)
    (tendsto_const_nhds.congr' (hev.mono fun _ hs ↦ hs.symm))

theorem small_K {K : ℝ} (hK : 0 < K) {x : ℝ} (hx : x < 1 / (2 * K)) : K * x < 1 := by
  have h := mul_lt_mul_of_pos_left hx hK
  rw [show K * (1 / (2 * K)) = 1 / 2 by field_simp] at h
  linarith

/-- Forward uniqueness for the system on `[t₀, b]`. -/
theorem sys_eq_zero_fwd (h₁ : T.IsRdContinuous c₁) (h₂ : T.IsRdContinuous c₂)
    (h₃ : T.IsRdContinuous c₃) {t₀ b : ℝ} (ht₀ : t₀ ∈ T)
    (hD : ∀ s ∈ T, t₀ ≤ s → s < b → SysAt T u v c₁ c₂ c₃ s)
    (hC : ∀ s ∈ T, t₀ ≤ s → s ≤ b →
      ContinuousWithinAt u (T : Set ℝ) s ∧ ContinuousWithinAt v (T : Set ℝ) s)
    (hu0 : u t₀ = 0) (hv0 : v t₀ = 0) :
    ∀ t ∈ T, t₀ ≤ t → t ≤ b → u t = 0 ∧ v t = 0 := by
  refine T.induction_Icc ht₀ ⟨hu0, hv0⟩ ?_ ?_ ?_
  · intro t htT ht₀t htb _ hS
    obtain ⟨d1, d2⟩ := hD t htT ht₀t htb
    rw [d1.apply_sigma htT, d2.apply_sigma htT, hS.1, hS.2]
    simp
  · intro t htT ht₀t htb hrd hS
    have hσ := hrd.sigma_eq
    have hc1 := (h₁.continuousWithinAt_of_sigma_eq t htT hσ).abs
    have hc2 := (h₂.continuousWithinAt_of_sigma_eq t htT hσ).abs
    have hc3 := (h₃.continuousWithinAt_of_sigma_eq t htT hσ).abs
    have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t,
        |c₁ s| < |c₁ t| + 1 ∧ |c₂ s| < |c₂ t| + 1 ∧ |c₃ s| < |c₃ t| + 1 :=
      (hc1.eventually (gt_mem_nhds (lt_add_one _))).and
        ((hc2.eventually (gt_mem_nhds (lt_add_one _))).and
          (hc3.eventually (gt_mem_nhds (lt_add_one _))))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set K := 1 + (|c₁ t| + 1) + (|c₂ t| + 1) + (|c₃ t| + 1) with hK
    have hKpos : 0 < K := by positivity
    refine ⟨min δ (1 / (2 * K)), by positivity, fun s hsT hts hst hsb ↦ ?_⟩
    have hd1 := min_le_left δ (1 / (2 * K))
    have hd2 := min_le_right δ (1 / (2 * K))
    have hVs := eq_zero_of_local_fwd' (V := fun r ↦ (u r, v r))
      (V' := fun r ↦ (c₁ r * v r, c₂ r * u r + c₃ r * v r)) (K := K) htT hsT hts.le hKpos.le
      (small_K hKpos (by linarith)) (fun r hrT htr hrs ↦ ?_) (fun r hrT htr hrs ↦ ?_)
      (by simp [hS.1, hS.2])
    · simpa [Prod.ext_iff] using hVs
    · obtain ⟨d1, d2⟩ := hD r hrT (ht₀t.trans htr) (hrs.trans_le hsb)
      have hd : dist r t < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      obtain ⟨b1, b2, b3⟩ := hball hd hrT
      exact ⟨hasDeltaDerivAt_pair d1 d2, norm_sys_le b1.le b2.le b3.le⟩
    · obtain ⟨e1, e2⟩ := hC r hrT (ht₀t.trans htr) (hrs.trans hsb)
      exact e1.prodMk e2
  · intro t htT ht₀t htb hld hS
    have hne := (T.isLeftDense_iff_nhdsWithin_Iio_neBot htT).mp hld
    have hev : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Iio t] t, u s = 0 ∧ v s = 0 := by
      filter_upwards [(eventually_gt_nhds ht₀t).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs hsmem
      exact hS s hsmem.1 hs.le hsmem.2
    obtain ⟨e1, e2⟩ := hC t htT ht₀t.le htb
    exact ⟨eq_zero_of_eventually' e1 hne (hev.mono fun _ h ↦ h.1),
      eq_zero_of_eventually' e2 hne (hev.mono fun _ h ↦ h.2)⟩

/-- Backward uniqueness for the system on `[a, t₀]`. -/
theorem sys_eq_zero_bwd (h₁ : T.IsRdContinuous c₁) (h₂ : T.IsRdContinuous c₂)
    (h₃ : T.IsRdContinuous c₃) {a t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hD : ∀ s ∈ T, a ≤ s → s < t₀ → SysAt T u v c₁ c₂ c₃ s)
    (hC : ∀ s ∈ T, a ≤ s → s ≤ t₀ →
      ContinuousWithinAt u (T : Set ℝ) s ∧ ContinuousWithinAt v (T : Set ℝ) s)
    (hreg : ∀ s ∈ T, a ≤ s → s < t₀ → 1 + T.μ s * c₃ s - T.μ s ^ 2 * c₁ s * c₂ s ≠ 0)
    (hu0 : u t₀ = 0) (hv0 : v t₀ = 0) :
    ∀ t ∈ T, a ≤ t → t ≤ t₀ → u t = 0 ∧ v t = 0 := by
  suffices H : ∀ t ∈ T, t ≤ t₀ → (a ≤ t → u t = 0 ∧ v t = 0) from
    fun t ht hat htt₀ ↦ H t ht htt₀ hat
  refine T.induction_left ht₀ (fun _ ↦ ⟨hu0, hv0⟩) ?_ ?_ ?_
  · intro t htT htt₀ hls hS har
    have hrT : T.ρ t ∈ T := T.rho_mem htT
    have hrt : T.ρ t < t := hls.rho_lt
    have hσr : T.σ (T.ρ t) = t := T.sigma_rho_of_isLeftScattered hls
    obtain ⟨hut, hvt⟩ := hS (har.trans hrt.le)
    obtain ⟨d1, d2⟩ := hD _ hrT har (hrt.trans_le htt₀)
    have e1 := d1.apply_sigma hrT
    have e2 := d2.apply_sigma hrT
    rw [hσr, hut] at e1
    rw [hσr, hvt] at e2
    simp only [smul_eq_mul] at e1 e2
    have hd := hreg _ hrT har (hrt.trans_le htt₀)
    set r := T.ρ t
    have hvr : v r * (1 + T.μ r * c₃ r - T.μ r ^ 2 * c₁ r * c₂ r) = 0 := by
      linear_combination -e2 + T.μ r * c₂ r * e1
    have hv : v r = 0 := (mul_eq_zero.mp hvr).resolve_right hd
    refine ⟨?_, hv⟩
    rw [hv] at e1
    linear_combination -e1
  · intro t htT htt₀ hld hS
    obtain ⟨l1, hl1⟩ := h₁.exists_left_limit t hld
    obtain ⟨l2, hl2⟩ := h₂.exists_left_limit t hld
    obtain ⟨l3, hl3⟩ := h₃.exists_left_limit t hld
    have hev : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Iio t] t,
        |c₁ s| < |l1| + 1 ∧ |c₂ s| < |l2| + 1 ∧ |c₃ s| < |l3| + 1 :=
      (hl1.abs.eventually (gt_mem_nhds (lt_add_one _))).and
        ((hl2.abs.eventually (gt_mem_nhds (lt_add_one _))).and
          (hl3.abs.eventually (gt_mem_nhds (lt_add_one _))))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    set K := 1 + (|l1| + 1) + (|l2| + 1) + (|l3| + 1) with hK
    have hKpos : 0 < K := by positivity
    refine ⟨min δ (1 / (2 * K)), by positivity, fun s hsT hts hst has ↦ ?_⟩
    have hd1 := min_le_left δ (1 / (2 * K))
    have hd2 := min_le_right δ (1 / (2 * K))
    obtain ⟨hut, hvt⟩ := hS (has.trans hst.le)
    have hVs := eq_zero_of_local_bwd' (V := fun r ↦ (u r, v r))
      (V' := fun r ↦ (c₁ r * v r, c₂ r * u r + c₃ r * v r)) (K := K) hsT htT hst.le hKpos.le
      (small_K hKpos (by linarith)) (fun r hrT hsr hrt ↦ ?_) (fun r hrT hsr hrt ↦ ?_)
      (by simp [hut, hvt])
    · simpa [Prod.ext_iff] using hVs
    · obtain ⟨d1, d2⟩ := hD r hrT (has.trans hsr) (hrt.trans_le htt₀)
      have hd : dist r t < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      obtain ⟨b1, b2, b3⟩ := hball hd ⟨hrT, hrt⟩
      exact ⟨hasDeltaDerivAt_pair d1 d2, norm_sys_le b1.le b2.le b3.le⟩
    · obtain ⟨e1, e2⟩ := hC r hrT (has.trans hsr) (hrt.trans htt₀)
      exact e1.prodMk e2
  · intro t htT htt₀ hrd hS hat
    have hne := (T.isRightDense_iff_nhdsWithin_Ioi_neBot htT).mp hrd
    have hev : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi t] t, u s = 0 ∧ v s = 0 := by
      filter_upwards [(eventually_lt_nhds htt₀).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs hsmem
      exact hS s hsmem.1 hsmem.2 hs.le (hat.trans hsmem.2.le)
    obtain ⟨e1, e2⟩ := hC t htT hat htt₀.le
    exact ⟨eq_zero_of_eventually' e1 hne (hev.mono fun _ h ↦ h.1),
      eq_zero_of_eventually' e2 hne (hev.mono fun _ h ↦ h.2)⟩

end Core

/-! ### Theorem 4.5: uniqueness -/

/-- The coefficients of the system for `(x, p x^Δ)`. -/
theorem SelfAdjointHyp.rdContinuous_coeffs {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) :
    T.IsRdContinuous (fun t ↦ (p t)⁻¹) ∧ T.IsRdContinuous (fun t ↦ -q t) ∧
      T.IsRdContinuous (fun t ↦ -(q t * T.μ t * (p t)⁻¹)) :=
  ⟨hyp.rdContinuous_inv_p, hyp.rdContinuous_q.neg,
    ((hyp.rdContinuous_q.mul T.isRdContinuous_mu).mul hyp.rdContinuous_inv_p).neg⟩

/-- At a point where both satisfy `Lx = f`, the differences `x - y` and `p x^Δ - p y^Δ`
satisfy the system `u^Δ = v / p`, `v^Δ = -q u - (q μ / p) v`. -/
theorem sysAt_sub {p q f x y : ℝ → ℝ} {s : ℝ} (hs : s ∈ T) (hp : p s ≠ 0)
    (hx : T.DeltaDifferentiableAt x s) (hy : T.DeltaDifferentiableAt y s)
    (hqx : T.DeltaDifferentiableAt (quasiDeriv T p x) s)
    (hqy : T.DeltaDifferentiableAt (quasiDeriv T p y) s)
    (hLx : L T p q x s = f s) (hLy : L T p q y s = f s) :
    SysAt T (fun t ↦ x t - y t) (fun t ↦ quasiDeriv T p x t - quasiDeriv T p y t)
      (fun t ↦ (p t)⁻¹) (fun t ↦ -q t) (fun t ↦ -(q t * T.μ t * (p t)⁻¹)) s := by
  have dx := hx.hasDeltaDerivAt
  have dy := hy.hasDeltaDerivAt
  have ex := dx.apply_sigma hs
  have ey := dy.apply_sigma hs
  simp only [smul_eq_mul] at ex ey
  unfold L at hLx hLy
  have hinv : (p s)⁻¹ * p s = 1 := inv_mul_cancel₀ hp
  have qx : quasiDeriv T p x s = p s * T.deltaDeriv x s := rfl
  have qy : quasiDeriv T p y s = p s * T.deltaDeriv y s := rfl
  constructor
  · convert dx.sub dy using 1
    beta_reduce
    rw [qx, qy]
    linear_combination (T.deltaDeriv x s - T.deltaDeriv y s) * hinv
  · convert hqx.hasDeltaDerivAt.sub hqy.hasDeltaDerivAt using 1
    beta_reduce
    rw [qx, qy]
    linear_combination -(hLx - hLy) + q s * (ex - ey) -
      q s * T.μ s * (T.deltaDeriv x s - T.deltaDeriv y s) * hinv

theorem continuousWithinAt_quasiDeriv {p x : ℝ → ℝ} (hx : IsInD T p x) {s : ℝ}
    (hs : s ∈ T.kappa) : ContinuousWithinAt (quasiDeriv T p x) (T : Set ℝ) s :=
  (hx.2 s hs).mono_of_mem_nhdsWithin (eventually_mem_kappa hs)

/-- Points of `T` below a point of `T^κ` lie in `T^{κ²}`. -/
theorem mem_kappa2_of_lt {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T.kappa) (hst : s < t) :
    s ∈ kappa2 T :=
  ⟨T.mem_kappa_of_lt hs (T.kappa_subset ht) hst,
    mem_kappa_of_le (T.sigma_mem hs) ht (T.sigma_le_of_lt (T.kappa_subset ht) hst)⟩

/-- **Theorem 4.5** (uniqueness). Two solutions of `Lx = f` with the same initial values at
`t₀ ∈ T^κ` agree on `T`. -/
theorem IsSolution.eq_of_initial {p q f x y : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q f x) (hy : IsSolution T p q f y) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa)
    (h0 : x t₀ = y t₀) (h1 : T.deltaDeriv x t₀ = T.deltaDeriv y t₀) :
    ∀ t ∈ T, x t = y t := by
  obtain ⟨hc₁, hc₂, hc₃⟩ := hyp.rdContinuous_coeffs
  have ht₀T : t₀ ∈ T := T.kappa_subset ht₀
  have hD : ∀ s ∈ kappa2 T, SysAt T (fun t ↦ x t - y t)
      (fun t ↦ quasiDeriv T p x t - quasiDeriv T p y t)
      (fun t ↦ (p t)⁻¹) (fun t ↦ -q t) (fun t ↦ -(q t * T.μ t * (p t)⁻¹)) s :=
    fun s hs ↦ sysAt_sub (T.kappa_subset hs.1) (hyp.ne_zero s (T.kappa_subset hs.1))
      (hx.1.1 s hs.1) (hy.1.1 s hs.1) (hx.1.3 s hs) (hy.1.3 s hs) (hx.2 s hs) (hy.2 s hs)
  have hC : ∀ s ∈ T.kappa,
      ContinuousWithinAt (fun t ↦ x t - y t) (T : Set ℝ) s ∧
        ContinuousWithinAt (fun t ↦ quasiDeriv T p x t - quasiDeriv T p y t) (T : Set ℝ) s :=
    fun s hs ↦ ⟨((hx.1.1 s hs).hasDeltaDerivAt.continuousWithinAt (T.kappa_subset hs)).sub
        ((hy.1.1 s hs).hasDeltaDerivAt.continuousWithinAt (T.kappa_subset hs)),
      (continuousWithinAt_quasiDeriv hx.1 hs).sub (continuousWithinAt_quasiDeriv hy.1 hs)⟩
  have hu0 : x t₀ - y t₀ = 0 := by rw [h0, sub_self]
  have hv0 : quasiDeriv T p x t₀ - quasiDeriv T p y t₀ = 0 := by
    simp only [quasiDeriv, h1, sub_self]
  -- on `T^κ`
  have hk : ∀ t ∈ T.kappa, x t - y t = 0 ∧
      quasiDeriv T p x t - quasiDeriv T p y t = 0 := by
    intro t htk
    have htT := T.kappa_subset htk
    rcases le_total t₀ t with h | h
    · exact sys_eq_zero_fwd hc₁ hc₂ hc₃ ht₀T
        (fun s hs _ hst ↦ hD s (mem_kappa2_of_lt hs htk hst))
        (fun s hs _ hst ↦ hC s (mem_kappa_of_le hs htk hst)) hu0 hv0 t htT h le_rfl
    · exact sys_eq_zero_bwd hc₁ hc₂ hc₃ ht₀T
        (fun s hs _ hst ↦ hD s (mem_kappa2_of_lt hs ht₀ hst))
        (fun s hs _ hst ↦ hC s (mem_kappa_of_le hs ht₀ hst))
        (fun s _ _ _ ↦ by
          have e : ∀ m qq pi : ℝ, 1 + m * -(qq * m * pi) - m ^ 2 * pi * -qq = 1 :=
            fun _ _ _ ↦ by ring
          simp only [e]
          exact one_ne_zero) hu0 hv0 t htT le_rfl h
  intro t htT
  by_cases htk : t ∈ T.kappa
  · exact sub_eq_zero.mp (hk t htk).1
  -- `t` is a left-scattered maximum
  have ht₀t : t₀ < t := by
    rcases lt_or_ge t₀ t with h | h
    · exact h
    · exact absurd (mem_kappa_of_le htT ht₀ h) htk
  have hnld : ¬T.IsLeftDense t := fun h ↦ htk (T.mem_kappa_of_isLeftDense h)
  have hrt : T.ρ t < t := by
    rcases (T.rho_le t).lt_or_eq with h | h
    · exact h
    · exact absurd ⟨htT, h, t₀, ht₀T, ht₀t⟩ hnld
  have hls : T.IsLeftScattered t := ⟨htT, hrt⟩
  have hrT := T.rho_mem htT
  have hrk : T.ρ t ∈ T.kappa := T.mem_kappa_of_lt hrT htT hrt
  obtain ⟨hu, hv⟩ := hk _ hrk
  have hp := hyp.ne_zero _ hrT
  have ex := (hx.1.1 _ hrk).hasDeltaDerivAt.apply_sigma hrT
  have ey := (hy.1.1 _ hrk).hasDeltaDerivAt.apply_sigma hrT
  rw [T.sigma_rho_of_isLeftScattered hls] at ex ey
  simp only [quasiDeriv] at hv
  simp only [smul_eq_mul] at ex ey
  have hdd : T.deltaDeriv x (T.ρ t) - T.deltaDeriv y (T.ρ t) = 0 := by
    have : p (T.ρ t) * (T.deltaDeriv x (T.ρ t) - T.deltaDeriv y (T.ρ t)) = 0 := by
      linear_combination hv
    exact (mul_eq_zero.mp this).resolve_left hp
  linear_combination ex - ey + hu + T.μ (T.ρ t) * hdd

/-- **Theorem 4.5** (existence). For `f ∈ C_rd`, `t₀ ∈ T^κ` and any `x₀, x₀'` the initial value
problem `Lx = f`, `x(t₀) = x₀`, `x^Δ(t₀) = x₀'` has a solution on all of `T`. -/
theorem exists_isSolution {p q f : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hf : T.IsRdContinuous f)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) (x₀ x₀' : ℝ) :
    ∃ x, IsSolution T p q f x ∧ x t₀ = x₀ ∧ T.deltaDeriv x t₀ = x₀' := by
  obtain ⟨hc₁, hc₂, hc₃⟩ := hyp.rdContinuous_coeffs
  have hc : SysCoeffs T (fun t ↦ (p t)⁻¹) (fun t ↦ -q t) (fun t ↦ -(q t * T.μ t * (p t)⁻¹)) f :=
    ⟨hc₁, hc₂, hc₃, hf⟩
  have hreg : ∀ s ∈ T, 1 + T.μ s * -(q s * T.μ s * (p s)⁻¹) - T.μ s ^ 2 * (p s)⁻¹ * -q s ≠ 0 :=
    fun s _ ↦ by
      have e : 1 + T.μ s * -(q s * T.μ s * (p s)⁻¹) - T.μ s ^ 2 * (p s)⁻¹ * -q s = 1 := by ring
      rw [e]; exact one_ne_zero
  obtain ⟨u, v, hu0, hv0, hD⟩ :=
    exists_global_sol hc hreg (T.kappa_subset ht₀) x₀ (p t₀ * x₀')
  have hcu : ContinuousOn u (T : Set ℝ) := fun t ht ↦ (hD t ht).1.continuousWithinAt ht
  have hcv : ContinuousOn v (T : Set ℝ) := fun t ht ↦ (hD t ht).2.continuousWithinAt ht
  have hdd : ∀ t ∈ T.kappa, T.deltaDeriv u t = (p t)⁻¹ * v t := fun t ht ↦
    (hD t (T.kappa_subset ht)).1.deltaDeriv_eq ht
  have hqd : ∀ t ∈ T.kappa, quasiDeriv T p u t = v t := fun t ht ↦ by
    have hp := hyp.ne_zero t (T.kappa_subset ht)
    unfold quasiDeriv; rw [hdd t ht]; field_simp
  have hDq : ∀ t ∈ kappa2 T, T.HasDeltaDerivAt (quasiDeriv T p u)
      (-q t * u t + -(q t * T.μ t * (p t)⁻¹) * v t + f t) t := fun t ht ↦
    (hD t (T.kappa_subset ht.1)).2.congr_kappa_real ht fun s hs ↦ (hqd s hs).symm
  refine ⟨u, ⟨⟨fun t ht ↦ (hD t (T.kappa_subset ht)).1.deltaDifferentiableAt,
    (hcv.mono T.kappa_subset).congr fun t ht ↦ hqd t ht,
    fun t ht ↦ (hDq t ht).deltaDifferentiableAt,
    ⟨_, hc.rd₂ hcu hcv, fun t ht ↦ (hDq t ht).deltaDeriv_eq ht.1⟩⟩, fun t ht ↦ ?_⟩, hu0, ?_⟩
  · have htT := T.kappa_subset ht.1
    have hp := hyp.ne_zero t htT
    have hσ := (hD t htT).1.apply_sigma htT
    rw [smul_eq_mul] at hσ
    unfold L
    rw [(hDq t ht).deltaDeriv_eq ht.1, hσ]
    field_simp
    ring
  · have hp := hyp.ne_zero t₀ (T.kappa_subset ht₀)
    rw [hdd t₀ ht₀, hv0]
    field_simp

/-- Uniqueness on an interval: two solutions of `Lx = f` on `[a, b]` (`b ∈ T^{κ²}`) with the
same initial values at `a` agree on `[a, σ²(b)]`, and so do their derivatives at `σ(b)`. -/
theorem IsSolutionOn.eq_of_initial' {p q f x y : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ kappa2 T) (hab : a ≤ b) (hx : IsSolutionOn T p q f x a b)
    (hy : IsSolutionOn T p q f y a b) (h0 : x a = y a)
    (h1 : T.deltaDeriv x a = T.deltaDeriv y a) :
    (∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → x t = y t) ∧
      T.deltaDeriv x (T.σ b) = T.deltaDeriv y (T.σ b) := by
  obtain ⟨hc₁, hc₂, hc₃⟩ := hyp.rdContinuous_coeffs
  have hbT : b ∈ T := T.kappa_subset hb.1
  have hbσ : b ≤ T.σ b := T.le_sigma b
  have hD : ∀ s ∈ T, a ≤ s → s ≤ b → SysAt T (fun t ↦ x t - y t)
      (fun t ↦ quasiDeriv T p x t - quasiDeriv T p y t)
      (fun t ↦ (p t)⁻¹) (fun t ↦ -q t) (fun t ↦ -(q t * T.μ t * (p t)⁻¹)) s :=
    fun s hs has hsb ↦ sysAt_sub hs (hyp.ne_zero s hs) (hx.1 s hs has (hsb.trans hbσ))
      (hy.1 s hs has (hsb.trans hbσ)) (hx.2 s hs has hsb).1 (hy.2 s hs has hsb).1
      (hx.2 s hs has hsb).2 (hy.2 s hs has hsb).2
  have hu0 : x a - y a = 0 := by rw [h0, sub_self]
  have hv0 : quasiDeriv T p x a - quasiDeriv T p y a = 0 := by
    simp only [quasiDeriv, h1, sub_self]
  have hI := sys_eq_zero_fwd hc₁ hc₂ hc₃ ha (fun s hs has hsb ↦ hD s hs has hsb.le)
    (fun s hs has hsb ↦ ⟨(((hx.1 s hs has (hsb.trans hbσ)).hasDeltaDerivAt.continuousWithinAt
        hs).sub ((hy.1 s hs has (hsb.trans hbσ)).hasDeltaDerivAt.continuousWithinAt hs)),
      (((hx.2 s hs has hsb).1.hasDeltaDerivAt.continuousWithinAt hs).sub
        ((hy.2 s hs has hsb).1.hasDeltaDerivAt.continuousWithinAt hs))⟩) hu0 hv0
  -- the point `σ(b)`
  obtain ⟨hub, hvb⟩ := hI b hbT hab le_rfl
  obtain ⟨d1, d2⟩ := hD b hbT hab le_rfl
  have eu := d1.apply_sigma hbT
  have ev := d2.apply_sigma hbT
  simp only [smul_eq_mul] at eu ev
  have huσ : x (T.σ b) - y (T.σ b) = 0 := by
    have : x (T.σ b) - y (T.σ b) = (x b - y b) + T.μ b *
        ((p b)⁻¹ * (quasiDeriv T p x b - quasiDeriv T p y b)) := eu
    rw [this, hub, hvb]; ring
  have hvσ : quasiDeriv T p x (T.σ b) - quasiDeriv T p y (T.σ b) = 0 := by
    have : quasiDeriv T p x (T.σ b) - quasiDeriv T p y (T.σ b) =
        (quasiDeriv T p x b - quasiDeriv T p y b) + T.μ b * (-q b * (x b - y b) +
          -(q b * T.μ b * (p b)⁻¹) * (quasiDeriv T p x b - quasiDeriv T p y b)) := ev
    rw [this, hub, hvb]; ring
  -- the point `σ²(b)`
  have hσT : T.σ b ∈ T := T.sigma_mem hbT
  have hpσ := hyp.ne_zero _ hσT
  have hxσ := (hx.1 _ hσT (hab.trans hbσ) le_rfl).hasDeltaDerivAt.apply_sigma hσT
  have hyσ := (hy.1 _ hσT (hab.trans hbσ) le_rfl).hasDeltaDerivAt.apply_sigma hσT
  simp only [smul_eq_mul] at hxσ hyσ
  have hdd : T.deltaDeriv x (T.σ b) - T.deltaDeriv y (T.σ b) = 0 := by
    have : p (T.σ b) * (T.deltaDeriv x (T.σ b) - T.deltaDeriv y (T.σ b)) = 0 := by
      simp only [quasiDeriv] at hvσ
      linear_combination hvσ
    exact (mul_eq_zero.mp this).resolve_left hpσ
  have huσσ : x (T.σ (T.σ b)) - y (T.σ (T.σ b)) = 0 := by
    linear_combination hxσ - hyσ + huσ + T.μ (T.σ b) * hdd
  refine ⟨fun t ht hat htb ↦ ?_, sub_eq_zero.mp hdd⟩
  rcases le_or_gt t b with h | h
  · exact sub_eq_zero.mp (hI t ht hat h).1
  have h2 : T.σ b ≤ t := T.sigma_le_of_lt ht h
  rcases h2.lt_or_eq with h3 | h3
  · have h4 : T.σ (T.σ b) ≤ t := T.sigma_le_of_lt ht h3
    rw [le_antisymm htb h4]
    exact sub_eq_zero.mp huσσ
  · rw [← h3]
    exact sub_eq_zero.mp huσ

/-- Uniqueness on an interval: two solutions of `Lx = f` on `[a, b]` (`b ∈ T^{κ²}`) with the
same initial values at `a` agree on `[a, σ²(b)]`. -/
theorem IsSolutionOn.eq_of_initial {p q f x y : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ kappa2 T) (hab : a ≤ b) (hx : IsSolutionOn T p q f x a b)
    (hy : IsSolutionOn T p q f y a b) (h0 : x a = y a)
    (h1 : T.deltaDeriv x a = T.deltaDeriv y a) :
    ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → x t = y t :=
  (IsSolutionOn.eq_of_initial' hyp ha hb hab hx hy h0 h1).1

/-- **Theorem 4.5.** The initial value problem has exactly one solution on `T`. -/
theorem existsUnique_isSolution {p q f : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hf : T.IsRdContinuous f) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) (x₀ x₀' : ℝ) :
    ∃ x, (IsSolution T p q f x ∧ x t₀ = x₀ ∧ T.deltaDeriv x t₀ = x₀') ∧
      ∀ y, IsSolution T p q f y → y t₀ = x₀ → T.deltaDeriv y t₀ = x₀' → ∀ t ∈ T, y t = x t := by
  obtain ⟨x, hx, h0, h1⟩ := exists_isSolution hyp hf ht₀ x₀ x₀'
  exact ⟨x, ⟨hx, h0, h1⟩, fun y hy hy0 hy1 ↦
    hy.eq_of_initial hyp hx ht₀ (hy0.trans h0.symm) (hy1.trans h1.symm)⟩

end TimeScale.SelfAdjoint
