/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Higher.GeneralizedZeros

/-!
# Rolle's theorem for generalized zeros (Bohner & Peterson, §5.5, Remark 5.126, Theorem 5.127)

Throughout, `D : ℕ → ℝ → ℝ` is a chain of `Δ`-derivatives (`D k = y^{Δ^k}`), and
`fun i ↦ D (i + 1)` is the corresponding chain for `y^Δ`.

## Counting generalized zeros (Remark 5.126)

A list `[(t₁, k₁), …, (t_r, k_r)]` is a *GZ list* (`TimeScale.Systems.IsGZList`) if each `t_i ∈ T`, `k_i ≥ 1`,
`y` has a GZ of order at least `k_i` at `t_i`, and `σ^{k_i - 1}(t_i) < t_{i+1}`. Then `y` has at
least `k₁ + ⋯ + k_r` GZs, counting multiplicities. `TimeScale.Systems.HasGZsOn T D n a b N` says that there is
such a list with all `t_i ∈ [a, b]`, all `k_i ≤ n`, and `k₁ + ⋯ + k_r ≥ N`.

## Main statements

* `TimeScale.Systems.HasGZ.deriv`: step (i) of the proof of Theorem 5.127.
* `TimeScale.Systems.chain_iterate_sigma_eq_zero`: the direction of Lemma 5.124 that the proof uses (the full
  lemma is in `TimeScale.Systems/Higher/RolleLemma.lean`).
* `TimeScale.Systems.pos_mul_of_not_hasGZ`: `y^Δ` has constant sign on an interval without GZs of `y^Δ`.
* `TimeScale.Systems.exists_gz_deriv_of_gz_one`, `TimeScale.Systems.exists_gz_deriv_of_zero`,
  `TimeScale.Systems.exists_gz_deriv_of_gz`: step (ii) (through steps (iii) and (iv)).
* **Theorem 5.127** (Rolle's theorem): `TimeScale.Systems.rolle`.

## Implementation notes

The book's proof of step (ii) applies steps (iii) and (iv) on `[r, s)` with `r = σ^{m-1}(t)`.
When `σ^{m-2}(t)` is right-dense, this `r` equals `σ^{m-2}(t)`, and a GZ of `y^Δ` at `r` would
be counted twice. We instead find the new GZ of `y^Δ` in the open interval `(σ^{m-2}(t), s)`
(`TimeScale.Systems.exists_gz_deriv_of_zero`), which only needs `y(σ^{m-2}(t)) = 0`. See note 72 in
`FORMALIZATION_NOTES.md`.

We assume that `y` is twice `Δ`-differentiable (`2 ≤ n`), so that `y^Δ` is continuous; the
book's proof uses that `y^Δ` has constant sign between GZs.
-/

@[expose] public section
open Set Filter Topology

namespace TimeScale.Systems

open TimeScale

variable {T : TimeScale}

/-! ### Elementary facts and step (i) -/

/-- A GZ of order at least `k` is a GZ of order at least `j` for `j ≤ k`. -/
theorem HasGZ.mono {D : ℕ → ℝ → ℝ} {k j : ℕ} {t : ℝ} (h : HasGZ T D k t) (hjk : j ≤ k) :
    HasGZ T D j t := by
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl fun i hi ↦ h i (by omega)
  · rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact Or.inr ⟨h, h'⟩
    · exact Or.inl fun i hi ↦ h i (by omega)

/-- A GZ of order at least `1`: `y(t) = 0` or `y(ρ(t)) y(t) < 0`. -/
theorem hasGZ_one_iff {D : ℕ → ℝ → ℝ} {t : ℝ} :
    HasGZ T D 1 t ↔ D 0 t = 0 ∨ D 0 (T.ρ t) * D 0 t < 0 := by
  simp [HasGZ]

/-- **Step (i) of the proof of Theorem 5.127.** If `y` has a GZ of order at least `m` at `t`,
then `y^Δ` has a GZ of order at least `m - 1` at `t`. -/
theorem HasGZ.deriv {D : ℕ → ℝ → ℝ} {m : ℕ} {t : ℝ} (h : HasGZ T D m t) :
    HasGZ T (fun i ↦ D (i + 1)) (m - 1) t := by
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl fun i hi ↦ h (i + 1) (by omega)
  · rcases Nat.lt_or_ge m 2 with hm | hm
    · exact Or.inl fun i hi ↦ by omega
    · refine Or.inr ⟨fun i hi ↦ h (i + 1) (by omega), ?_⟩
      have : m - 1 - 1 + 1 = m - 1 := by omega
      simpa only [this] using h'

theorem iterate_sigma_mem {t : ℝ} (ht : t ∈ T) (j : ℕ) : T.σ^[j] t ∈ T := by
  induction j with
  | zero => exact ht
  | succ j ih => rw [Function.iterate_succ_apply']; exact T.sigma_mem ih

theorem le_iterate_sigma (t : ℝ) (j : ℕ) : t ≤ T.σ^[j] t := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trans (T.le_sigma _)

/-- Outside `T^κ`, `σ` fixes the point. -/
theorem sigma_eq_self_of_not_mem_kappa {t : ℝ} (ht : t ∈ T) (h : t ∉ T.kappa) : T.σ t = t := by
  rw [T.mem_kappa_iff] at h
  push Not at h
  exact T.sigma_eq_self_of_isGreatest (h ht).1

/-- **Lemma 5.124** (the direction used here). If `y^{Δ^i}(t) = 0` for `i < k`, then
`y^{Δ^i}(σ^j(t)) = 0` whenever `i + j < k`. In particular `y(σ^j(t)) = 0` for `j < k`. -/
theorem chain_iterate_sigma_eq_zero {D : ℕ → ℝ → ℝ} {n k : ℕ} (hD : IsDeltaChain T D n)
    (hk : k ≤ n + 1) {t : ℝ} (ht : t ∈ T) (h0 : ∀ i < k, D i t = 0) :
    ∀ j i, i + j < k → D i (T.σ^[j] t) = 0 := by
  intro j
  induction j with
  | zero => intro i hi; exact h0 i (by omega)
  | succ j ih =>
    intro i hi
    have hτ := iterate_sigma_mem ht j
    rw [Function.iterate_succ_apply']
    by_cases hκ : T.σ^[j] t ∈ T.kappa
    · rw [(hD i (by omega) _ hκ).apply_sigma hτ, ih i (by omega), ih (i + 1) (by omega),
        smul_zero, add_zero]
    · rw [sigma_eq_self_of_not_mem_kappa hτ hκ]
      exact ih i (by omega)

/-! ### Sign and monotonicity lemmas -/

private theorem pos_mul_of_pos_mul {a b c : ℝ} (h1 : 0 < a * b) (h2 : 0 < b * c) :
    0 < a * c := by
  have h : 0 < a * c * b ^ 2 := by
    have := mul_pos h1 h2
    linarith [show a * c * b ^ 2 = a * b * (b * c) by ring]
  by_contra hac
  push Not at hac
  nlinarith [sq_nonneg b]

/-- **Sign constancy.** If `w` is continuous on `T` and has no GZ in `[b, s)`, then `w` has the
sign of `w(b)` on `[b, s)`. -/
theorem pos_mul_of_not_hasGZ {w : ℝ → ℝ} (hw : ContinuousOn w T) {b s : ℝ} (hb : b ∈ T)
    (h : ∀ τ ∈ T, b ≤ τ → τ < s → w τ ≠ 0 ∧ 0 ≤ w (T.ρ τ) * w τ) :
    ∀ τ ∈ T, b ≤ τ → τ < s → 0 < w b * w τ := by
  refine T.induction_filter (S := fun τ ↦ τ < s → 0 < w b * w τ) hb ?_ ?_ ?_ ?_
  · intro hbs
    exact mul_self_pos.mpr (h b hb le_rfl hbs).1
  · intro τ hτ hbτ hrs ih hσs
    have hτs : τ < s := hrs.lt_sigma.trans hσs
    have h1 := ih hτs
    obtain ⟨hne, hnn⟩ := h (T.σ τ) (T.sigma_mem hτ) (hbτ.trans hrs.lt_sigma.le) hσs
    rw [T.rho_sigma_of_isRightScattered hrs] at hnn
    have hwτ : w τ ≠ 0 := by rintro h0; simp [h0] at h1
    exact pos_mul_of_pos_mul h1 (lt_of_le_of_ne hnn (mul_ne_zero hwτ hne).symm)
  · intro τ hτ hbτ _ ih
    by_cases hτs : τ < s
    · have hc : ContinuousWithinAt (fun x ↦ w b * w x) T τ :=
        continuousWithinAt_const.mul (hw τ hτ)
      have hev : ∀ᶠ x in 𝓝[T] τ, 0 < w b * w x := hc.eventually (eventually_gt_nhds (ih hτs))
      filter_upwards [nhdsWithin_mono _ inter_subset_left hev] with x hx _ using hx
    · filter_upwards [self_mem_nhdsWithin] with x hx hxs
      exact (hτs (lt_trans hx.2 hxs)).elim
  · intro τ hτ hbτ hld ih hτs
    obtain ⟨hne, -⟩ := h τ hτ hbτ.le hτs
    have hwb : w b ≠ 0 := (h b hb le_rfl (hbτ.trans hτs)).1
    have := (T.isLeftDense_iff_nhdsWithin_Iio_neBot hτ).mp hld
    have hc : ContinuousWithinAt (fun x ↦ w b * w x) ((T : Set ℝ) ∩ Iio τ) τ :=
      (continuousWithinAt_const.mul (hw τ hτ)).mono inter_subset_left
    have hev : ∀ᶠ x in 𝓝[(T : Set ℝ) ∩ Iio τ] τ, 0 ≤ w b * w x := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hbτ)] with x hx hbx
      exact (ih x hx.1 (le_of_lt hbx) hx.2 (lt_trans hx.2 hτs)).le
    exact lt_of_le_of_ne (ge_of_tendsto hc hev) (mul_ne_zero hwb hne).symm

/-- Sign constancy on an open interval `(L, s)` without GZs of `w`. -/
theorem pos_mul_of_not_hasGZ_Ioo {w : ℝ → ℝ} (hw : ContinuousOn w T) {L s : ℝ}
    (h : ∀ τ ∈ T, L < τ → τ < s → w τ ≠ 0 ∧ 0 ≤ w (T.ρ τ) * w τ)
    {u : ℝ} (hu : u ∈ T) (hLu : L < u) (hus : u < s) {τ : ℝ} (hτ : τ ∈ T) (hLτ : L < τ)
    (hτs : τ < s) : 0 < w u * w τ := by
  rcases le_total u τ with huτ | hτu
  · exact pos_mul_of_not_hasGZ hw hu (fun x hx hux hxs ↦ h x hx (hLu.trans_le hux) hxs)
      τ hτ huτ hτs
  · rw [mul_comm]
    exact pos_mul_of_not_hasGZ hw hτ (fun x hx hτx hxs ↦ h x hx (hLτ.trans_le hτx) hxs)
      u hu hτu hus

/-- If `f^Δ = f' ≥ 0` on `[r, x)` and `f'` is continuous, then `f(r) ≤ f(x)`. -/
theorem le_of_deriv_nonneg {f f' : ℝ → ℝ} (hf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hf' : ContinuousOn f' T) {r x : ℝ} (hr : r ∈ T) (hx : x ∈ T) (hrx : r ≤ x)
    (hpos : ∀ τ ∈ T, r ≤ τ → τ < x → 0 ≤ f' τ) : f r ≤ f x := by
  have hrd : T.IsRdContinuous f' := .of_continuousOn hf'
  have h := T.deltaIntegral_mono (f := fun _ ↦ (0 : ℝ)) (g := f')
    (.of_continuousOn continuousOn_const) hrd hr hx hrx
    (fun τ hτ ↦ hpos τ hτ.1 hτ.2.1 hτ.2.2)
  rw [T.deltaIntegral_const hr hx, smul_zero,
    T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrd hf hr hx] at h
  linarith

/-- If `f^Δ = f' > 0` on `[r, x)` with `r < x` and `f'` is continuous, then `f(r) < f(x)`. -/
theorem lt_of_deriv_pos {f f' : ℝ → ℝ} (hf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hf' : ContinuousOn f' T) {r x : ℝ} (hr : r ∈ T) (hx : x ∈ T) (hrx : r < x)
    (hpos : ∀ τ ∈ T, r ≤ τ → τ < x → 0 < f' τ) : f r < f x := by
  have hκ : r ∈ T.kappa := T.mem_kappa_of_lt hr hx hrx
  have hp := hpos r hr le_rfl hrx
  rcases T.sigma_eq_self_or_isRightScattered hr with hσ | hrs
  · have hev := hf r hκ (f' r / 2) (by positivity)
    rw [hσ] at hev
    have := (T.isRightDense_iff_nhdsWithin_Ioi_neBot hr).mp ⟨hr, hσ, x, hx, hrx⟩
    have hev' : ∀ᶠ u in 𝓝[(T : Set ℝ) ∩ Ioi r] r, u ∈ T ∧ r < u ∧ u < x ∧ f r < f u := by
      filter_upwards [nhdsWithin_mono _ inter_subset_left hev, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds hrx)] with u hu hu' hux
      refine ⟨hu'.1, hu'.2, hux, ?_⟩
      have hru : 0 < u - r := sub_pos.mpr hu'.2
      rw [Real.norm_eq_abs, smul_eq_mul, abs_sub_comm r u, abs_of_pos hru] at hu
      have h1 := (abs_le.mp hu).2
      have h2 := mul_pos hru hp
      nlinarith
    obtain ⟨u, huT, hru, hux, hfu⟩ := hev'.exists
    exact hfu.trans_le (le_of_deriv_nonneg hf hf' huT hx hux.le
      fun τ hτ hτu hτx ↦ (hpos τ hτ (hru.le.trans hτu) hτx).le)
  · have h1 := (hf r hκ).apply_sigma hr
    rw [smul_eq_mul] at h1
    have h2 := le_of_deriv_nonneg hf hf' (T.sigma_mem hr) hx (T.sigma_le_of_lt hx hrx)
      fun τ hτ hστ hτx ↦ (hpos τ hτ ((T.le_sigma r).trans hστ) hτx).le
    have := mul_pos hrs.mu_pos hp
    linarith

/-- Turning "`c y(ρ(s)) ≥ 0` and `c y(s) > 0`" into "no GZ of `y` at `s`". -/
theorem not_hasGZ_one_of_mul {D : ℕ → ℝ → ℝ} {s c : ℝ} (hnn : 0 ≤ c * D 0 (T.ρ s))
    (hpos : 0 < c * D 0 s) : ¬HasGZ T D 1 s := by
  rw [hasGZ_one_iff]
  rintro (h | h)
  · rw [h, mul_zero] at hpos
    exact lt_irrefl _ hpos
  · have hc : c ≠ 0 := by rintro rfl; simp at hpos
    have hc2 : 0 < c ^ 2 := by positivity
    nlinarith [mul_nonneg hnn hpos.le, mul_neg_of_pos_of_neg hc2 h]

/-! ### Step (ii) of the proof of Theorem 5.127 -/

/-- Unpacking "no GZ of `y^Δ` at `τ`". -/
theorem not_hasGZ_deriv_iff {D : ℕ → ℝ → ℝ} {τ : ℝ} :
    ¬HasGZ T (fun i ↦ D (i + 1)) 1 τ ↔ D 1 τ ≠ 0 ∧ 0 ≤ D 1 (T.ρ τ) * D 1 τ := by
  rw [hasGZ_one_iff]
  simp only [zero_add, not_or, not_lt]

/-- **Steps (ii)–(iv), order one.** If `y` has GZs at `t < s`, then `y^Δ` has a GZ in
`[t, s)`. -/
theorem exists_gz_deriv_of_gz_one {D : ℕ → ℝ → ℝ} (hD : IsDeltaChain T D 2) {t s : ℝ}
    (ht : t ∈ T) (hs : s ∈ T) (hts : t < s) (hgt : HasGZ T D 1 t) (hgs : HasGZ T D 1 s) :
    ∃ u ∈ T, t ≤ u ∧ u < s ∧ HasGZ T (fun i ↦ D (i + 1)) 1 u := by
  by_contra hno
  push Not at hno
  have hno' : ∀ τ ∈ T, t ≤ τ → τ < s → D 1 τ ≠ 0 ∧ 0 ≤ D 1 (T.ρ τ) * D 1 τ :=
    fun τ hτ h1 h2 ↦ not_hasGZ_deriv_iff.mp (hno τ hτ h1 h2)
  have hder : ∀ τ ∈ T.kappa, T.HasDeltaDerivAt (D 0) (D 1 τ) τ := hD 0 (by norm_num)
  have hcont : ContinuousOn (D 1) T := T.continuousOn_of_hasDeltaDerivAt (hD 1 (by norm_num))
  have hsc := pos_mul_of_not_hasGZ hcont ht hno'
  -- `F = c y` is increasing on `[t, s]` whenever `c y^Δ ≥ 0` there
  have hF : ∀ c : ℝ, ∀ τ ∈ T.kappa, T.HasDeltaDerivAt (fun x ↦ c * D 0 x) (c * D 1 τ) τ :=
    fun c τ hτ ↦ (hder τ hτ).const_mul c
  have hFc : ∀ c : ℝ, ContinuousOn (fun x ↦ c * D 1 x) T := fun c ↦ continuousOn_const.mul hcont
  have hρs : t ≤ T.ρ s := T.le_rho_of_lt ht hts
  rw [hasGZ_one_iff] at hgt
  rcases hgt with h0 | hlt
  · -- (iii): `y(t) = 0`
    set c := D 1 t
    have hpos : ∀ τ ∈ T, t ≤ τ → τ < s → 0 < c * D 1 τ := hsc
    have h1 := le_of_deriv_nonneg (hF c) (hFc c) ht (T.rho_mem hs) hρs
      fun τ hτ h1 h2 ↦ (hpos τ hτ h1 (h2.trans_le (T.rho_le s))).le
    have h2 := lt_of_deriv_pos (hF c) (hFc c) ht hs hts hpos
    simp only [h0, mul_zero] at h1 h2
    exact not_hasGZ_one_of_mul h1 h2 hgs
  · -- (iv): `y(ρ(t)) y(t) < 0`
    have hls := isLeftScattered_of_gz ht hlt
    have hρκ : T.ρ t ∈ T.kappa := T.mem_kappa_of_lt (T.rho_mem ht) ht hls.rho_lt
    have hσρ := T.sigma_rho_of_isLeftScattered hls
    have h1 := (hder _ hρκ).apply_sigma (T.rho_mem ht)
    rw [hσρ, smul_eq_mul] at h1
    have hμ : 0 < T.μ (T.ρ t) := (T.mu_pos_iff _).mpr (by rw [hσρ]; exact hls.rho_lt)
    set d := D 0 t
    have hdρ : 0 < d * D 1 (T.ρ t) := by
      have : T.μ (T.ρ t) * (d * D 1 (T.ρ t)) = d * d - D 0 (T.ρ t) * d := by
        have e : T.μ (T.ρ t) * D 1 (T.ρ t) = d - D 0 (T.ρ t) := by linarith
        linear_combination d * e
      have : 0 < T.μ (T.ρ t) * (d * D 1 (T.ρ t)) := by
        rw [this]; nlinarith [mul_self_nonneg d]
      exact (mul_pos_iff_of_pos_left hμ).mp this
    obtain ⟨hne, hnn⟩ := hno' t ht le_rfl hts
    have hρne : D 1 (T.ρ t) ≠ 0 := by rintro h; simp [h] at hdρ
    have hdt : 0 < d * D 1 t :=
      pos_mul_of_pos_mul hdρ (lt_of_le_of_ne hnn (mul_ne_zero hρne hne).symm)
    have hpos : ∀ τ ∈ T, t ≤ τ → τ < s → 0 ≤ d * D 1 τ :=
      fun τ hτ h1 h2 ↦ (pos_mul_of_pos_mul hdt (hsc τ hτ h1 h2)).le
    have hdd : 0 < d * d := mul_self_pos.mpr (by rintro h; simp [h] at hdt)
    have h2 := le_of_deriv_nonneg (hF d) (hFc d) ht (T.rho_mem hs) hρs
      fun τ hτ h1 h2 ↦ hpos τ hτ h1 (h2.trans_le (T.rho_le s))
    have h3 := le_of_deriv_nonneg (hF d) (hFc d) ht hs hts.le hpos
    exact not_hasGZ_one_of_mul (hdd.trans_le h2).le (hdd.trans_le h3) hgs

/-- **Steps (ii)–(iv), the zero case.** If `y(L) = 0`, `σ(L) < s`, and `y` has a GZ at `s`, then
`y^Δ` has a GZ in the open interval `(L, s)`. -/
theorem exists_gz_deriv_of_zero {D : ℕ → ℝ → ℝ} (hD : IsDeltaChain T D 2) {L s : ℝ}
    (hL : L ∈ T) (hs : s ∈ T) (hLs : T.σ L < s) (hy : D 0 L = 0) (hgs : HasGZ T D 1 s) :
    ∃ u ∈ T, L < u ∧ u < s ∧ HasGZ T (fun i ↦ D (i + 1)) 1 u := by
  by_contra hno
  push Not at hno
  have hno' : ∀ τ ∈ T, L < τ → τ < s → D 1 τ ≠ 0 ∧ 0 ≤ D 1 (T.ρ τ) * D 1 τ :=
    fun τ hτ h1 h2 ↦ not_hasGZ_deriv_iff.mp (hno τ hτ h1 h2)
  have hder : ∀ τ ∈ T.kappa, T.HasDeltaDerivAt (D 0) (D 1 τ) τ := hD 0 (by norm_num)
  have hcont : ContinuousOn (D 1) T := T.continuousOn_of_hasDeltaDerivAt (hD 1 (by norm_num))
  have hLs' : L < s := (T.le_sigma L).trans_lt hLs
  obtain ⟨u, hu, hLu, hus, hcL⟩ : ∃ u ∈ T, L < u ∧ u < s ∧ 0 ≤ D 1 u * D 1 L := by
    rcases T.sigma_eq_self_or_isRightScattered hL with hσ | hrs
    · have := (T.isRightDense_iff_nhdsWithin_Ioi_neBot hL).mp ⟨hL, hσ, s, hs, hLs'⟩
      have hev : ∀ᶠ u in 𝓝[(T : Set ℝ) ∩ Ioi L] L, u ∈ T ∧ L < u ∧ u < s := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hLs')]
          with u hu hus using ⟨hu.1, hu.2, hus⟩
      obtain ⟨u, hu, hLu, hus⟩ := hev.exists
      refine ⟨u, hu, hLu, hus, ?_⟩
      have hc : ContinuousWithinAt (fun x ↦ D 1 u * D 1 x) ((T : Set ℝ) ∩ Ioi L) L :=
        (continuousWithinAt_const.mul (hcont L hL)).mono inter_subset_left
      refine ge_of_tendsto hc ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hLs')]
        with x hx hxs
      exact (pos_mul_of_not_hasGZ_Ioo hcont hno' hu hLu hus hx.1 hx.2 hxs).le
    · refine ⟨T.σ L, T.sigma_mem hL, hrs.lt_sigma, hLs, ?_⟩
      have := (hno' _ (T.sigma_mem hL) hrs.lt_sigma hLs).2
      rwa [T.rho_sigma_of_isRightScattered hrs, mul_comm] at this
  set c := D 1 u
  have hpos : ∀ τ ∈ T, L ≤ τ → τ < s → 0 ≤ c * D 1 τ := by
    intro τ hτ hLτ hτs
    rcases eq_or_lt_of_le hLτ with rfl | hLτ'
    · exact hcL
    · exact (pos_mul_of_not_hasGZ_Ioo hcont hno' hu hLu hus hτ hLτ' hτs).le
  have hF : ∀ τ ∈ T.kappa, T.HasDeltaDerivAt (fun x ↦ c * D 0 x) (c * D 1 τ) τ :=
    fun τ hτ ↦ (hder τ hτ).const_mul c
  have hFc : ContinuousOn (fun x ↦ c * D 1 x) T := continuousOn_const.mul hcont
  have h1 := le_of_deriv_nonneg hF hFc hL (T.rho_mem hs) (T.le_rho_of_lt hL hLs')
    fun τ hτ h1 h2 ↦ hpos τ hτ h1 (h2.trans_le (T.rho_le s))
  have h2 := le_of_deriv_nonneg hF hFc hL hu hLu.le
    fun τ hτ h1 h2 ↦ hpos τ hτ h1 (h2.trans hus)
  have h3 := lt_of_deriv_pos hF hFc hu hs hus
    fun τ hτ h1 h2 ↦ pos_mul_of_not_hasGZ_Ioo hcont hno' hu hLu hus hτ (hLu.trans_le h1) h2
  simp only [hy, mul_zero] at h1 h2
  exact not_hasGZ_one_of_mul h1 (h2.trans_lt h3) hgs

/-- **Step (ii) of the proof of Theorem 5.127, order at least two.** If `y` has a GZ of order at
least `m ≥ 2` at `t` and a GZ at `s` with `σ^{m-1}(t) < s`, then `y^Δ` has a GZ in
`(σ^{m-2}(t), s)`. Together with step (i), `y^Δ` has at least `m` GZs in `[t, s)`. -/
theorem exists_gz_deriv_of_gz {D : ℕ → ℝ → ℝ} {n m : ℕ} (hD : IsDeltaChain T D n)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n + 2) {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T)
    (hgt : HasGZ T D m t) (hgs : HasGZ T D 1 s) (hts : T.σ^[m - 1] t < s) :
    ∃ u ∈ T, T.σ^[m - 2] t < u ∧ u < s ∧ HasGZ T (fun i ↦ D (i + 1)) 1 u := by
  have h0 : ∀ i < m - 1, D i t = 0 := by
    rcases hgt with h | ⟨h, -⟩
    exacts [fun i hi ↦ h i (by omega), h]
  have hy := chain_iterate_sigma_eq_zero hD (by omega) ht h0 (m - 2) 0 (by omega)
  have hσ : T.σ (T.σ^[m - 2] t) = T.σ^[m - 1] t := by
    rw [← Function.iterate_succ_apply' T.σ, show (m - 2).succ = m - 1 by omega]
  exact exists_gz_deriv_of_zero (fun j hj ↦ hD j (by omega)) (iterate_sigma_mem ht _) hs
    (hσ ▸ hts) hy hgs

/-! ### Counting generalized zeros and Rolle's theorem -/

/-- **Remark 5.126.** `[(t₁, k₁), …, (t_r, k_r)]` is a list of GZs of `y`: each `t_i ∈ T`,
`k_i ≥ 1`, `y` has a GZ of order at least `k_i` at `t_i`, and `σ^{k_i - 1}(t_i) < t_{i+1}`.
Then `y` has at least `k₁ + ⋯ + k_r` GZs, counting multiplicities. -/
def IsGZList (T : TimeScale) (D : ℕ → ℝ → ℝ) : List (ℝ × ℕ) → Prop
  | [] => True
  | p :: l => p.1 ∈ T ∧ 1 ≤ p.2 ∧ HasGZ T D p.2 p.1 ∧
      (∀ q ∈ l.head?, T.σ^[p.2 - 1] p.1 < q.1) ∧ IsGZList T D l

/-- `y` (with `D k = y^{Δ^k}`) has at least `N` GZs on `[a, b]`, counting multiplicities, all of
order at most `n`. -/
def HasGZsOn (T : TimeScale) (D : ℕ → ℝ → ℝ) (n : ℕ) (a b : ℝ) (N : ℕ) : Prop :=
  ∃ l : List (ℝ × ℕ), IsGZList T D l ∧ (∀ p ∈ l, p.1 ∈ Icc a b ∧ p.2 ≤ n) ∧
    N ≤ (l.map Prod.snd).sum

/-- The list form of Rolle's theorem: from a GZ list of `y` with sum `S`, build a GZ list of `y^Δ`
with sum at least `S - 1`, whose points lie between the first and the last point of the original
list. -/
theorem rolle_list {D : ℕ → ℝ → ℝ} {n : ℕ} (hD : IsDeltaChain T D n) (hn : 2 ≤ n) :
    ∀ l : List (ℝ × ℕ), IsGZList T D l → (∀ p ∈ l, p.2 ≤ n) →
      ∃ l' : List (ℝ × ℕ), IsGZList T (fun i ↦ D (i + 1)) l' ∧
        (∀ q ∈ l', (∀ p ∈ l.head?, p.1 ≤ q.1) ∧ (∃ p ∈ l, q.1 ≤ p.1) ∧ q.2 ≤ n - 1) ∧
        (l.map Prod.snd).sum ≤ (l'.map Prod.snd).sum + 1
  | [], _, _ => ⟨[], trivial, by simp, by simp⟩
  | p :: l, hl, hln => by
    obtain ⟨hpT, hp1, hpgz, hhead, hl⟩ := hl
    obtain ⟨l', hl', hinv, hsum⟩ :=
      rolle_list hD hn l hl (fun q hq ↦ hln q (List.mem_cons_of_mem _ hq))
    have hpn := hln p (by simp)
    cases l with
    | nil =>
      rcases Nat.lt_or_ge p.2 2 with h | h
      · exact ⟨[], trivial, by simp, by simp; omega⟩
      · refine ⟨[(p.1, p.2 - 1)], ⟨hpT, by omega, hpgz.deriv, by simp, trivial⟩, ?_, ?_⟩
        · simp only [List.head?_cons, Option.mem_def, Option.some.injEq,
            forall_eq', List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
          rintro q rfl
          exact ⟨le_rfl, le_rfl, by omega⟩
        · simp
          omega
    | cons q l₀ =>
      have hpq : T.σ^[p.2 - 1] p.1 < q.1 := hhead q rfl
      obtain ⟨hqT, hq1, hqgz, -, -⟩ := hl
      have hqgz1 : HasGZ T D 1 q.1 := hqgz.mono hq1
      have hl'q : ∀ q' ∈ l', q.1 ≤ q'.1 := fun q' hq' ↦ (hinv q' hq').1 q rfl
      have hpq' : p.1 < q.1 := (le_iterate_sigma _ _).trans_lt hpq
      -- the tail `(u, 1) :: l'` is a GZ list of `y^Δ` whenever `u < q.1` is a GZ of `y^Δ`
      have htail : ∀ u ∈ T, u < q.1 → HasGZ T (fun i ↦ D (i + 1)) 1 u →
          IsGZList T (fun i ↦ D (i + 1)) ((u, 1) :: l') := fun u hu huq hgz ↦
        ⟨hu, le_rfl, hgz, fun q' hq' ↦ huq.trans_le (hl'q q' (List.mem_of_mem_head? hq')), hl'⟩
      have hinvl' : ∀ q' ∈ l', p.1 ≤ q'.1 ∧ (∃ p' ∈ p :: q :: l₀, q'.1 ≤ p'.1) ∧
          q'.2 ≤ n - 1 := fun q' hq' ↦
        ⟨hpq'.le.trans (hl'q q' hq'),
          by obtain ⟨p', hp', h⟩ := (hinv q' hq').2.1; exact ⟨p', List.mem_cons_of_mem _ hp', h⟩,
          (hinv q' hq').2.2⟩
      rcases Nat.lt_or_ge p.2 2 with h | h
      · have hp2 : p.2 = 1 := by omega
        obtain ⟨u, hu, hpu, huq, hgz⟩ := exists_gz_deriv_of_gz_one
          (fun j hj ↦ hD j (by omega)) hpT hqT hpq' (hpgz.mono hp1) hqgz1
        refine ⟨(u, 1) :: l', htail u hu huq hgz, ?_, ?_⟩
        · intro q' hq'
          rcases List.mem_cons.mp hq' with rfl | hq'
          · exact ⟨fun p' hp' ↦ by cases hp'; exact hpu, ⟨q, by simp, huq.le⟩, by omega⟩
          · exact ⟨fun p' hp' ↦ by cases hp'; exact (hinvl' q' hq').1, (hinvl' q' hq').2⟩
        · simp only [List.map_cons, List.sum_cons] at hsum ⊢
          omega
      · obtain ⟨u, hu, hpu, huq, hgz⟩ := exists_gz_deriv_of_gz hD hn h (by omega) hpT hqT
          hpgz hqgz1 hpq
        refine ⟨(p.1, p.2 - 1) :: (u, 1) :: l',
          ⟨hpT, by omega, hpgz.deriv, fun q' hq' ↦ ?_, htail u hu huq hgz⟩, ?_, ?_⟩
        · cases hq'
          simpa [show p.2 - 1 - 1 = p.2 - 2 by omega] using hpu
        · intro q' hq'
          rcases List.mem_cons.mp hq' with rfl | hq'
          · exact ⟨fun p' hp' ↦ by cases hp'; exact le_rfl, ⟨p, by simp, le_rfl⟩, by omega⟩
          rcases List.mem_cons.mp hq' with rfl | hq'
          · exact ⟨fun p' hp' ↦ by cases hp'; exact ((le_iterate_sigma _ _).trans_lt hpu).le,
              ⟨q, by simp, huq.le⟩, by omega⟩
          · exact ⟨fun p' hp' ↦ by cases hp'; exact (hinvl' q' hq').1, (hinvl' q' hq').2⟩
        · simp only [List.map_cons, List.sum_cons] at hsum ⊢
          omega

/-- **Theorem 5.127 (Rolle's theorem).** If `y` is `n ≥ 2` times `Δ`-differentiable and has at
least `N` GZs on `[a, b]`, counting multiplicities (Remark 5.126), then `y^Δ` has at least `N - 1`
GZs on `[a, b]`, counting multiplicities. -/
theorem rolle {D : ℕ → ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n) (hD : IsDeltaChain T D n) {a b : ℝ}
    {N : ℕ} (h : HasGZsOn T D n a b N) :
    HasGZsOn T (fun i ↦ D (i + 1)) (n - 1) a b (N - 1) := by
  obtain ⟨l, hl, hab, hN⟩ := h
  obtain ⟨l', hl', hinv, hsum⟩ := rolle_list hD hn l hl fun p hp ↦ (hab p hp).2
  refine ⟨l', hl', fun q hq ↦ ?_, by omega⟩
  obtain ⟨h1, ⟨p, hp, hqp⟩, hqn⟩ := hinv q hq
  refine ⟨⟨?_, hqp.trans (hab p hp).1.2⟩, hqn⟩
  cases l with
  | nil => simp at hp
  | cons p₀ l₀ => exact (hab p₀ (by simp)).1.1.trans (h1 p₀ rfl)

end TimeScale.Systems
