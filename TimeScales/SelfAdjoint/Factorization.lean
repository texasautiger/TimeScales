/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.Oscillation

/-!
# Pólya and Trench factorizations, recessive solutions (Bohner & Peterson, §4.3)

Let `ω = sup T`; if `ω < ∞` it is assumed that `ρ(ω) = ω`. The interval `[a, ω)` is
`{t ∈ T | a ≤ t, t < ω}`, and limits "as `t → ω⁻`" are taken along `T`.

## Main definitions

* `TimeScale.SelfAdjoint.HasLeftDenseEnd T`: `sup T = ∞`, or `ω = sup T < ∞` with `ρ(ω) = ω`.
* `TimeScale.SelfAdjoint.endFilter T`: the filter of `t → ω⁻` along `T`.
* `TimeScale.SelfAdjoint.BeforeEnd T t`: `t ∈ T` and `t < ω`.

## Main statements

* `TimeScale.SelfAdjoint.polya_factorization` (Theorem 4.59).
* `TimeScale.SelfAdjoint.trench_factorization` (Theorem 4.60).
* `TimeScale.SelfAdjoint.exists_recessive` (Theorem 4.61).
* `TimeScale.SelfAdjoint.leighton_wintner` (Theorem 4.64, Leighton–Wintner theorem).

## Implementation notes

* In Theorem 4.59 the factorization `Lx = ρ₁^σ {ρ₂ (ρ₁ x)^Δ}^Δ` with `ρ₁ = 1/u`,
  `ρ₂ = p u u^σ` holds for any `p ≠ 0`; the positivity `ρ₂ > 0` asserted in the book needs
  `p > 0` at right-dense points (as for (4.19)) and is stated under `p > 0`.
* The factorizations are stated as the identity on `T^{κ²}` (resp. on `[a, ω) ∩ T^{κ²}`) for
  `x ∈ 𝔻`, with the `Δ`-differentiability of `ρ₂ (ρ₁ x)^Δ` included in the conclusion.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

variable (T : TimeScale)

/-- `sup T = ∞`, or `ω = sup T < ∞` is left-dense (`ρ(ω) = ω`). -/
def HasLeftDenseEnd : Prop :=
  (∀ t, ∃ s ∈ T, t < s) ∨ (BddAbove (T : Set ℝ) ∧ T.IsLeftDense (sSup (T : Set ℝ)))

/-- The filter of `t → ω⁻` along `T`, `ω = sup T`. -/
noncomputable def endFilter : Filter ℝ :=
  open scoped Classical in
  if BddAbove (T : Set ℝ) then 𝓝[(T : Set ℝ) ∩ Iio (sSup (T : Set ℝ))] (sSup (T : Set ℝ))
  else atTop ⊓ 𝓟 (T : Set ℝ)

/-- `t ∈ T` and `t < ω = sup T`. -/
def BeforeEnd (t : ℝ) : Prop :=
  t ∈ T ∧ ¬IsGreatest (T : Set ℝ) t

variable {T}

/-- **Theorem 4.59** (Pólya factorization). If (4.1) has a solution `u` without generalized
zeros in `T`, then for `x ∈ 𝔻`, with `ρ₁ = 1/u` and `ρ₂ = p u u^σ`,
`Lx = ρ₁^σ {ρ₂ (ρ₁ x)^Δ}^Δ` on `T^{κ²}`. -/
theorem polya_factorization {p q u x : ℝ → ℝ} (_hyp : SelfAdjointHyp T p q)
    (hu : IsSolution T p q 0 u) (hz : ∀ t ∈ T, ¬HasGenZeroAt T p u t) (hx : IsInD T p x)
    {t : ℝ} (ht : t ∈ kappa2 T) :
    T.HasDeltaDerivAt
      (fun s ↦ p s * u s * u (T.σ s) * T.deltaDeriv (fun r ↦ x r / u r) s)
      (u (T.σ t) * L T p q x t) t := by
  have hu0 : ∀ s ∈ T, u s ≠ 0 := fun s hs ↦ ne_zero_of_no_genZero hz hs
  have heq : ∀ s ∈ T.kappa, lagrangeBracket T p u x s =
      p s * u s * u (T.σ s) * T.deltaDeriv (fun r ↦ x r / u r) s := by
    intro s hs
    have hsT := T.kappa_subset hs
    have h1 := hu0 s hsT
    have h2 := hu0 _ (T.sigma_mem hsT)
    rw [lagrangeBracket_eq, ((hx.1 s hs).hasDeltaDerivAt.div (hu.1.1 s hs).hasDeltaDerivAt hsT
      h1 h2).deltaDeriv_eq hs]
    simp only [quasiDeriv]
    field_simp
  have h := (lagrange_identity (q := q) hu.1 hx ht).congr_kappa_real ht heq
  have hL : L T p q u t = 0 := hu.2 t ht
  rw [hL, mul_zero, sub_zero] at h
  exact h

/-- **Theorem 4.59**: `ρ₂ = p u u^σ > 0` on `T^κ` when `p > 0`. -/
theorem polya_factorization_pos {p q u : ℝ → ℝ} (_hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (_hu : IsSolution T p q 0 u)
    (hz : ∀ t ∈ T, ¬HasGenZeroAt T p u t) {t : ℝ} (ht : t ∈ T.kappa) :
    0 < p t * u t * u (T.σ t) := by
  have htT := T.kappa_subset ht
  have hu0 := ne_zero_of_no_genZero hz htT
  have huσ := ne_zero_of_no_genZero hz (T.sigma_mem htT)
  rcases T.sigma_eq_self_or_isRightScattered htT with hσ | hrs
  · rw [hσ, mul_assoc]
    exact mul_pos (hp t htT) (mul_self_pos.mpr hu0)
  · have h := hz _ (T.sigma_mem htT)
    simp only [HasGenZeroAt, not_or, not_and, not_lt] at h
    have h' := h.2 (T.isLeftScattered_sigma_of_isRightScattered hrs)
    rw [T.rho_sigma_of_isRightScattered hrs] at h'
    exact lt_of_le_of_ne h' (mul_ne_zero (mul_ne_zero (hp t htT).ne' hu0) huσ).symm

/-! ### The end `ω` of `T` -/

theorem BeforeEnd.exists_gt {t : ℝ} (h : BeforeEnd T t) : ∃ s ∈ T, t < s := by
  by_contra hc
  push Not at hc
  exact h.2 ⟨h.1, fun s hs ↦ hc s hs⟩

theorem beforeEnd_of_lt {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) (h : s < t) : BeforeEnd T s :=
  ⟨hs, fun hg ↦ absurd (hg.2 ht) (not_le.mpr h)⟩

theorem BeforeEnd.mem_kappa {t : ℝ} (h : BeforeEnd T t) : t ∈ T.kappa := by
  obtain ⟨s, hs, hts⟩ := h.exists_gt
  exact T.mem_kappa_of_lt h.1 hs hts

/-- If the end of `T` is left-dense, `σ` maps `[a, ω)` into itself. -/
theorem BeforeEnd.sigma (hend : HasLeftDenseEnd T) {t : ℝ} (h : BeforeEnd T t) :
    BeforeEnd T (T.σ t) := by
  rcases T.sigma_eq_self_or_isRightScattered h.1 with hσ | hrs
  · rw [hσ]
    exact h
  refine ⟨T.sigma_mem h.1, fun hg ↦ ?_⟩
  rcases hend with hunb | ⟨-, hld⟩
  · obtain ⟨s, hs, hlt⟩ := hunb (T.σ t)
    exact absurd (hg.2 hs) (not_le.mpr hlt)
  · have hls := T.isLeftScattered_sigma_of_isRightScattered hrs
    rw [← hg.csSup_eq] at hls
    exact absurd hld.2.1 hls.rho_lt.ne

theorem BeforeEnd.mem_kappa2 (hend : HasLeftDenseEnd T) {t : ℝ} (h : BeforeEnd T t) :
    t ∈ kappa2 T :=
  ⟨h.mem_kappa, (h.sigma hend).mem_kappa⟩

/-- `t → ω⁻` along `T` eventually stays in `(b, ω)` for every `b < ω`. -/
theorem eventually_beforeEnd_gt {b : ℝ} (hb : BeforeEnd T b) :
    ∀ᶠ t in endFilter T, BeforeEnd T t ∧ b < t := by
  unfold endFilter
  split_ifs with hbdd
  · have hωT : sSup (T : Set ℝ) ∈ T := T.isClosed.csSup_mem T.nonempty' hbdd
    have hbω : b < sSup (T : Set ℝ) := lt_of_le_of_ne (le_csSup hbdd hb.1) fun h ↦
      hb.2 ⟨hb.1, fun s hs ↦ h ▸ le_csSup hbdd hs⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hbω)] with t ht htb
    exact ⟨beforeEnd_of_lt ht.1 hωT ht.2, htb⟩
  · filter_upwards [mem_inf_of_left (Ioi_mem_atTop b),
      mem_inf_of_right (mem_principal_self (T : Set ℝ))] with t htb ht
    exact ⟨⟨ht, fun hg ↦ hbdd ⟨t, hg.2⟩⟩, htb⟩

theorem endFilter_neBot (hend : HasLeftDenseEnd T) : (endFilter T).NeBot := by
  unfold endFilter
  split_ifs with hbdd
  · rcases hend with hunb | ⟨-, hld⟩
    · exfalso
      obtain ⟨M, hM⟩ := hbdd
      obtain ⟨s, hs, hlt⟩ := hunb M
      exact absurd (hM hs) (not_le.mpr hlt)
    · exact (T.isLeftDense_iff_nhdsWithin_Iio_neBot hld.1).mp hld
  · rw [inf_principal_neBot_iff]
    intro U hU
    obtain ⟨M, hM⟩ := mem_atTop_sets.mp hU
    obtain ⟨s, hs, hlt⟩ : ∃ s ∈ T, M < s := by
      by_contra h
      push Not at h
      exact hbdd ⟨M, fun s hs ↦ h s hs⟩
    exact ⟨s, hM s hlt.le, hs⟩

/-- A function nondecreasing on `[a, ω)` either tends to `∞` as `t → ω⁻` or converges to a
finite limit bounding it. -/
theorem tendsto_atTop_or_tendsto_of_mono {f : ℝ → ℝ} {a : ℝ} (ha : BeforeEnd T a)
    (hmono : ∀ s t, BeforeEnd T s → BeforeEnd T t → a ≤ s → s ≤ t → f s ≤ f t) :
    Tendsto f (endFilter T) atTop ∨
      ∃ L, Tendsto f (endFilter T) (𝓝 L) ∧ ∀ t, BeforeEnd T t → a ≤ t → f t ≤ L := by
  have hev := eventually_beforeEnd_gt ha
  by_cases hbdd : ∃ M, ∀ t, BeforeEnd T t → a ≤ t → f t ≤ M
  · right
    obtain ⟨M, hM⟩ := hbdd
    set S := f '' {t | BeforeEnd T t ∧ a ≤ t}
    have hSne : S.Nonempty := ⟨f a, a, ⟨ha, le_rfl⟩, rfl⟩
    have hSbdd : BddAbove S := ⟨M, by rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩; exact hM t h1 h2⟩
    have hle : ∀ t, BeforeEnd T t → a ≤ t → f t ≤ sSup S := fun t h1 h2 ↦
      le_csSup hSbdd ⟨t, ⟨h1, h2⟩, rfl⟩
    refine ⟨sSup S, tendsto_order.2 ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩, hle⟩
    · obtain ⟨_, ⟨t₀, ⟨h1, h2⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hSne hl
      filter_upwards [eventually_beforeEnd_gt h1] with t ht
      exact hlt.trans_le (hmono t₀ t h1 ht.1 h2 ht.2.le)
    · filter_upwards [hev] with t ht
      exact (hle t ht.1 ht.2.le).trans_lt hl
  · left
    push Not at hbdd
    refine tendsto_atTop.2 fun M ↦ ?_
    obtain ⟨t₀, h1, h2, hlt⟩ := hbdd M
    filter_upwards [eventually_beforeEnd_gt h1] with t ht
    exact hlt.le.trans (hmono t₀ t h1 ht.1 h2 ht.2.le)

/-! ### Reduction of order -/

/-- On `[a, t]` where `u > 0`, the function `1 / (p u u^σ)` agrees with an rd-continuous
function that is positive on `T`. -/
theorem exists_rd_inv_puu {p u : ℝ → ℝ} (hp : ∀ t ∈ T, 0 < p t)
    (hpinv : T.IsRdContinuous (fun t ↦ (p t)⁻¹)) (hu : ContinuousOn u (T : Set ℝ)) {a t : ℝ}
    (ha : a ∈ T) (ht : t ∈ T) (hat : a ≤ t) (hpos : ∀ s ∈ T, a ≤ s → s ≤ t → 0 < u s) :
    ∃ r : ℝ → ℝ, T.IsRdContinuous r ∧ (∀ s ∈ T, 0 < r s) ∧
      ∀ s ∈ T, a ≤ s → s < t → r s = 1 / (p s * u s * u (T.σ s)) := by
  have hclipT : ∀ s ∈ T, max a (min s t) ∈ T := by
    intro s hs
    rcases max_choice a (min s t) with h | h <;> rw [h]
    · exact ha
    · rcases min_choice s t with h' | h' <;> rw [h']
      · exact hs
      · exact ht
  obtain ⟨uc, huc⟩ : ∃ uc : ℝ → ℝ, uc = fun s ↦ u (max a (min s t)) := ⟨_, rfl⟩
  have hucpos : ∀ s ∈ T, 0 < uc s := fun s hs ↦ by
    rw [huc]
    exact hpos _ (hclipT s hs) (le_max_left _ _) (max_le hat (min_le_right _ _))
  have hucc : ContinuousOn uc (T : Set ℝ) := by
    rw [huc]
    exact hu.comp (by fun_prop) (fun s hs ↦ hclipT s hs)
  have hinv : T.IsRdContinuous (fun s ↦ (uc s)⁻¹) :=
    .of_continuousOn (hucc.inv₀ fun s hs ↦ (hucpos s hs).ne')
  refine ⟨fun s ↦ (p s)⁻¹ * (uc s)⁻¹ * (uc (T.σ s))⁻¹, (hpinv.mul hinv).mul hinv.sigmaComp,
    fun s hs ↦ by
      have := hp s hs
      have := hucpos s hs
      have := hucpos _ (T.sigma_mem hs)
      positivity, fun s hs h1 h2 ↦ ?_⟩
  have hσ : T.σ s ≤ t := T.sigma_le_of_lt ht h2
  simp only [huc, min_eq_left h2.le, max_eq_right h1, min_eq_left hσ,
    max_eq_right (h1.trans (T.le_sigma s))]
  rw [one_div, mul_inv, mul_inv]

/-- Reduction of order: if `u > 0` solves (4.1) on `[a, t]` and `v` solves (4.1), then
`v/u = v(a)/u(a) + {u; v} ∫_a^t Δs / (p u u^σ)`. -/
theorem div_eq_add_mul_integral {p q u v : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hu : IsSolution T p q 0 u) (hv : IsSolution T p q 0 v) {a t : ℝ}
    (ha : a ∈ T) (ht : t ∈ T) (hat : a ≤ t) (hpos : ∀ s ∈ T, a ≤ s → s ≤ t → 0 < u s) :
    v t / u t = v a / u a + lagrangeBracket T p u v a *
      T.deltaIntegral (fun s ↦ 1 / (p s * u s * u (T.σ s))) a t := by
  rcases hat.lt_or_eq with hat | rfl
  · obtain ⟨r, hr, -, hreq⟩ := exists_rd_inv_puu hp hyp.rdContinuous_inv_p hu.1.continuousOn
      ha ht hat.le hpos
    rw [deltaIntegral_congr_Ico hat.le (fun s hs h1 h2 ↦ (hreq s hs h1 h2).symm)]
    have haκ : a ∈ T.kappa := T.mem_kappa_of_lt ha ht hat
    have h := eq_of_hasDeltaDerivAt_zero_Ico (F := fun s ↦ v s / u s -
        lagrangeBracket T p u v a * T.deltaIntegral r a s) ha ht hat.le
      (fun s hs h1 h2 ↦ by
        have hsκ : s ∈ T.kappa := T.mem_kappa_of_lt hs ht h2
        have hus := hpos s hs h1 h2.le
        have huσ := hpos _ (T.sigma_mem hs) (h1.trans (T.le_sigma s)) (T.sigma_le_of_lt ht h2)
        have hP := hp s hs
        have hd := ((hv.1.1 s hsκ).hasDeltaDerivAt.div (hu.1.1 s hsκ).hasDeltaDerivAt hs
          hus.ne' huσ.ne').sub ((T.hasDeltaDerivAt_deltaIntegral hr ha hs).const_mul
            (lagrangeBracket T p u v a))
        convert hd using 1
        rw [hreq s hs h1 h2, lagrangeBracket_const hyp hu hv hsκ haκ, lagrangeBracket,
          wronskian]
        field_simp
        ring)
      (((hv.1.continuousOn t ht).div (hu.1.continuousOn t ht)
        (hpos t ht hat.le le_rfl).ne').sub (continuousWithinAt_const.mul
          ((T.hasDeltaDerivAt_deltaIntegral hr ha ht).continuousWithinAt ht)))
    simp only [T.deltaIntegral_self, mul_zero, sub_zero] at h
    linarith
  · simp

/-- `∫_s^t Δr / (p u u^σ) > 0` for `s < t` if `u > 0` on `[a, t]`, `a ≤ s`. -/
theorem integral_inv_puu_lt {p u : ℝ → ℝ} (hp : ∀ t ∈ T, 0 < p t)
    (hpinv : T.IsRdContinuous (fun t ↦ (p t)⁻¹)) (hu : ContinuousOn u (T : Set ℝ)) {a s t : ℝ}
    (ha : a ∈ T) (hs : s ∈ T) (ht : t ∈ T) (has : a ≤ s) (hst : s < t)
    (hpos : ∀ r ∈ T, a ≤ r → r ≤ t → 0 < u r) :
    T.deltaIntegral (fun r ↦ 1 / (p r * u r * u (T.σ r))) a s <
      T.deltaIntegral (fun r ↦ 1 / (p r * u r * u (T.σ r))) a t := by
  obtain ⟨r, hr, hrpos, hreq⟩ := exists_rd_inv_puu hp hpinv hu ha ht (has.trans hst.le) hpos
  rw [deltaIntegral_congr_Ico has (fun x hx h1 h2 ↦ (hreq x hx h1 (h2.trans hst)).symm),
    deltaIntegral_congr_Ico (has.trans hst.le) (fun x hx h1 h2 ↦ (hreq x hx h1 h2).symm),
    ← T.deltaIntegral_add_adjacent hr ha hs ht, lt_add_iff_pos_right,
    T.deltaIntegral_of_le r hst.le]
  have hae : 0 ≤ᵐ[T.deltaMeasure.restrict (Ico s t)] r := by
    filter_upwards [MeasureTheory.ae_restrict_of_ae T.ae_mem_deltaMeasure] with x hx
    exact (hrpos x hx).le
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hae (hr.integrableOn_Ico hs ht)]
  have hlt : 0 < T.deltaMeasure (Ico s t) := by
    rw [T.deltaMeasure_Ico hs ht]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  refine hlt.trans_le ((MeasureTheory.measure_mono (s := Ico s t)
    (t := (Function.support r ∩ Ico s t) ∪ (T : Set ℝ)ᶜ) fun x hx ↦ ?_).trans
    ((MeasureTheory.measure_union_le _ _).trans (by rw [T.deltaMeasure_compl, add_zero])))
  by_cases hxT : x ∈ (T : Set ℝ)
  · exact Or.inl ⟨(hrpos x hxT).ne', hx⟩
  · exact Or.inr hxT

/-- **Theorem 4.61** (recessive and dominant solutions). Let `a ∈ T` with `a < ω`, `p > 0`,
`ω = sup T` with `ρ(ω) = ω` if `ω < ∞`. If (4.1) has a solution positive on `[a, ω)`, there is a
solution `u` positive on `[a, ω)` (a *recessive* solution at `ω`) such that every solution `v`
with `W(u, v) ≠ 0` (a *dominant* solution) satisfies `u(t)/v(t) → 0` as `t → ω⁻`,
`∫_a^ω Δt / (p u u^σ) = ∞`, `∫_b^ω Δt / (p v v^σ) < ∞` for `b < ω` close to `ω`, and (4.31)
`p v^Δ / v > p u^Δ / u` for `t < ω` close to `ω`. -/
theorem exists_recessive {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hp : ∀ t ∈ T, 0 < p t)
    (hend : HasLeftDenseEnd T) {a : ℝ} (ha : BeforeEnd T a)
    (hpos : ∃ u, IsSolution T p q 0 u ∧ ∀ t, BeforeEnd T t → a ≤ t → 0 < u t) :
    ∃ u, IsSolution T p q 0 u ∧ (∀ t, BeforeEnd T t → a ≤ t → 0 < u t) ∧
      Tendsto (fun t ↦ T.deltaIntegral (fun s ↦ 1 / (p s * u s * u (T.σ s))) a t)
        (endFilter T) atTop ∧
      ∀ v, IsSolution T p q 0 v → (∀ t ∈ T.kappa, wronskian T u v t ≠ 0) →
        Tendsto (fun t ↦ u t / v t) (endFilter T) (𝓝 0) ∧
        (∃ b, BeforeEnd T b ∧ a ≤ b ∧ ∃ l : ℝ,
          Tendsto (fun t ↦ T.deltaIntegral (fun s ↦ 1 / (p s * v s * v (T.σ s))) b t)
            (endFilter T) (𝓝 l)) ∧
        ∀ᶠ t in endFilter T, quasiDeriv T p u t / u t < quasiDeriv T p v t / v t := by
  obtain ⟨u₀, hu₀, hu₀pos⟩ := hpos
  have haκ := ha.mem_kappa
  have hne := endFilter_neBot hend
  have hbef : ∀ t s, BeforeEnd T t → s ∈ T → s ≤ t → BeforeEnd T s := fun t s ht hs hst ↦ by
    obtain ⟨r, hr, htr⟩ := ht.exists_gt
    exact beforeEnd_of_lt hs hr (hst.trans_lt htr)
  have hint : ∀ w : ℝ → ℝ, (∀ t, BeforeEnd T t → a ≤ t → 0 < w t) → ∀ t, BeforeEnd T t →
      ∀ s ∈ T, a ≤ s → s ≤ t → 0 < w s := fun w hw t ht s hs h1 h2 ↦
    hw s (hbef t s ht hs h2) h1
  have hmono : ∀ w : ℝ → ℝ, IsSolution T p q 0 w → (∀ t, BeforeEnd T t → a ≤ t → 0 < w t) →
      ∀ s t, BeforeEnd T s → BeforeEnd T t → a ≤ s → s ≤ t →
        T.deltaIntegral (fun r ↦ 1 / (p r * w r * w (T.σ r))) a s ≤
          T.deltaIntegral (fun r ↦ 1 / (p r * w r * w (T.σ r))) a t := by
    intro w hw hwpos s t hs ht has hst
    rcases hst.lt_or_eq with h | rfl
    · exact (integral_inv_puu_lt hp hyp.rdContinuous_inv_p hw.1.continuousOn ha.1 hs.1 ht.1 has h
        (hint w hwpos t ht)).le
    · exact le_rfl
  -- a recessive solution
  obtain ⟨u, hu, hupos, hutop⟩ : ∃ u, IsSolution T p q 0 u ∧
      (∀ t, BeforeEnd T t → a ≤ t → 0 < u t) ∧
      Tendsto (fun t ↦ T.deltaIntegral (fun s ↦ 1 / (p s * u s * u (T.σ s))) a t)
        (endFilter T) atTop := by
    rcases tendsto_atTop_or_tendsto_of_mono ha (hmono u₀ hu₀ hu₀pos) with htop | ⟨L, hL, hle⟩
    · exact ⟨u₀, hu₀, hu₀pos, htop⟩
    obtain ⟨w, hw, hw0, hw1⟩ :=
      exists_isSolution hyp (isRdContinuous_const T (0 : ℝ)) haκ 0 (1 / (p a * u₀ a))
    have hpa := hp a ha.1
    have hu₀a := hu₀pos a ha le_rfl
    have hbr : u₀ a * quasiDeriv T p w a - quasiDeriv T p u₀ a * w a = 1 := by
      simp only [quasiDeriv, hw0, hw1]
      field_simp
      ring
    have hwI : ∀ t, BeforeEnd T t → a ≤ t → w t / u₀ t =
        T.deltaIntegral (fun s ↦ 1 / (p s * u₀ s * u₀ (T.σ s))) a t := fun t ht hat ↦ by
      rw [div_eq_add_mul_integral hyp hp hu₀ hw ha.1 ht.1 hat (hint u₀ hu₀pos t ht), hw0,
        lagrangeBracket_eq, hbr]
      simp
    have hlt : ∀ t, BeforeEnd T t → a ≤ t →
        T.deltaIntegral (fun s ↦ 1 / (p s * u₀ s * u₀ (T.σ s))) a t < L := fun t ht hat ↦ by
      obtain ⟨t', ht', htt'⟩ := (eventually_beforeEnd_gt ht).exists
      exact (integral_inv_puu_lt hp hyp.rdContinuous_inv_p hu₀.1.continuousOn ha.1 ht.1 ht'.1
        hat htt' (hint u₀ hu₀pos t' ht')).trans_le (hle t' ht' (hat.trans htt'.le))
    have hL0 : 0 < L := by
      have := hlt a ha le_rfl
      rwa [T.deltaIntegral_self] at this
    obtain ⟨u, hudef⟩ : ∃ u : ℝ → ℝ, u = fun s ↦ L * u₀ s + -1 * w s := ⟨_, rfl⟩
    have hu : IsSolution T p q 0 u := hudef ▸ hu₀.linear_comb hw L (-1)
    have hueq : ∀ t, BeforeEnd T t → a ≤ t → u t = u₀ t *
        (L - T.deltaIntegral (fun s ↦ 1 / (p s * u₀ s * u₀ (T.σ s))) a t) := fun t ht hat ↦ by
      have h1 := hwI t ht hat
      have h2 := (hu₀pos t ht hat).ne'
      rw [← h1, hudef]
      field_simp
      ring
    have hupos : ∀ t, BeforeEnd T t → a ≤ t → 0 < u t := fun t ht hat ↦ by
      rw [hueq t ht hat]
      exact mul_pos (hu₀pos t ht hat) (sub_pos.mpr (hlt t ht hat))
    refine ⟨u, hu, hupos, ?_⟩
    have hbr2 : lagrangeBracket T p u u₀ a = 1 := by
      rw [lagrangeBracket_eq, hudef, quasiDeriv_linear_comb hu₀.1 hw.1 L (-1) haκ]
      linear_combination hbr
    have hIu : ∀ t, BeforeEnd T t → a ≤ t →
        T.deltaIntegral (fun s ↦ 1 / (p s * u s * u (T.σ s))) a t =
          (L - T.deltaIntegral (fun s ↦ 1 / (p s * u₀ s * u₀ (T.σ s))) a t)⁻¹ + -L⁻¹ := by
      intro t ht hat
      have h := div_eq_add_mul_integral hyp hp hu hu₀ ha.1 ht.1 hat (hint u hupos t ht)
      have hLI := sub_pos.mpr (hlt t ht hat)
      have hu₀t := (hu₀pos t ht hat).ne'
      rw [hbr2, one_mul, hueq t ht hat, hueq a ha le_rfl, T.deltaIntegral_self, sub_zero] at h
      field_simp at h ⊢
      linarith
    have hto : Tendsto (fun t ↦ L - T.deltaIntegral (fun s ↦ 1 / (p s * u₀ s * u₀ (T.σ s))) a t)
        (endFilter T) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hL.const_sub L, ?_⟩
      filter_upwards [eventually_beforeEnd_gt ha] with t ht
      exact sub_pos.mpr (hlt t ht.1 ht.2.le)
    refine (tendsto_atTop_add_const_right _ (-L⁻¹) hto.inv_tendsto_nhdsGT_zero).congr' ?_
    filter_upwards [eventually_beforeEnd_gt ha] with t ht
    exact (hIu t ht.1 ht.2.le).symm
  -- dominant solutions
  refine ⟨u, hu, hupos, hutop, fun v hv hW ↦ ?_⟩
  obtain ⟨C, hCdef⟩ : ∃ C, C = lagrangeBracket T p u v a := ⟨_, rfl⟩
  have hC : C ≠ 0 := by
    rw [hCdef, lagrangeBracket]
    exact mul_ne_zero (hyp.ne_zero a ha.1) (hW a haκ)
  have hbrt : ∀ t ∈ T.kappa, u t * quasiDeriv T p v t - quasiDeriv T p u t * v t = C :=
    fun t ht ↦ by rw [← lagrangeBracket_eq, hCdef, lagrangeBracket_const hyp hu hv haκ ht]
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun t ↦ v a / u a / C +
      T.deltaIntegral (fun s ↦ 1 / (p s * u s * u (T.σ s))) a t := ⟨_, rfl⟩
  have hhtop : Tendsto h (endFilter T) atTop := by
    rw [hh]
    exact tendsto_atTop_add_const_left _ _ hutop
  have hvu : ∀ t, BeforeEnd T t → a ≤ t → v t = u t * C * h t := fun t ht hat ↦ by
    have e := div_eq_add_mul_integral hyp hp hu hv ha.1 ht.1 hat (hint u hupos t ht)
    rw [← hCdef] at e
    have hut := (hupos t ht hat).ne'
    rw [hh]
    field_simp at e ⊢
    linarith
  have hhmono : ∀ s t, BeforeEnd T s → BeforeEnd T t → a ≤ s → s ≤ t → h s ≤ h t :=
    fun s t hs ht has hst ↦ by
      simp only [hh]
      linarith [hmono u hu hupos s t hs ht has hst]
  have hev : ∀ᶠ t in endFilter T, (BeforeEnd T t ∧ a < t) ∧ 0 < h t :=
    (eventually_beforeEnd_gt ha).and (hhtop.eventually_gt_atTop 0)
  have huv : Tendsto (fun t ↦ u t / v t) (endFilter T) (𝓝 0) := by
    have := (hhtop.inv_tendsto_atTop).const_mul C⁻¹
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hev] with t ht
    have hut := (hupos t ht.1.1 ht.1.2.le).ne'
    have hht := ht.2.ne'
    rw [hvu t ht.1.1 ht.1.2.le, Pi.inv_apply]
    field_simp
  refine ⟨huv, ?_, ?_⟩
  · obtain ⟨b, ⟨hb, hab⟩, hhb⟩ := hev.exists
    have hbκ := hb.mem_kappa
    have hvpos : ∀ t, BeforeEnd T t → b ≤ t → 0 < u t * h t := fun t ht hbt ↦
      mul_pos (hupos t ht (hab.le.trans hbt))
        (hhb.trans_le (hhmono b t hb ht hab.le hbt))
    obtain ⟨w, hwdef⟩ : ∃ w : ℝ → ℝ, w = fun s ↦ C⁻¹ * v s + 0 * v s := ⟨_, rfl⟩
    have hw : IsSolution T p q 0 w := hwdef ▸ hv.linear_comb hv C⁻¹ 0
    have hwv : ∀ s, w s = C⁻¹ * v s := fun s ↦ by rw [hwdef]; ring
    have hwpos : ∀ t, BeforeEnd T t → b ≤ t → 0 < w t := fun t ht hbt ↦ by
      rw [hwv, hvu t ht (hab.le.trans hbt)]
      field_simp
      exact hvpos t ht hbt
    have hbr : lagrangeBracket T p w u b = -1 := by
      have := hbrt b hbκ
      rw [lagrangeBracket_eq, hwdef, quasiDeriv_linear_comb hv.1 hv.1 C⁻¹ 0 hbκ]
      field_simp
      linear_combination (-1 : ℝ) * this
    have hfun : (fun s ↦ 1 / (p s * w s * w (T.σ s))) =
        fun s ↦ C ^ 2 * (1 / (p s * v s * v (T.σ s))) := by
      funext s
      rw [hwv, hwv]
      field_simp
    have hint' : ∀ t, BeforeEnd T t → b ≤ t → ∀ s ∈ T, b ≤ s → s ≤ t → 0 < w s :=
      fun t ht hbt s hs h1 h2 ↦ hwpos s (hbef t s ht hs h2) h1
    refine ⟨b, hb, hab.le, (C ^ 2)⁻¹ * (u b / w b), ?_⟩
    have hlim : Tendsto (fun t ↦ (C ^ 2)⁻¹ * (u b / w b - C * (u t / v t))) (endFilter T)
        (𝓝 ((C ^ 2)⁻¹ * (u b / w b))) := by
      have := (tendsto_const_nhds (x := u b / w b)).sub (huv.const_mul C)
      rw [mul_zero, sub_zero] at this
      exact this.const_mul _
    refine hlim.congr' ?_
    filter_upwards [eventually_beforeEnd_gt hb] with t ht
    have e := div_eq_add_mul_integral hyp hp hw hu hb.1 ht.1.1 ht.2.le
      (hint' t ht.1 ht.2.le)
    rw [hbr, hfun, deltaIntegral_const_mul, hwv t] at e
    have hwt := (hwpos t ht.1 ht.2.le).ne'
    rw [hwv t] at hwt
    have hvt : v t ≠ 0 := fun h0 ↦ hwt (by rw [h0, mul_zero])
    have hdiv : u t / (C⁻¹ * v t) = C * (u t / v t) := by field_simp
    rw [hdiv] at e
    rw [e]
    field_simp
    ring
  · filter_upwards [hev] with t ht
    have hut := hupos t ht.1.1 ht.1.2.le
    have hht := ht.2
    have hvt := hvu t ht.1.1 ht.1.2.le
    have hbt := hbrt t ht.1.1.mem_kappa
    have hv0 : v t ≠ 0 := by
      rw [hvt]
      exact mul_ne_zero (mul_ne_zero hut.ne' hC) hht.ne'
    rw [← sub_pos, div_sub_div _ _ hv0 hut.ne']
    have : (quasiDeriv T p v t * u t - v t * quasiDeriv T p u t) / (v t * u t) =
        1 / (u t * h t * u t) := by
      rw [show quasiDeriv T p v t * u t - v t * quasiDeriv T p u t = C by linarith, hvt]
      field_simp
    rw [this]
    positivity

/-- **Theorem 4.60** (Trench factorization). Let `a ∈ T` with `a < ω`, `p > 0`, `ω = sup T` with
`ρ(ω) = ω` if `ω < ∞`. If (4.1) has a solution that is positive on `[a, ω)`, there are functions
`γ₁, γ₂`, positive on `[a, ω)`, with `∫_a^ω Δt / γ₂(t) = ∞` (4.29), such that for every
`x ∈ 𝔻`, `Lx = γ₁^σ {γ₂ (γ₁ x)^Δ}^Δ` on `[a, ω) ∩ T^{κ²}`. -/
theorem trench_factorization {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hend : HasLeftDenseEnd T) {a : ℝ} (ha : BeforeEnd T a)
    (hpos : ∃ u, IsSolution T p q 0 u ∧ ∀ t, BeforeEnd T t → a ≤ t → 0 < u t) :
    ∃ γ₁ γ₂ : ℝ → ℝ, (∀ t, BeforeEnd T t → a ≤ t → 0 < γ₁ t ∧ 0 < γ₂ t) ∧
      Tendsto (fun t ↦ T.deltaIntegral (fun s ↦ 1 / γ₂ s) a t) (endFilter T) atTop ∧
      ∀ x, IsInD T p x → ∀ t ∈ kappa2 T, BeforeEnd T t → a ≤ t →
        T.HasDeltaDerivAt (fun s ↦ γ₂ s * T.deltaDeriv (fun r ↦ γ₁ r * x r) s)
          (L T p q x t / γ₁ (T.σ t)) t := by
  obtain ⟨u, hu, hupos, hutop, -⟩ := exists_recessive hyp hp hend ha hpos
  refine ⟨fun s ↦ 1 / u s, fun s ↦ p s * u s * u (T.σ s), fun t ht hat ↦
    ⟨one_div_pos.mpr (hupos t ht hat), mul_pos (mul_pos (hp t ht.1) (hupos t ht hat))
      (hupos _ (ht.sigma hend) (hat.trans (T.le_sigma t)))⟩, hutop, fun x hx t ht2 ht hat ↦ ?_⟩
  have hfun : (fun r ↦ 1 / u r * x r) = fun r ↦ x r / u r := by
    funext r
    ring
  -- the Lagrange bracket `{u; x} = p u u^σ (x/u)^Δ` where `u, u^σ ≠ 0`
  have heq : ∀ s ∈ T.kappa, u s ≠ 0 → u (T.σ s) ≠ 0 → lagrangeBracket T p u x s =
      p s * u s * u (T.σ s) * T.deltaDeriv (fun r ↦ 1 / u r * x r) s := by
    intro s hs h1 h2
    have hsT := T.kappa_subset hs
    rw [hfun, lagrangeBracket_eq, ((hx.1 s hs).hasDeltaDerivAt.div (hu.1.1 s hs).hasDeltaDerivAt
      hsT h1 h2).deltaDeriv_eq hs]
    simp only [quasiDeriv]
    field_simp
  -- `u, u^σ > 0` near `t`
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hu.1.continuousOn t ht.1).tendsto.eventually (lt_mem_nhds (hupos t ht hat)))
  have hnear : ∀ s ∈ T, dist s t < ε → 0 < u s ∧ 0 < u (T.σ s) := by
    intro s hs hst
    refine ⟨hball ⟨hst, hs⟩, ?_⟩
    rcases lt_or_ge s t with h | h
    · have h1 := T.sigma_le_of_lt ht.1 h
      have h2 := T.le_sigma s
      refine hball ⟨?_, T.sigma_mem hs⟩
      rw [Real.dist_eq, abs_lt] at hst
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hst.1]
    · rcases T.sigma_eq_self_or_isRightScattered hs with hσ | hrs
      · rw [hσ]
        exact hball ⟨hst, hs⟩
      · exact hupos _ ((beforeEnd_of_lt hs (T.sigma_mem hs) hrs.lt_sigma).sigma hend)
          (hat.trans (h.trans (T.le_sigma s)))
  have hσt := ht.sigma hend
  have hσσt := hσt.sigma hend
  have h := (lagrange_identity (q := q) hu.1 hx ht2).congr_of_eventuallyEq
    (g := fun s ↦ p s * u s * u (T.σ s) * T.deltaDeriv (fun r ↦ 1 / u r * x r) s)
    (by
      filter_upwards [eventually_mem_kappa ht2.1, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds t hε)] with s hsκ hsT hsb
      exact heq s hsκ (hnear s hsT hsb).1.ne' (hnear s hsT hsb).2.ne')
    (heq _ ht2.2 (hupos _ hσt (hat.trans (T.le_sigma t))).ne'
      (hupos _ hσσt ((hat.trans (T.le_sigma t)).trans (T.le_sigma _))).ne')
  have hLu : L T p q u t = 0 := hu.2 t ht2
  convert h using 1
  simp only [hLu, mul_zero, sub_zero, one_div, div_inv_eq_mul]
  ring

/-- **Theorem 4.64** (Leighton–Wintner theorem). Let `a ∈ T`, `p > 0`, `sup T = ∞`, and (4.32)
`∫_a^∞ Δt / p(t) = ∫_a^∞ q(t) Δt = ∞`. Then (4.1) is oscillatory on `[a, ∞)`. -/
theorem leighton_wintner {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hp : ∀ t ∈ T, 0 < p t)
    (hT : ∀ t, ∃ s ∈ T, t < s) {a : ℝ} (ha : a ∈ T)
    (hp_top : ∀ C : ℝ, ∃ t₁ ∈ T, ∀ t ∈ T, t₁ ≤ t → C ≤ T.deltaIntegral (fun s ↦ 1 / p s) a t)
    (hq_top : ∀ C : ℝ, ∃ t₁ ∈ T, ∀ t ∈ T, t₁ ≤ t → C ≤ T.deltaIntegral q a t) :
    IsOscillatory T p q a := by
  by_contra hosc
  obtain ⟨x, t₀, hx, ht₀, hat₀, hpos⟩ := exists_pos_solution_of_not_oscillatory hyp hp hT ha hosc
  have hq := hyp.rdContinuous_q
  have hpinv : T.IsRdContinuous (fun s ↦ 1 / p s) := by
    simpa only [one_div] using hyp.rdContinuous_inv_p
  have hk : ∀ t ∈ T, t ∈ T.kappa := fun t ht ↦ (mem_kappa2_of_unbounded hT ht).1
  -- Step 1: `x^Δ < 0` on `[T₁, ∞)`, since `z = p x^Δ / x → -∞`
  obtain ⟨t₁, -, hC⟩ := hq_top (p t₀ * riccatiSubst T p x t₀ /
    (p t₀ + T.μ t₀ * riccatiSubst T p x t₀) + T.deltaIntegral q a t₀ + 1)
  obtain ⟨T₁, hT₁, hlt⟩ := hT (max t₀ t₁)
  have hT₁₀ : t₀ < T₁ := lt_of_le_of_lt (le_max_left _ _) hlt
  have hdec : ∀ t ∈ T, T₁ ≤ t → T.deltaDeriv x t < 0 := by
    intro t ht h
    have h1 : t₀ < t := hT₁₀.trans_le h
    have hle := riccati_integral_le hyp hp hT hx hpos ht₀ ht le_rfl h1
    have hadd := T.deltaIntegral_add_adjacent hq ha ht₀ ht
    have h2 := hC t ht ((le_max_right _ _).trans (hlt.le.trans h))
    have hz : riccatiSubst T p x t < 0 := by linarith
    have hxt := hpos t ht h1.le
    have e : p t * T.deltaDeriv x t = riccatiSubst T p x t * x t := by
      rw [riccatiSubst, quasiDeriv]
      field_simp
    have hpx : p t * T.deltaDeriv x t < 0 := by
      rw [e]
      exact mul_neg_of_neg_of_pos hz hxt
    by_contra hge
    rw [not_lt] at hge
    exact absurd hpx (not_lt.mpr (mul_nonneg (hp t ht).le hge))
  -- Step 2: a minimum `m ≥ T₁` of `Q(t) = ∫_a^t q` on `[T₁, ∞)`
  have hQc : ContinuousOn (fun t ↦ T.deltaIntegral q a t) (T : Set ℝ) := fun t ht ↦
    (T.hasDeltaDerivAt_deltaIntegral hq ha ht).continuousWithinAt ht
  obtain ⟨t₂, -, hC2⟩ := hq_top (T.deltaIntegral q a T₁ + 1)
  have hK : IsCompact ((T : Set ℝ) ∩ Icc T₁ (max T₁ t₂)) := isCompact_Icc.inter_left T.isClosed
  obtain ⟨m, ⟨hmT, hm1, -⟩, hmin⟩ := hK.exists_isMinOn ⟨T₁, hT₁, le_rfl, le_max_left _ _⟩
    (hQc.mono inter_subset_left)
  have hQm : ∀ t ∈ T, m ≤ t → T.deltaIntegral q a m ≤ T.deltaIntegral q a t := by
    intro t ht hmt
    by_cases htR : t ≤ max T₁ t₂
    · exact isMinOn_iff.mp hmin t ⟨ht, hm1.trans hmt, htR⟩
    · rw [not_le] at htR
      have h1 := isMinOn_iff.mp hmin T₁ ⟨hT₁, le_rfl, le_max_left _ _⟩
      have h2 := hC2 t ht ((le_max_right _ _).trans htR.le)
      linarith
  have hQ0 : ∀ t ∈ T, m ≤ t → 0 ≤ T.deltaIntegral q m t := fun t ht hmt ↦ by
    have := T.deltaIntegral_add_adjacent hq ha hmT ht
    linarith [hQm t ht hmt]
  -- Step 3: `p x^Δ + (∫_m^t q) x` is nonincreasing, so `p x^Δ ≤ (p x^Δ)(m)` on `[m, ∞)`
  have hy : ∀ t ∈ T, m ≤ t → quasiDeriv T p x t ≤ quasiDeriv T p x m := by
    intro t ht hmt
    have hd : ∀ r ∈ T, m ≤ r → T.HasDeltaDerivAt
        (fun r ↦ quasiDeriv T p x r + T.deltaIntegral q m r * x r)
        (T.deltaIntegral q m r * T.deltaDeriv x r) r := by
      intro r hr hmr
      have hr2 := mem_kappa2_of_unbounded hT hr
      have hL : T.deltaDeriv (quasiDeriv T p x) r + q r * x (T.σ r) = 0 := hx.2 r hr2
      convert (hx.1.3 r hr2).hasDeltaDerivAt.add
        ((T.hasDeltaDerivAt_deltaIntegral hq hmT hr).mul' (hx.1.1 r (hk r hr)).hasDeltaDerivAt
          hr) using 1
      linarith
    have h := le_of_hasDeltaDerivAt_nonpos
      (f' := fun r ↦ T.deltaIntegral q m r * T.deltaDeriv x r) hmT ht hmt
      (fun r hr h1 _ ↦ ⟨hd r hr h1, mul_nonpos_of_nonneg_of_nonpos (hQ0 r hr h1)
        (hdec r hr (hm1.trans h1)).le⟩)
      ((hd t ht hmt).continuousWithinAt ht)
    simp only [T.deltaIntegral_self, zero_mul, add_zero] at h
    have := mul_nonneg (hQ0 t ht hmt) (hpos t ht (hT₁₀.le.trans (hm1.trans hmt))).le
    linarith
  -- Step 4: `x(t) ≤ x(m) + (p x^Δ)(m) ∫_m^t Δs/p`, which tends to `-∞`
  have hym : quasiDeriv T p x m < 0 := mul_neg_of_pos_of_neg (hp m hmT) (hdec m hmT hm1)
  have hx_le : ∀ t ∈ T, m ≤ t →
      x t ≤ x m + quasiDeriv T p x m * T.deltaIntegral (fun s ↦ 1 / p s) m t := by
    intro t ht hmt
    have hd : ∀ r ∈ T, m ≤ r → T.HasDeltaDerivAt
        (fun r ↦ x r - quasiDeriv T p x m * T.deltaIntegral (fun s ↦ 1 / p s) m r)
        ((quasiDeriv T p x r - quasiDeriv T p x m) / p r) r := by
      intro r hr _
      have hpr := (hp r hr).ne'
      convert (hx.1.1 r (hk r hr)).hasDeltaDerivAt.sub
        ((T.hasDeltaDerivAt_deltaIntegral hpinv hmT hr).const_mul (quasiDeriv T p x m)) using 1
      simp only [quasiDeriv]
      field_simp
    have h := le_of_hasDeltaDerivAt_nonpos hmT ht hmt
      (fun r hr h1 _ ↦ ⟨hd r hr h1, div_nonpos_of_nonpos_of_nonneg
        (by linarith [hy r hr h1]) (hp r hr).le⟩)
      ((hd t ht hmt).continuousWithinAt ht)
    simp only [T.deltaIntegral_self, mul_zero, sub_zero] at h
    linarith
  obtain ⟨t₃, -, hC3⟩ := hp_top (T.deltaIntegral (fun s ↦ 1 / p s) a m +
    (x m + 1) / -quasiDeriv T p x m)
  obtain ⟨t, ht, htlt⟩ := hT (max m t₃)
  have hmt : m ≤ t := (le_max_left _ _).trans htlt.le
  have h1 := hx_le t ht hmt
  have h2 := hC3 t ht ((le_max_right _ _).trans htlt.le)
  have hadd := T.deltaIntegral_add_adjacent hpinv ha hmT ht
  have hP : (x m + 1) / -quasiDeriv T p x m ≤ T.deltaIntegral (fun s ↦ 1 / p s) m t := by
    linarith
  have h3 : quasiDeriv T p x m * T.deltaIntegral (fun s ↦ 1 / p s) m t ≤ -(x m + 1) := by
    have := mul_le_mul_of_nonneg_left hP (neg_nonneg.mpr hym.le)
    rw [mul_div_cancel₀ _ (neg_ne_zero.mpr hym.ne)] at this
    linarith
  have := hpos t ht (hT₁₀.le.trans (hm1.trans hmt))
  linarith

end TimeScale.SelfAdjoint
