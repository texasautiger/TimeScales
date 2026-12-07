/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.Picard

/-!
# Linear first order systems in integral form (auxiliary to Theorem 5.8)

We study the linear dynamic equation `y^Δ = A(t) y + f(t)` with values in a normed space `E`,
where `A : ℝ → (E →L[ℝ] E)` and `f : ℝ → E` are rd-continuous. Vector equations
(`E = Fin n → 𝕂`) and matrix equations (`E = Matrix (Fin n) (Fin n) 𝕂`) are special cases.

Forward from a point `a ∈ T` it is convenient to work with the integral form
`y(t) = y(a) + ∫_a^t (A(s) y(s) + f(s)) Δs`, `t ≥ a` (`TimeScale.Systems.IntSol`): a solution built forward
from a left-dense point `a` has only a one-sided derivative at `a`.

## Main statements

* `TimeScale.Systems.IntSol.eq_zero_fwd`: forward uniqueness.
* `TimeScale.Systems.IntSol.eq_zero_bwd`: backward uniqueness on `[a, b]`; this needs regressivity,
  `I + μ(t) A(t)` invertible.
-/

@[expose] public section
open Set Filter Topology

namespace TimeScale.Systems

open TimeScale

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rd-continuity of `t ↦ A(t) y(t)`. -/
theorem _root_.TimeScale.IsRdContinuous.clm_apply {T : TimeScale} {A : ℝ → E →L[ℝ] E}
    {y : ℝ → E} (hA : T.IsRdContinuous A) (hy : T.IsRdContinuous y) :
    T.IsRdContinuous (fun t ↦ A t (y t)) where
  continuousWithinAt_of_sigma_eq t ht hσ :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.continuousAt.tendsto.comp
      ((hA.continuousWithinAt_of_sigma_eq t ht hσ).prodMk_nhds
        (hy.continuousWithinAt_of_sigma_eq t ht hσ))
  exists_left_limit t hld := by
    obtain ⟨l₁, h₁⟩ := hA.exists_left_limit t hld
    obtain ⟨l₂, h₂⟩ := hy.exists_left_limit t hld
    exact ⟨l₁ l₂, (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E)
      (F := E)).continuous.continuousAt.tendsto.comp (h₁.prodMk_nhds h₂)⟩

/-- A function continuous within `T` at `t`, vanishing eventually along a filter `𝓝[T ∩ X] t`
that is not trivial, vanishes at `t`. -/
theorem eq_zero_of_eventually {T : TimeScale} {g : ℝ → E} {X : Set ℝ} {t : ℝ}
    (hg : ContinuousWithinAt g (T : Set ℝ) t) (hne : (𝓝[(T : Set ℝ) ∩ X] t).NeBot)
    (hev : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ X] t, g s = 0) : g t = 0 :=
  tendsto_nhds_unique ((hg.mono inter_subset_left).tendsto)
    (tendsto_const_nhds.congr' (hev.mono fun _ hs ↦ hs.symm))

end Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

variable {T : TimeScale} {A : ℝ → E →L[ℝ] E} {f : ℝ → E}

/-- `y` solves `y^Δ = A y + f` in integral form forward from `a`. -/
def IntSol (T : TimeScale) (A : ℝ → E →L[ℝ] E) (f : ℝ → E) (a : ℝ) (y : ℝ → E) : Prop :=
  ContinuousOn y (T : Set ℝ) ∧
    ∀ t ∈ T, a ≤ t → y t = y a + T.deltaIntegral (fun s ↦ A s (y s) + f s) a t

/-- The integrand `A y + f` of an integral solution is rd-continuous. -/
theorem rd_integrand (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f) {y : ℝ → E}
    (hy : ContinuousOn y (T : Set ℝ)) : T.IsRdContinuous (fun s ↦ A s (y s) + f s) :=
  (hA.clm_apply (IsRdContinuous.of_continuousOn hy)).add hf

/-- The integral equation between two points `a ≤ s ≤ t`. -/
theorem IntSol.sub_eq (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f) {a : ℝ} {y : ℝ → E}
    (h : IntSol T A f a y) (ha : a ∈ T) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) (has : a ≤ s)
    (hst : s ≤ t) :
    y t - y s = T.deltaIntegral (fun r ↦ A r (y r) + f r) s t := by
  have i := T.deltaIntegral_add_adjacent (rd_integrand hA hf h.1) ha hs ht
  rw [h.2 t ht (has.trans hst), h.2 s hs has, ← i]
  abel

/-- An integral solution from `a` is one from any later `a' ∈ T`. -/
theorem IntSol.rebase (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f) {a a' : ℝ}
    {y : ℝ → E} (h : IntSol T A f a y) (ha : a ∈ T) (ha' : a' ∈ T) (haa' : a ≤ a') :
    IntSol T A f a' y :=
  ⟨h.1, fun t ht ha't ↦ by
    rw [← h.sub_eq hA hf ha ha' ht haa' ha't]; abel⟩

/-- The jump relation `y(σ(t)) = y(t) + μ(t) (A(t) y(t) + f(t))` for `t ≥ a`. -/
theorem IntSol.sigma (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f) {a : ℝ}
    {y : ℝ → E} (h : IntSol T A f a y) (ha : a ∈ T) {t : ℝ} (ht : t ∈ T) (hat : a ≤ t) :
    y (T.σ t) = y t + T.μ t • (A t (y t) + f t) := by
  have e := h.sub_eq hA hf ha ht (T.sigma_mem ht) hat (T.le_sigma t)
  rw [T.deltaIntegral_sigma _ ht] at e
  rw [← e]; abel

/-- At every `t ∈ T` with `a < t`, or with `t = a` the least point of `T`, an integral solution
from `a` has `Δ`-derivative `A(t) y(t) + f(t)`. -/
theorem IntSol.hasDeltaDerivAt (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f) {a : ℝ}
    {y : ℝ → E} (h : IntSol T A f a y) (ha : a ∈ T) {t : ℝ} (ht : t ∈ T)
    (hat : a < t ∨ ∀ s ∈ T, a ≤ s) :
    T.HasDeltaDerivAt y (A t (y t) + f t) t := by
  have hd := (hasDeltaDerivAt_const T (y a) t).add
    (T.hasDeltaDerivAt_deltaIntegral (rd_integrand hA hf h.1) ha ht)
  rw [zero_add] at hd
  have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, a ≤ s := by
    rcases hat with hat | hmin
    · exact ((eventually_gt_nhds hat).filter_mono nhdsWithin_le_nhds).mono fun _ hs ↦ hs.le
    · filter_upwards [self_mem_nhdsWithin] with s hs using hmin s hs
  have hat' : a ≤ t := by
    rcases hat with hat | hmin
    · exact hat.le
    · exact hmin t ht
  refine hd.congr_of_eventuallyEq ?_ (h.2 _ (T.sigma_mem ht) (hat'.trans (T.le_sigma t))).symm
  filter_upwards [hev, self_mem_nhdsWithin] with s has hs using (h.2 s hs has).symm

/-- Linear combinations of integral solutions. -/
theorem IntSol.linear_comb {f' : ℝ → E} (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f)
    (hf' : T.IsRdContinuous f') {a : ℝ} (ha : a ∈ T) {y z : ℝ → E} (hy : IntSol T A f a y)
    (hz : IntSol T A f' a z) (α β : ℝ) :
    IntSol T A (fun s ↦ α • f s + β • f' s) a (fun s ↦ α • y s + β • z s) := by
  refine ⟨(continuousOn_const.smul hy.1).add (continuousOn_const.smul hz.1),
    fun t ht hat ↦ ?_⟩
  have l := T.deltaIntegral_add ((isRdContinuous_const T α).smul (rd_integrand hA hf hy.1))
    ((isRdContinuous_const T β).smul (rd_integrand hA hf' hz.1)) ha ht
  rw [T.deltaIntegral_const_smul, T.deltaIntegral_const_smul] at l
  have e : (fun s ↦ A s (α • y s + β • z s) + (α • f s + β • f' s)) =
      fun s ↦ α • (A s (y s) + f s) + β • (A s (z s) + f' s) := by
    funext s; simp only [map_add, map_smul, smul_add]; abel
  simp only
  rw [e, l, hy.2 t ht hat, hz.2 t ht hat, smul_add, smul_add]
  abel

/-- The difference of two integral solutions solves the homogeneous system. -/
theorem IntSol.sub (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f) {a : ℝ} (ha : a ∈ T)
    {y z : ℝ → E} (hy : IntSol T A f a y) (hz : IntSol T A f a z) :
    IntSol T A (fun _ ↦ 0) a (fun s ↦ y s - z s) := by
  have H := hy.linear_comb hA hf hf ha hz 1 (-1)
  have e0 : (fun s ↦ (1 : ℝ) • f s + (-1 : ℝ) • f s) = fun _ ↦ (0 : E) := by
    funext s; simp
  have ey : (fun s ↦ (1 : ℝ) • y s + (-1 : ℝ) • z s) = fun s ↦ y s - z s := by
    funext s; simp [sub_eq_add_neg]
  rwa [e0, ey] at H

/-- The sum of an integral solution and a homogeneous one. -/
theorem IntSol.add_hom (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f) {a : ℝ}
    (ha : a ∈ T) {y z : ℝ → E} (hy : IntSol T A f a y) (hz : IntSol T A (fun _ ↦ 0) a z) :
    IntSol T A f a (fun s ↦ y s + z s) := by
  have H := hy.linear_comb hA hf (isRdContinuous_const T 0) ha hz 1 1
  have e0 : (fun s ↦ (1 : ℝ) • f s + (1 : ℝ) • (fun _ ↦ (0 : E)) s) = f := by
    funext s; simp
  have ey : (fun s ↦ (1 : ℝ) • y s + (1 : ℝ) • z s) = fun s ↦ y s + z s := by
    funext s; simp
  rwa [e0, ey] at H

/-! ### Local estimates -/

/-- The key local estimate: if `z` solves the homogeneous equation between `s` and `t`
(`z(r) - z(c) = ∫_c^r A z` for `r` in `[s, t]`, `c` the end point where `z(c) = 0`),
`‖A‖ ≤ K` there and `K (t - s) < 1`, then `z = 0` on `[s, t]`. -/
theorem eq_zero_of_local {z : ℝ → E} {s t c K : ℝ} (hs : s ∈ T) (ht : t ∈ T) (hst : s ≤ t)
    (hc : c = s ∨ c = t) (hz : ContinuousOn z (T : Set ℝ)) (hzc : z c = 0)
    (hK : 0 ≤ K) (hAK : ∀ r ∈ T, s ≤ r → r ≤ t → ‖A r‖ ≤ K) (hsmall : K * (t - s) < 1)
    (hint : ∀ r ∈ T, s ≤ r → r ≤ t →
      z r = T.deltaIntegral (fun u ↦ A u (z u)) c r) :
    ∀ r ∈ T, s ≤ r → r ≤ t → z r = 0 := by
  have hcomp : IsCompact ((T : Set ℝ) ∩ Icc s t) :=
    isCompact_Icc.inter_left T.isClosed
  have hne : ((T : Set ℝ) ∩ Icc s t).Nonempty := ⟨s, hs, le_rfl, hst⟩
  obtain ⟨r₀, hr₀, hmax⟩ := hcomp.exists_isMaxOn hne
    ((hz.mono inter_subset_left).norm)
  set m := ‖z r₀‖
  have hbound : ∀ u ∈ (T : Set ℝ) ∩ Icc s t, ‖A u (z u)‖ ≤ K * m := fun u hu ↦
    ((A u).le_opNorm _).trans (mul_le_mul (hAK u hu.1 hu.2.1 hu.2.2) (hmax hu)
      (norm_nonneg _) hK)
  have hle : m ≤ K * m * (t - s) := by
    have hz0 : ‖z r₀‖ = ‖T.deltaIntegral (fun u ↦ A u (z u)) c r₀‖ := by
      rw [← hint r₀ hr₀.1 hr₀.2.1 hr₀.2.2]
    change ‖z r₀‖ ≤ _
    rw [hz0]
    rcases hc with rfl | rfl
    · refine (T.norm_deltaIntegral_le_of_norm_le hs hr₀.1 hr₀.2.1 fun u hu ↦
        hbound u ⟨hu.1, hu.2.1, hu.2.2.le.trans hr₀.2.2⟩).trans ?_
      have : 0 ≤ K * m := mul_nonneg hK (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (by linarith [hr₀.2.2, hr₀.2.1]) this
    · rw [T.deltaIntegral_symm, norm_neg]
      refine (T.norm_deltaIntegral_le_of_norm_le hr₀.1 ht hr₀.2.2 fun u hu ↦
        hbound u ⟨hu.1, hr₀.2.1.trans hu.2.1, hu.2.2.le⟩).trans ?_
      have : 0 ≤ K * m := mul_nonneg hK (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (by linarith [hr₀.2.1, hr₀.2.2]) this
  have hm0 : m = 0 := by
    have h0 : 0 ≤ m := norm_nonneg _
    by_contra hne0
    have hpos : 0 < m := lt_of_le_of_ne h0 (Ne.symm hne0)
    have : K * m * (t - s) = m * (K * (t - s)) := by ring
    rw [this] at hle
    nlinarith
  intro r hr hsr hrt
  have := hmax (show r ∈ (T : Set ℝ) ∩ Icc s t from ⟨hr, hsr, hrt⟩)
  simp only [mem_ofPred_eq] at this
  exact norm_le_zero_iff.mp (this.trans hm0.le)

/-- A bound for `‖A‖` near a point, with a step size making the local estimate work. -/
theorem exists_local_bound (hA : T.IsRdContinuous A) (t : ℝ) :
    ∃ K δ, 0 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ K * δ < 1 ∧
      ∀ r ∈ T, t - 1 ≤ r → r ≤ t + 1 → ‖A r‖ ≤ K := by
  obtain ⟨K, hK, hb⟩ := hA.exists_norm_le_on_Icc (t - 1) (t + 1)
  refine ⟨K, 1 / (2 * K + 2), hK, by positivity, ?_, ?_, fun r hr h1 h2 ↦ hb r ⟨hr, h1, h2⟩⟩
  · rw [div_le_one (by positivity)]; linarith
  · rw [mul_one_div, div_lt_one (by positivity)]; linarith

/-! ### Uniqueness -/

/-- **Forward uniqueness.** A homogeneous integral solution from `a` with `z(a) = 0` vanishes on
`[a, ∞)`. -/
theorem IntSol.eq_zero_fwd (hA : T.IsRdContinuous A) {a : ℝ} {z : ℝ → E}
    (h : IntSol T A (fun _ ↦ 0) a z) (ha : a ∈ T) (hza : z a = 0) :
    ∀ t ∈ T, a ≤ t → z t = 0 := by
  have hf0 : T.IsRdContinuous (fun _ : ℝ ↦ (0 : E)) := isRdContinuous_const T 0
  have hint : ∀ c ∈ T, a ≤ c → z c = 0 → ∀ r ∈ T, c ≤ r →
      z r = T.deltaIntegral (fun u ↦ A u (z u)) c r := by
    intro c hc hac hzc r hr hcr
    have := h.sub_eq hA hf0 ha hc hr hac hcr
    simp only [add_zero, hzc, sub_zero] at this
    exact this
  refine T.induction ha hza ?_ ?_ ?_
  · intro t ht hat _ hzt
    rw [h.sigma hA hf0 ha ht hat, hzt, map_zero, add_zero, smul_zero, add_zero]
  · intro t ht hat hrd hzt
    obtain ⟨K, δ, hK, hδ, hδ1, hKδ, hbound⟩ := exists_local_bound hA t
    refine ⟨δ, hδ, fun s hs hts hsδ ↦ ?_⟩
    refine eq_zero_of_local ht hs hts.le (Or.inl rfl) h.1 hzt hK
      (fun r hr htr hrs ↦ hbound r hr (by linarith) (by linarith)) ?_
      (fun r hr htr _ ↦ hint t ht hat hzt r hr htr) s hs hts.le le_rfl
    calc K * (s - t) ≤ K * δ := mul_le_mul_of_nonneg_left (by linarith) hK
      _ < 1 := hKδ
  · intro t ht hat hld hprev
    have hne := (T.isLeftDense_iff_nhdsWithin_Iio_neBot ht).mp hld
    refine eq_zero_of_eventually (h.1 t ht) hne ?_
    filter_upwards [(eventually_gt_nhds hat).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s has hs
    exact hprev s hs.1 has.le hs.2

/-- **Backward uniqueness.** If `I + μ A` is invertible on `T^κ`, a homogeneous integral solution
from `a` vanishing at `b ≥ a` vanishes on `[a, b]`. -/
theorem IntSol.eq_zero_bwd (hA : T.IsRdContinuous A)
    (hreg : ∀ t ∈ T.kappa, Function.Injective (ContinuousLinearMap.id ℝ E + T.μ t • A t))
    {a : ℝ} {z : ℝ → E} (h : IntSol T A (fun _ ↦ 0) a z) (ha : a ∈ T) {b : ℝ} (hb : b ∈ T)
    (hzb : z b = 0) : ∀ t ∈ T, a ≤ t → t ≤ b → z t = 0 := by
  have hf0 : T.IsRdContinuous (fun _ : ℝ ↦ (0 : E)) := isRdContinuous_const T 0
  suffices H : ∀ t ∈ T, t ≤ b → (a ≤ t → z t = 0) from fun t ht hat htb ↦ H t ht htb hat
  refine T.induction_left hb (fun _ ↦ hzb) ?_ ?_ ?_
  · intro t ht _ hls hS haρ
    have hρt : T.ρ t < t := hls.rho_lt
    have hzt := hS (haρ.trans hρt.le)
    have hρ := T.rho_mem ht
    have hσρ : T.σ (T.ρ t) = t := T.sigma_rho_of_isLeftScattered hls
    have hj := h.sigma hA hf0 ha hρ haρ
    rw [hσρ, hzt, add_zero] at hj
    have hk : T.ρ t ∈ T.kappa := T.mem_kappa_of_lt hρ ht hρt
    apply hreg _ hk
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smul_apply, map_zero]
    simpa [smul_zero, add_zero] using hj.symm
  · intro t ht htb hld hS
    by_cases hat : a < t
    · have hzt := hS hat.le
      obtain ⟨K, δ, hK, hδ, hδ1, hKδ, hbound⟩ := exists_local_bound hA t
      refine ⟨min δ (t - a), lt_min hδ (by linarith), fun s hs hs1 hst has ↦ ?_⟩
      have hs1' : t - δ < s := lt_of_le_of_lt (by linarith [min_le_left δ (t - a)]) hs1
      refine eq_zero_of_local hs ht hst.le (Or.inr rfl) h.1 hzt hK
        (fun r hr hsr hrt ↦ hbound r hr (by linarith) (by linarith)) ?_
        (fun r hr hsr hrt ↦ ?_) s hs le_rfl hst.le
      · calc K * (t - s) ≤ K * δ := mul_le_mul_of_nonneg_left (by linarith) hK
          _ < 1 := hKδ
      · have e := h.sub_eq hA hf0 ha hr ht (has.trans hsr) hrt
        simp only [add_zero, hzt, zero_sub] at e
        rw [T.deltaIntegral_symm, ← e, neg_neg]
    · refine ⟨1, one_pos, fun s _ _ hst has ↦ absurd (has.trans_lt hst) hat⟩
  · intro t ht htb hrd hS hat
    have hne := (T.isRightDense_iff_nhdsWithin_Ioi_neBot ht).mp hrd
    refine eq_zero_of_eventually (h.1 t ht) hne ?_
    filter_upwards [(eventually_lt_nhds htb).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hsb hs
    exact hS s hs.1 hs.2 hsb.le (hat.trans hs.2.le)

end TimeScale.Systems
