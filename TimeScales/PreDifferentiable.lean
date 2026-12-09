/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.DeltaIntegral
public import TimeScales.Induction

/-!
# Pre-differentiable functions and pre-antiderivatives (Bohner & Peterson, §1.4)

This file formalizes the part of §1.4 of Bohner & Peterson that allows a countable exceptional
set in the derivative.

* `TimeScale.HasPreDeltaDeriv T f f' D` and `TimeScale.IsPreDifferentiable T f D`
  (Definition 1.62): `f` is continuous on `T`, `D ⊆ T^κ`, the set `T^κ \ D` is countable and
  contains no right-scattered point, and `f^Δ(t) = f'(t)` for every `t ∈ D`.
* `TimeScale.norm_sub_le_of_countable` and `TimeScale.HasPreDeltaDeriv.norm_sub_le`
  (Theorem 1.67, the mean value theorem): if `‖f^Δ‖ ≤ g^Δ` on `D`, then
  `‖f(s) - f(r)‖ ≤ g(s) - g(r)` for `r ≤ s`. The first form is local: it only asks for the
  hypotheses on `[r, s]`.
* `TimeScale.HasPreDeltaDeriv.norm_sub_le_mul`, `TimeScale.HasPreDeltaDeriv.eq_of_zero` and
  `TimeScale.HasPreDeltaDeriv.sub_eq_of_eq` (Corollary 1.68 (i)–(iii)).
* `TimeScale.IsRegulated.countable_not_continuousWithinAt`: a regulated function has only
  countably many points of discontinuity in `T`.
* `TimeScale.IsRegulated.integrableOn_Ico`: a regulated function is `μ_Δ`-integrable on every
  `[a, b)` with `a, b ∈ T`.
* `TimeScale.hasPreDeltaDeriv_deltaIntegral` (Theorem 1.70): for a regulated `f`,
  `F(t) = ∫_{t₀}^t f(τ) Δτ` is a pre-antiderivative of `f`.
* `TimeScale.IsPreAntiderivative` and `TimeScale.IsPreAntiderivative.sub_eq_deltaIntegral`
  (Definition 1.71): every pre-antiderivative `F` of a regulated `f` satisfies
  `F(s) - F(r) = ∫_r^s f(t) Δt`, so the Cauchy integral of Definition 1.71 is the `Δ`-integral of
  `TimeScale.deltaIntegral`.
* `TimeScale.IsPreAntiderivative.hasDeltaDerivAt` (Theorem 1.74, as proved in the book): a
  pre-antiderivative of an rd-continuous function is an antiderivative.
* `TimeScale.existsUnique_preAntiderivative` (Theorem 8.13 on a time scale): for regulated `f`,
  `t₀ ∈ T` and `x₀`, there is exactly one (on `T`) pre-antiderivative `F` of `f` with
  `F(t₀) = x₀`.

## Implementation notes

The book proves Theorem 1.70 by a transfinite induction (the proof of Theorem 8.13). Here the
pre-antiderivative is the Lebesgue `Δ`-integral of `TimeScale.deltaIntegral`. A regulated
function is continuous within `T` off a countable set, and the `Δ`-integral is differentiable with
derivative `f(t)` at every right-scattered point and at every point of continuity. This gives the
region of differentiation `D` of Definition 1.62.

The book states Theorem 8.13 on a measure chain. The repository has no integral on a general
measure chain, so the theorem is stated on a time scale.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeScale

/-! ### Definition 1.62 -/

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Definition 1.62.** `f` is *pre-differentiable with region of differentiation `D`*, with
derivative `f'` on `D`: `f` is continuous on `T`, `D ⊆ T^κ`, `T^κ \ D` is countable and
contains no right-scattered point of `T`, and `f^Δ(t) = f'(t)` for every `t ∈ D`. -/
structure HasPreDeltaDeriv (T : TimeScale) (f f' : ℝ → E) (D : Set ℝ) : Prop where
  /-- `f` is continuous on `T`. -/
  continuousOn : ContinuousOn f (T : Set ℝ)
  /-- The region of differentiation lies in `T^κ`. -/
  subset_kappa : D ⊆ T.kappa
  /-- Only countably many points of `T^κ` are missing from `D`. -/
  countable_diff : (T.kappa \ D).Countable
  /-- No right-scattered point is missing from `D`. -/
  not_isRightScattered : ∀ t ∈ T.kappa \ D, ¬T.IsRightScattered t
  /-- `f` is `Δ`-differentiable with derivative `f' t` at every `t ∈ D`. -/
  hasDeltaDerivAt : ∀ t ∈ D, T.HasDeltaDerivAt f (f' t) t

/-- **Definition 1.62.** `f` is *pre-differentiable with (region of differentiation) `D`*. -/
def IsPreDifferentiable (T : TimeScale) (f : ℝ → E) (D : Set ℝ) : Prop :=
  ∃ f' : ℝ → E, T.HasPreDeltaDeriv f f' D

variable {T : TimeScale} {f g f' g' : ℝ → E} {D D₁ D₂ : Set ℝ} {t : ℝ}

theorem HasPreDeltaDeriv.isPreDifferentiable (h : T.HasPreDeltaDeriv f f' D) :
    T.IsPreDifferentiable f D :=
  ⟨f', h⟩

/-- Every right-scattered point lies in the region of differentiation. -/
theorem HasPreDeltaDeriv.mem_of_isRightScattered (h : T.HasPreDeltaDeriv f f' D)
    (hrs : T.IsRightScattered t) : t ∈ D := by
  by_contra htD
  exact h.not_isRightScattered t ⟨T.mem_kappa_of_isRightScattered hrs, htD⟩ hrs

/-- A function that is `Δ`-differentiable on all of `T^κ` is pre-differentiable with
`D = T^κ`. -/
theorem hasPreDeltaDeriv_kappa (hf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t) :
    T.HasPreDeltaDeriv f f' T.kappa where
  continuousOn := T.continuousOn_of_hasDeltaDerivAt hf
  subset_kappa := subset_rfl
  countable_diff := by simp
  not_isRightScattered := by simp
  hasDeltaDerivAt := hf

/-- A smaller region of differentiation, still with countable complement and containing every
right-scattered point. -/
theorem HasPreDeltaDeriv.mono (h : T.HasPreDeltaDeriv f f' D₁) (hsub : D₂ ⊆ D₁)
    (hc : (D₁ \ D₂).Countable) (hrs : ∀ t ∈ D₁ \ D₂, ¬T.IsRightScattered t) :
    T.HasPreDeltaDeriv f f' D₂ where
  continuousOn := h.continuousOn
  subset_kappa := hsub.trans h.subset_kappa
  countable_diff := (h.countable_diff.union hc).mono fun t ⟨htk, ht2⟩ ↦ by
    by_cases ht1 : t ∈ D₁
    · exact Or.inr ⟨ht1, ht2⟩
    · exact Or.inl ⟨htk, ht1⟩
  not_isRightScattered := fun t ⟨htk, ht2⟩ ↦ by
    by_cases ht1 : t ∈ D₁
    · exact hrs t ⟨ht1, ht2⟩
    · exact h.not_isRightScattered t ⟨htk, ht1⟩
  hasDeltaDerivAt := fun t ht ↦ h.hasDeltaDerivAt t (hsub ht)

/-- Two pre-differentiable functions are both pre-differentiable on the intersection of their
regions of differentiation. -/
theorem HasPreDeltaDeriv.inter_left (hf : T.HasPreDeltaDeriv f f' D₁)
    (hg : T.HasPreDeltaDeriv g g' D₂) : T.HasPreDeltaDeriv f f' (D₁ ∩ D₂) := by
  refine hf.mono inter_subset_left ?_ ?_
  · refine hg.countable_diff.mono ?_
    rintro t ⟨ht1, ht2⟩
    exact ⟨hf.subset_kappa ht1, fun h ↦ ht2 ⟨ht1, h⟩⟩
  · rintro t ⟨ht1, ht2⟩
    exact hg.not_isRightScattered t ⟨hf.subset_kappa ht1, fun h ↦ ht2 ⟨ht1, h⟩⟩

theorem HasPreDeltaDeriv.add (hf : T.HasPreDeltaDeriv f f' D₁)
    (hg : T.HasPreDeltaDeriv g g' D₂) :
    T.HasPreDeltaDeriv (fun s ↦ f s + g s) (fun s ↦ f' s + g' s) (D₁ ∩ D₂) :=
  let hf' := hf.inter_left hg
  { continuousOn := hf.continuousOn.add hg.continuousOn
    subset_kappa := hf'.subset_kappa
    countable_diff := hf'.countable_diff
    not_isRightScattered := hf'.not_isRightScattered
    hasDeltaDerivAt := fun t ht ↦
      (hf.hasDeltaDerivAt t ht.1).add (hg.hasDeltaDerivAt t ht.2) }

theorem HasPreDeltaDeriv.sub (hf : T.HasPreDeltaDeriv f f' D₁)
    (hg : T.HasPreDeltaDeriv g g' D₂) :
    T.HasPreDeltaDeriv (fun s ↦ f s - g s) (fun s ↦ f' s - g' s) (D₁ ∩ D₂) :=
  let hf' := hf.inter_left hg
  { continuousOn := hf.continuousOn.sub hg.continuousOn
    subset_kappa := hf'.subset_kappa
    countable_diff := hf'.countable_diff
    not_isRightScattered := hf'.not_isRightScattered
    hasDeltaDerivAt := fun t ht ↦
      (hf.hasDeltaDerivAt t ht.1).sub (hg.hasDeltaDerivAt t ht.2) }

theorem HasPreDeltaDeriv.const_smul (c : ℝ) (hf : T.HasPreDeltaDeriv f f' D) :
    T.HasPreDeltaDeriv (fun s ↦ c • f s) (fun s ↦ c • f' s) D where
  continuousOn := hf.continuousOn.const_smul c
  subset_kappa := hf.subset_kappa
  countable_diff := hf.countable_diff
  not_isRightScattered := hf.not_isRightScattered
  hasDeltaDerivAt := fun t ht ↦ (hf.hasDeltaDerivAt t ht).const_smul c

/-- A pre-derivative can be changed off the region of differentiation. -/
theorem HasPreDeltaDeriv.congr_deriv (hf : T.HasPreDeltaDeriv f f' D)
    (heq : ∀ t ∈ D, f' t = g' t) : T.HasPreDeltaDeriv f g' D where
  continuousOn := hf.continuousOn
  subset_kappa := hf.subset_kappa
  countable_diff := hf.countable_diff
  not_isRightScattered := hf.not_isRightScattered
  hasDeltaDerivAt := fun t ht ↦ heq t ht ▸ hf.hasDeltaDerivAt t ht

end Definition

/-! ### Theorem 1.67: the mean value theorem -/

section MeanValue

/-- An auxiliary weight for a countable set `C`: a bounded nondecreasing function that jumps by a
positive amount just after each point of `C`. It replaces the sum `∑_{t_n < t} 2^{-n}` in the
proof of Theorem 1.67. -/
theorem exists_weight_of_countable {α : Type*} [LinearOrder α] {C : Set α} (hC : C.Countable) :
    ∃ φ : α → ℝ, ∃ B : ℝ, Monotone φ ∧ (∀ t, 0 ≤ φ t) ∧ (∀ t, φ t ≤ B) ∧
      ∀ c ∈ C, ∃ w > 0, ∀ u, c < u → φ c + w ≤ φ u := by
  obtain ⟨e, he⟩ := Set.countable_iff_exists_injective.mp hC
  let a : C → ℝ := fun c ↦ (1 / 2 : ℝ) ^ e c
  have ha_pos : ∀ c, 0 < a c := fun c ↦ by positivity
  have hsum : Summable a := summable_geometric_two.comp_injective he
  let term : α → C → ℝ := fun t c ↦ if (c : α) < t then a c else 0
  have hterm_nonneg : ∀ t c, 0 ≤ term t c := fun t c ↦ by
    simp only [term]; split_ifs
    · exact (ha_pos c).le
    · exact le_rfl
  have hterm_le : ∀ t c, term t c ≤ a c := fun t c ↦ by
    simp only [term]; split_ifs
    · exact le_rfl
    · exact (ha_pos c).le
  have hsum_t : ∀ t, Summable (term t) := fun t ↦
    hsum.of_nonneg_of_le (hterm_nonneg t) (hterm_le t)
  refine ⟨fun t ↦ ∑' c, term t c, ∑' c, a c, ?_, ?_, ?_, ?_⟩
  · intro t u htu
    refine (hsum_t t).tsum_le_tsum (fun c ↦ ?_) (hsum_t u)
    simp only [term]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (h1.trans_le htu) h2
    · exact (ha_pos c).le
    · exact le_rfl
  · exact fun t ↦ tsum_nonneg (hterm_nonneg t)
  · exact fun t ↦ (hsum_t t).tsum_le_tsum (hterm_le t) hsum
  · intro c hc
    refine ⟨a ⟨c, hc⟩, ha_pos _, fun u hcu ↦ ?_⟩
    have hdiff : ∑' x, term u x - ∑' x, term c x = ∑' x, (term u x - term c x) :=
      ((hsum_t u).tsum_sub (hsum_t c)).symm
    have hnn : ∀ x, 0 ≤ term u x - term c x := fun x ↦ by
      simp only [term]
      split_ifs with h1 h2 h2
      · simp
      · simp [(ha_pos x).le]
      · exact absurd (h2.trans hcu) h1
      · simp
    have hle : term u ⟨c, hc⟩ - term c ⟨c, hc⟩ ≤ ∑' x, (term u x - term c x) :=
      ((hsum_t u).sub (hsum_t c)).le_tsum _ fun x _ ↦ hnn x
    have hval : term u ⟨c, hc⟩ - term c ⟨c, hc⟩ = a ⟨c, hc⟩ := by
      simp [term, hcu]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 1.67 (Mean Value Theorem), local form.** Let `r ≤ s` be points of `T` and `C` a
countable set. Suppose `f` and `g` are continuous within `T` at every point of `[r, s]`, no point
of `C ∩ [r, s)` is right-scattered, and at every other point `t ∈ [r, s)` of `T` both `f` and `g`
are `Δ`-differentiable with `‖f^Δ(t)‖ ≤ g^Δ(t)`. Then `‖f(s) - f(r)‖ ≤ g(s) - g(r)`. -/
theorem norm_sub_le_of_countable (T : TimeScale) {f f' : ℝ → E} {g g' : ℝ → ℝ} {C : Set ℝ}
    (hC : C.Countable) {r s : ℝ} (hr : r ∈ T) (hs : s ∈ T) (hrs : r ≤ s)
    (hfc : ∀ t ∈ T, r ≤ t → t ≤ s → ContinuousWithinAt f (T : Set ℝ) t)
    (hgc : ∀ t ∈ T, r ≤ t → t ≤ s → ContinuousWithinAt g (T : Set ℝ) t)
    (hCrs : ∀ t ∈ T, r ≤ t → t < s → t ∈ C → ¬T.IsRightScattered t)
    (hderiv : ∀ t ∈ T, r ≤ t → t < s → t ∉ C →
      T.HasDeltaDerivAt f (f' t) t ∧ T.HasDeltaDerivAt g (g' t) t ∧ ‖f' t‖ ≤ g' t) :
    ‖f s - f r‖ ≤ g s - g r := by
  obtain ⟨φ, B, hφmono, hφnn, hφB, hφjump⟩ := exists_weight_of_countable hC
  have hB : 0 ≤ B := (hφnn r).trans (hφB r)
  -- The statement `S(t)` of the book, with a fixed `ε > 0`.
  have key : ∀ ε > 0, ∀ t ∈ T, r ≤ t → t ≤ s →
      ‖f t - f r‖ ≤ g t - g r + ε * (t - r + φ t) := by
    intro ε hε
    refine T.induction_Icc hr (by simpa using mul_nonneg hε.le (hφnn r)) ?_ ?_ ?_
    · -- Right-scattered step
      intro t ht hrt hts hrst hSt
      have htC : t ∉ C := fun htC ↦ hCrs t ht hrt hts htC hrst
      obtain ⟨hf', hg', hle⟩ := hderiv t ht hrt hts htC
      have hσf := hf'.apply_sigma ht
      have hσg := hg'.apply_sigma ht
      rw [smul_eq_mul] at hσg
      have hμ : 0 ≤ T.μ t := T.mu_nonneg t
      have hσ : T.σ t = t + T.μ t := by unfold TimeScale.μ; ring
      have hφσ : φ t ≤ φ (T.σ t) := hφmono (T.le_sigma t)
      have h1 : ‖f (T.σ t) - f r‖ ≤ ‖f t - f r‖ + T.μ t * ‖f' t‖ := by
        rw [hσf]
        calc ‖f t + T.μ t • f' t - f r‖ = ‖(f t - f r) + T.μ t • f' t‖ := by abel_nf
          _ ≤ ‖f t - f r‖ + ‖T.μ t • f' t‖ := norm_add_le _ _
          _ = ‖f t - f r‖ + T.μ t * ‖f' t‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]
      have h2 : T.μ t * ‖f' t‖ ≤ T.μ t * g' t := mul_le_mul_of_nonneg_left hle hμ
      have h3 : ε * (t - r + φ t) ≤ ε * (T.σ t - r + φ (T.σ t)) := by
        apply mul_le_mul_of_nonneg_left _ hε.le
        linarith
      rw [hσg]
      linarith
    · -- Right-dense step
      intro t ht hrt hts hrd hSt
      by_cases htC : t ∈ C
      · -- A point of the exceptional set: use continuity and the jump of `φ`.
        obtain ⟨w, hw, hwjump⟩ := hφjump t htC
        have hη : 0 < ε * w / 2 := by positivity
        obtain ⟨δ₁, hδ₁, hball₁⟩ :=
          Metric.continuousWithinAt_iff.mp (hfc t ht hrt hts.le) _ hη
        obtain ⟨δ₂, hδ₂, hball₂⟩ :=
          Metric.continuousWithinAt_iff.mp (hgc t ht hrt hts.le) _ hη
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u huT htu hud _ ↦ ?_⟩
        have hdist : dist u t < min δ₁ δ₂ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htu)]
          linarith
        have hfu : ‖f u - f t‖ < ε * w / 2 := by
          rw [← dist_eq_norm]; exact hball₁ huT (hdist.trans_le (min_le_left _ _))
        have hgu : |g u - g t| < ε * w / 2 := by
          rw [← Real.dist_eq]; exact hball₂ huT (hdist.trans_le (min_le_right _ _))
        have hgu' := (abs_lt.mp hgu).1
        have hjump : φ t + w ≤ φ u := hwjump u htu
        have h1 : ‖f u - f r‖ ≤ ‖f u - f t‖ + ‖f t - f r‖ := by
          calc ‖f u - f r‖ = ‖(f u - f t) + (f t - f r)‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        have h3 : ε * (t - r + φ t + w) ≤ ε * (u - r + φ u) := by
          apply mul_le_mul_of_nonneg_left _ hε.le
          linarith
        have h4 : ε * (t - r + φ t + w) = ε * (t - r + φ t) + ε * w := by ring
        linarith
      · -- A point of differentiability.
        obtain ⟨hf', hg', hle⟩ := hderiv t ht hrt hts htC
        have hε2 : 0 < ε / 2 := by positivity
        have hev := (hf' _ hε2).and (hg' _ hε2)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        refine ⟨δ, hδ, fun u huT htu hud _ ↦ ?_⟩
        have hdist : dist u t < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htu)]
          linarith
        obtain ⟨hbf, hbg⟩ := hball hdist huT
        rw [hrd.sigma_eq] at hbf hbg
        have hd : |t - u| = u - t := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr htu)]
        rw [hd] at hbf hbg
        rw [Real.norm_eq_abs, smul_eq_mul] at hbg
        have hbg' := (abs_le.mp hbg).2
        have hfu : ‖f u - f t‖ ≤ (u - t) * ‖f' t‖ + ε / 2 * (u - t) := by
          have hid : f u - f t = (u - t) • f' t - ((f t - f u) - (t - u) • f' t) := by
            rw [← neg_sub u t, neg_smul]; abel
          rw [hid]
          calc ‖(u - t) • f' t - ((f t - f u) - (t - u) • f' t)‖
              ≤ ‖(u - t) • f' t‖ + ‖(f t - f u) - (t - u) • f' t‖ := norm_sub_le _ _
            _ ≤ (u - t) * ‖f' t‖ + ε / 2 * (u - t) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr htu)]
              exact add_le_add le_rfl hbf
        have h1 : ‖f u - f r‖ ≤ ‖f u - f t‖ + ‖f t - f r‖ := by
          calc ‖f u - f r‖ = ‖(f u - f t) + (f t - f r)‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        have h2 : (u - t) * ‖f' t‖ ≤ (u - t) * g' t :=
          mul_le_mul_of_nonneg_left hle (sub_pos.mpr htu).le
        have h3 : ε * (u - r + φ t) ≤ ε * (u - r + φ u) := by
          apply mul_le_mul_of_nonneg_left _ hε.le
          linarith [hφmono htu.le]
        have h4 : (t - u) * g' t = -((u - t) * g' t) := by ring
        have h5 : ε * (u - r + φ t) = ε * (t - r + φ t) + ε / 2 * (u - t) + ε / 2 * (u - t) := by
          ring
        rw [h4] at hbg'
        linarith
    · -- Left-dense step
      intro t ht hrt hts hld hprev
      have hcf := hfc t ht hrt.le hts
      have hcg := hgc t ht hrt.le hts
      have : (𝓝[(T : Set ℝ) ∩ Iio t] t).NeBot :=
        (T.isLeftDense_iff_nhdsWithin_Iio_neBot ht).mp hld
      have hlim_lhs : Tendsto (fun x ↦ ‖f x - f r‖) (𝓝[(T : Set ℝ) ∩ Iio t] t)
          (𝓝 ‖f t - f r‖) :=
        ((hcf.tendsto.mono_left (nhdsWithin_mono t inter_subset_left)).sub
          tendsto_const_nhds).norm
      have hlim_rhs : Tendsto (fun x ↦ g x - g r + ε * (x - r + φ t))
          (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 (g t - g r + ε * (t - r + φ t))) := by
        refine ((hcg.tendsto.mono_left (nhdsWithin_mono t inter_subset_left)).sub
          tendsto_const_nhds).add (tendsto_const_nhds.mul ?_)
        exact tendsto_nhdsWithin_of_tendsto_nhds
          (((continuous_id.tendsto t).sub_const r).add_const _)
      have hev : ∀ᶠ x in 𝓝[(T : Set ℝ) ∩ Iio t] t,
          ‖f x - f r‖ ≤ g x - g r + ε * (x - r + φ t) := by
        have h1 : ∀ᶠ x in 𝓝[(T : Set ℝ) ∩ Iio t] t, r < x :=
          nhdsWithin_le_nhds (Ioi_mem_nhds hrt)
        filter_upwards [h1, self_mem_nhdsWithin] with x hrx ⟨hxT, hxt⟩
        have hS := hprev x hxT hrx.le hxt
        have : ε * (x - r + φ x) ≤ ε * (x - r + φ t) :=
          mul_le_mul_of_nonneg_left (by linarith [hφmono hxt.le]) hε.le
        linarith
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := δ / (s - r + B + 1) with hεdef
  have hden : 0 < s - r + B + 1 := by linarith
  have hε : 0 < ε := div_pos hδ hden
  have hS := key ε hε s hs hrs le_rfl
  have hφs := hφB s
  have h1 : ε * (s - r + φ s) ≤ ε * (s - r + B + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hε.le
  have h2 : ε * (s - r + B + 1) = δ := div_mul_cancel₀ δ hden.ne'
  linarith

/-- **Theorem 1.67 (Mean Value Theorem).** If `f` and `g` are pre-differentiable with `D` and
`‖f^Δ(t)‖ ≤ g^Δ(t)` for all `t ∈ D`, then `‖f(s) - f(r)‖ ≤ g(s) - g(r)` for `r ≤ s` in `T`. -/
theorem HasPreDeltaDeriv.norm_sub_le {T : TimeScale} {f f' : ℝ → E} {g g' : ℝ → ℝ}
    {D : Set ℝ} (hf : T.HasPreDeltaDeriv f f' D) (hg : T.HasPreDeltaDeriv g g' D)
    (hle : ∀ t ∈ D, ‖f' t‖ ≤ g' t) {r s : ℝ} (hr : r ∈ T) (hs : s ∈ T) (hrs : r ≤ s) :
    ‖f s - f r‖ ≤ g s - g r := by
  refine T.norm_sub_le_of_countable (f' := f') (g' := g') hf.countable_diff hr hs hrs
    (fun t ht _ _ ↦ hf.continuousOn t ht) (fun t ht _ _ ↦ hg.continuousOn t ht)
    (fun t _ _ _ htC ↦ hf.not_isRightScattered t htC) fun t ht _ hts htC ↦ ?_
  have htD : t ∈ D := by
    by_contra htD
    exact htC ⟨T.mem_kappa_of_lt ht hs hts, htD⟩
  exact ⟨hf.hasDeltaDerivAt t htD, hg.hasDeltaDerivAt t htD, hle t htD⟩

/-- **Corollary 1.68 (i), local form.** If `f` is pre-differentiable with `D` and
`‖f^Δ(t)‖ ≤ M` for all `t ∈ D ∩ [r, s)`, then `‖f(s) - f(r)‖ ≤ M (s - r)`. -/
theorem HasPreDeltaDeriv.norm_sub_le_mul {T : TimeScale} {f f' : ℝ → E} {D : Set ℝ}
    (hf : T.HasPreDeltaDeriv f f' D) {r s M : ℝ} (hr : r ∈ T) (hs : s ∈ T) (hrs : r ≤ s)
    (hM : ∀ t ∈ D, r ≤ t → t < s → ‖f' t‖ ≤ M) :
    ‖f s - f r‖ ≤ M * (s - r) := by
  have h := T.norm_sub_le_of_countable (g := fun t ↦ M * t) (g' := fun _ ↦ M)
    hf.countable_diff hr hs hrs
    (fun t ht _ _ ↦ hf.continuousOn t ht)
    (fun t _ _ _ ↦ (continuous_const.mul continuous_id).continuousWithinAt)
    (fun t _ _ _ htC ↦ hf.not_isRightScattered t htC) fun t ht hrt hts htC ↦ by
      have htD : t ∈ D := by
        by_contra htD
        exact htC ⟨T.mem_kappa_of_lt ht hs hts, htD⟩
      refine ⟨hf.hasDeltaDerivAt t htD, ?_, hM t htD hrt hts⟩
      simpa [smul_eq_mul] using (T.hasDeltaDerivAt_id t).const_smul M
  simpa [mul_sub] using h

/-- **Corollary 1.68 (ii).** If `f^Δ(t) = 0` for all `t ∈ D`, then `f` is constant on `T`. -/
theorem HasPreDeltaDeriv.eq_of_zero {T : TimeScale} {f f' : ℝ → E} {D : Set ℝ}
    (hf : T.HasPreDeltaDeriv f f' D) (h0 : ∀ t ∈ D, f' t = 0) {r s : ℝ} (hr : r ∈ T)
    (hs : s ∈ T) : f r = f s := by
  wlog hrs : r ≤ s generalizing r s
  · exact (this hs hr (le_of_not_ge hrs)).symm
  have h := hf.norm_sub_le_mul hr hs hrs (M := 0) fun t ht _ _ ↦ by simp [h0 t ht]
  rw [zero_mul] at h
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))).symm

/-- **Corollary 1.68 (iii).** If `f` and `g` are pre-differentiable (with regions `D₁`, `D₂`)
and `f^Δ = g^Δ` on `D₁ ∩ D₂`, then `g - f` is constant on `T`. -/
theorem HasPreDeltaDeriv.sub_eq_of_eq {T : TimeScale} {f g f' g' : ℝ → E} {D₁ D₂ : Set ℝ}
    (hf : T.HasPreDeltaDeriv f f' D₁) (hg : T.HasPreDeltaDeriv g g' D₂)
    (heq : ∀ t ∈ D₁ ∩ D₂, f' t = g' t) {r s : ℝ} (hr : r ∈ T) (hs : s ∈ T) :
    g r - f r = g s - f s :=
  (hg.sub hf).eq_of_zero (fun t ht ↦ by rw [heq t ⟨ht.2, ht.1⟩, sub_self]) hr hs

end MeanValue

/-! ### Regulated functions: discontinuities and integrability -/

section Regulated

variable {E : Type*} [NormedAddCommGroup E] {T : TimeScale} {f : ℝ → E}

/-- At every point a regulated function has a right limit within `T` (trivially when `t` is not
right-dense, where the filter is `⊥`). -/
theorem IsRegulated.exists_tendsto_Ioi (hf : T.IsRegulated f) {t : ℝ} (ht : t ∈ T) :
    ∃ l, Tendsto f (𝓝[(T : Set ℝ) ∩ Ioi t] t) (𝓝 l) := by
  by_cases hrd : T.IsRightDense t
  · exact hf.exists_right_limit t hrd
  · rw [T.isRightDense_iff_nhdsWithin_Ioi_neBot ht, not_neBot] at hrd
    exact ⟨0, by rw [hrd]; exact tendsto_bot⟩

/-- A regulated function has only countably many points of `T` at which it is not continuous
within `T`. -/
theorem IsRegulated.countable_not_continuousWithinAt (hf : T.IsRegulated f) :
    {t ∈ (T : Set ℝ) | ¬ContinuousWithinAt f (T : Set ℝ) t}.Countable := by
  -- `J n` is the set of points where `f` fails to be `1/(n+1)`-continuous.
  let J : ℕ → Set ℝ := fun n ↦ {t ∈ (T : Set ℝ) | ¬∃ δ > 0, ∀ x ∈ T, dist x t < δ →
    dist (f x) (f t) < 1 / (n + 1)}
  have hsub : {t ∈ (T : Set ℝ) | ¬ContinuousWithinAt f (T : Set ℝ) t} ⊆ ⋃ n, J n := by
    rintro t ⟨htT, hnc⟩
    by_contra hnot
    simp only [mem_iUnion, not_exists] at hnot
    apply hnc
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have : ∃ δ > 0, ∀ x ∈ T, dist x t < δ → dist (f x) (f t) < 1 / (n + 1) := by
      by_contra h
      exact hnot n ⟨htT, h⟩
    obtain ⟨δ, hδ, hball⟩ := this
    exact ⟨δ, hδ, fun {x} hx hxt ↦ (hball x hx hxt).trans hn⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun n ↦ ?_)
  -- Every point of `J n` is isolated on the right within `J n`.
  refine (countable_setOfPred_isolated_right_within (s := J n)).mono ?_
  intro t ht
  refine Set.mem_sep ht ?_
  obtain ⟨l, hl⟩ := hf.exists_tendsto_Ioi ht.1
  have hε : (0 : ℝ) < 1 / (n + 1) / 2 := by positivity
  have hev := (Metric.tendsto_nhds.mp hl) _ hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  rw [← empty_mem_iff_bot, mem_nhdsWithin]
  refine ⟨Metric.ball t δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
  rintro u ⟨hut, ⟨huT, hnot⟩, htu⟩
  apply hnot
  have htu' : t < u := htu
  have hut' : dist u t < δ := hut
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htu')] at hut'
  refine ⟨min (u - t) (t + δ - u), lt_min (sub_pos.mpr htu') (by linarith), fun x hxT hxu ↦ ?_⟩
  have hxu1 := hxu.trans_le (min_le_left _ _)
  have hxu2 := hxu.trans_le (min_le_right _ _)
  rw [Real.dist_eq, abs_lt] at hxu1 hxu2
  have hx : dist (f x) l < 1 / (n + 1) / 2 := by
    refine hball ?_ ⟨hxT, ?_⟩
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · exact (by linarith : t < x)
  have hu : dist (f u) l < 1 / (n + 1) / 2 := by
    refine hball ?_ ⟨huT, htu'⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  calc dist (f x) (f u) ≤ dist (f x) l + dist (f u) l := dist_triangle_right _ _ _
    _ < 1 / (n + 1) / 2 + 1 / (n + 1) / 2 := add_lt_add hx hu
    _ = 1 / (n + 1) := by ring

/-- A function that is continuous within `T` off a countable set has a Borel-measurable
indicator on `T`. -/
theorem measurable_indicator_of_countable {α : Type*} [Zero α] [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] {g : ℝ → α} {N : Set ℝ} (hN : N.Countable)
    (hg : ∀ t ∈ (T : Set ℝ), t ∉ N → ContinuousWithinAt g (T : Set ℝ) t) :
    Measurable ((T : Set ℝ).indicator g) := by
  let S : Set ℝ := (T : Set ℝ) \ N
  have hSmeas : MeasurableSet S := T.isClosed.measurableSet.diff hN.measurableSet
  have hcontS : ContinuousOn g S := fun t ⟨htT, htN⟩ ↦ (hg t htT htN).mono sdiff_subset
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hTinter : MeasurableSet ((T : Set ℝ) ∩ g ⁻¹' U) := by
    have hsplit : (T : Set ℝ) ∩ g ⁻¹' U = (S ∩ g ⁻¹' U) ∪ ((T : Set ℝ) ∩ N ∩ g ⁻¹' U) := by
      ext t
      simp only [S, mem_inter_iff, mem_union, Set.mem_sdiff, mem_preimage]
      tauto
    rw [hsplit]
    have hNsub : (T : Set ℝ) ∩ N ∩ g ⁻¹' U ⊆ N := fun _ h ↦ h.1.2
    refine MeasurableSet.union ?_ (hN.mono hNsub).measurableSet
    obtain ⟨V, hVopen, hV⟩ := (continuousOn_iff'.mp hcontS) U hU
    rw [inter_comm, hV]
    exact hVopen.measurableSet.inter hSmeas
  by_cases h0 : (0 : α) ∈ U
  · have heq : ((T : Set ℝ).indicator g) ⁻¹' U = ((T : Set ℝ) ∩ g ⁻¹' U) ∪ (T : Set ℝ)ᶜ := by
      ext t
      by_cases ht : t ∈ (T : Set ℝ)
      · simp [ht]
      · simp [ht, h0]
    rw [heq]
    exact hTinter.union T.isClosed.measurableSet.compl
  · have heq : ((T : Set ℝ).indicator g) ⁻¹' U = (T : Set ℝ) ∩ g ⁻¹' U := by
      ext t
      by_cases ht : t ∈ (T : Set ℝ)
      · simp [ht]
      · simp [ht, h0]
    rw [heq]
    exact hTinter

/-- A regulated function has a Borel-measurable indicator on `T`. -/
theorem IsRegulated.measurable_indicator [MeasurableSpace E] [BorelSpace E]
    (hf : T.IsRegulated f) : Measurable ((T : Set ℝ).indicator f) :=
  measurable_indicator_of_countable hf.countable_not_continuousWithinAt
    fun t ht htN ↦ by
      by_contra h
      exact htN ⟨ht, h⟩

/-- A regulated function into a second-countable Borel normed space is `μ_Δ`-integrable on
`[a, b)` for all `a, b ∈ T`. -/
theorem IsRegulated.integrableOn_Ico [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] (hf : T.IsRegulated f) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    IntegrableOn f (Ico a b) T.deltaMeasure := by
  have : IsFiniteMeasure (T.deltaMeasure.restrict (Ico a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact T.deltaMeasure_Ico_lt_top ha hb⟩
  have hmeas : AEStronglyMeasurable f (T.deltaMeasure.restrict (Ico a b)) :=
    hf.measurable_indicator.stronglyMeasurable.aestronglyMeasurable.congr
      (ae_restrict_of_ae (T.ae_eq_indicator_deltaMeasure f).symm)
  obtain ⟨M, _, hM⟩ := hf.exists_norm_le_on_Icc a b
  have hbound : ∀ᵐ t ∂(T.deltaMeasure.restrict (Ico a b)), ‖f t‖ ≤ M := by
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure,
      ae_restrict_mem measurableSet_Ico] with t htT htIco
    exact hM t ⟨htT, Ico_subset_Icc_self htIco⟩
  exact Integrable.of_bound hmeas M hbound

end Regulated

/-! ### Theorem 1.70, Definition 1.71 and Theorem 8.13 -/

section PreAntiderivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
variable {T : TimeScale} {f F : ℝ → E}

/-- **Definition 1.71.** `F` is a *pre-antiderivative* of `f` if `F` is pre-differentiable with
some region of differentiation `D` and `F^Δ(t) = f(t)` for all `t ∈ D`. -/
def IsPreAntiderivative (T : TimeScale) (F f : ℝ → E) : Prop :=
  ∃ D : Set ℝ, T.HasPreDeltaDeriv F f D

/-- The natural region of differentiation for the `Δ`-integral of a regulated `f`: the points of
`T^κ` that are right-scattered or at which `f` is continuous within `T`. -/
def regulatedDiffSet (T : TimeScale) (f : ℝ → E) : Set ℝ :=
  {t ∈ T.kappa | T.IsRightScattered t ∨ ContinuousWithinAt f (T : Set ℝ) t}

omit [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] in
theorem regulatedDiffSet_subset_kappa : T.regulatedDiffSet f ⊆ T.kappa := fun _ h ↦ h.1

/-- **Theorem 1.70 (Existence of Pre-Antiderivatives).** For a regulated `f` and `t₀ ∈ T`,
`F(t) = ∫_{t₀}^t f(τ) Δτ` is pre-differentiable with `D = T.regulatedDiffSet f` and
`F^Δ(t) = f(t)` for all `t ∈ D`. -/
theorem hasPreDeltaDeriv_deltaIntegral (hf : T.IsRegulated f) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    T.HasPreDeltaDeriv (fun t ↦ T.deltaIntegral f t₀ t) f (T.regulatedDiffSet f) := by
  have hint : ∀ x y : ℝ, x ∈ T → y ∈ T → IntegrableOn f (Ico x y) T.deltaMeasure :=
    fun _ _ hx hy ↦ hf.integrableOn_Ico hx hy
  have hderiv : ∀ t ∈ T.regulatedDiffSet f,
      T.HasDeltaDerivAt (fun s ↦ T.deltaIntegral f t₀ s) (f t) t := by
    rintro t ⟨htk, hrs | hc⟩
    · exact T.hasDeltaDerivAt_deltaIntegral_of_integrableOn hint ht₀ htk.1
        (hf.exists_norm_le_on_Icc _ _) fun hσ ↦ absurd hσ hrs.lt_sigma.ne'
    · exact T.hasDeltaDerivAt_deltaIntegral_of_integrableOn hint ht₀ htk.1
        (hf.exists_norm_le_on_Icc _ _) fun _ ↦ hc
  refine
    { continuousOn := fun t ht ↦ ?_
      subset_kappa := regulatedDiffSet_subset_kappa
      countable_diff := hf.countable_not_continuousWithinAt.mono (by
        rintro t ⟨htk, htD⟩
        exact ⟨htk.1, fun hc ↦ htD ⟨htk, Or.inr hc⟩⟩)
      not_isRightScattered := fun t ⟨htk, htD⟩ hrs ↦ htD ⟨htk, Or.inl hrs⟩
      hasDeltaDerivAt := hderiv }
  -- Continuity on `T`: the integrand is bounded near `t`, so the integral is locally Lipschitz.
  obtain ⟨M, hM, hbound⟩ := hf.exists_norm_le_on_Icc (t - 1) (t + 1)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (M + 1)), lt_min one_pos (div_pos hε (by positivity)),
    fun {s} hsT hsdist ↦ ?_⟩
  have hs1 : |s - t| < 1 := by
    rw [← Real.dist_eq]; exact lt_of_lt_of_le hsdist (min_le_left _ _)
  have hs2 : |s - t| < ε / (M + 1) := by
    rw [← Real.dist_eq]; exact lt_of_lt_of_le hsdist (min_le_right _ _)
  have hdiff : T.deltaIntegral f t₀ s - T.deltaIntegral f t₀ t = T.deltaIntegral f t s :=
    sub_eq_of_eq_add' (T.deltaIntegral_add_adjacent_of_forall_integrableOn hint ht₀ ht hsT).symm
  rw [dist_eq_norm, hdiff]
  have habs := abs_lt.mp hs1
  have hlip : ‖T.deltaIntegral f t s‖ ≤ M * |s - t| := by
    rcases le_total t s with hts | hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      exact T.norm_deltaIntegral_le_of_norm_le ht hsT hts fun u ⟨huT, htu, hus⟩ ↦
        hbound u ⟨huT, by linarith, by linarith⟩
    · rw [T.deltaIntegral_symm _ s t, norm_neg, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      exact T.norm_deltaIntegral_le_of_norm_le hsT ht hst fun u ⟨huT, hsu, hut⟩ ↦
        hbound u ⟨huT, by linarith, by linarith⟩
  calc ‖T.deltaIntegral f t s‖ ≤ M * |s - t| := hlip
    _ ≤ (M + 1) * |s - t| := by gcongr; linarith
    _ < (M + 1) * (ε / (M + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- **Theorem 1.70.** Every regulated function has a pre-antiderivative. -/
theorem IsRegulated.exists_isPreAntiderivative (hf : T.IsRegulated f)
    (hT : (T : Set ℝ).Nonempty) :
    ∃ F, T.IsPreAntiderivative F f := by
  obtain ⟨t₀, ht₀⟩ := hT
  exact ⟨_, _, hasPreDeltaDeriv_deltaIntegral hf ht₀⟩

/-- **Definition 1.71 (Cauchy integral).** If `F` is a pre-antiderivative of a regulated `f`, then
`F(s) - F(r) = ∫_r^s f(t) Δt` for all `r, s ∈ T`. So the Cauchy integral of Definition 1.71 does
not depend on the choice of pre-antiderivative and equals `TimeScale.deltaIntegral`. -/
theorem IsPreAntiderivative.sub_eq_deltaIntegral (hF : T.IsPreAntiderivative F f)
    (hf : T.IsRegulated f) {r s : ℝ} (hr : r ∈ T) (hs : s ∈ T) :
    F s - F r = T.deltaIntegral f r s := by
  obtain ⟨D, hD⟩ := hF
  have h := hD.sub_eq_of_eq (hasPreDeltaDeriv_deltaIntegral hf hr) (fun _ _ ↦ rfl) hr hs
  simp only [deltaIntegral_self, zero_sub] at h
  rw [sub_eq_add_neg, h]
  abel

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- **Definition 1.71 (indefinite integral).** Any two pre-antiderivatives of a regulated
function differ by a constant on `T`. -/
theorem IsPreAntiderivative.sub_eq (hF : T.IsPreAntiderivative F f)
    {G : ℝ → E} (hG : T.IsPreAntiderivative G f) {r s : ℝ} (hr : r ∈ T) (hs : s ∈ T) :
    G r - F r = G s - F s := by
  obtain ⟨D₁, h₁⟩ := hF
  obtain ⟨D₂, h₂⟩ := hG
  exact h₁.sub_eq_of_eq h₂ (fun _ _ ↦ rfl) hr hs

/-- **Theorem 1.74, as proved in the book.** A pre-antiderivative of an rd-continuous function
is an antiderivative: `F^Δ(t) = f(t)` at every `t ∈ T^κ`, not only on the region of
differentiation. -/
theorem IsPreAntiderivative.hasDeltaDerivAt (hF : T.IsPreAntiderivative F f)
    (hf : T.IsRdContinuous f) {t : ℝ} (ht : t ∈ T) : T.HasDeltaDerivAt F (f t) t := by
  have heq : ∀ s ∈ T, F t + T.deltaIntegral f t s = F s := fun s hs ↦ by
    rw [← hF.sub_eq_deltaIntegral hf.isRegulated ht hs]; abel
  have h := (T.hasDeltaDerivAt_const (F t) t).add (T.hasDeltaDerivAt_deltaIntegral hf ht ht)
  rw [zero_add] at h
  exact h.congr ht heq

/-- **Theorem 8.13 on a time scale (existence).** For a regulated `f`, `t₀ ∈ T` and `x₀ ∈ E`,
`F(t) = x₀ + ∫_{t₀}^t f(τ) Δτ` is pre-differentiable with `F^Δ = f` on its region of
differentiation and `F(t₀) = x₀`. -/
theorem exists_preAntiderivative_eq (hf : T.IsRegulated f) {t₀ : ℝ} (ht₀ : t₀ ∈ T) (x₀ : E) :
    ∃ F, T.IsPreAntiderivative F f ∧ F t₀ = x₀ := by
  refine ⟨fun t ↦ x₀ + T.deltaIntegral f t₀ t, ⟨T.regulatedDiffSet f, ?_⟩, by simp⟩
  have h := hasPreDeltaDeriv_deltaIntegral hf ht₀
  exact
    { continuousOn := continuousOn_const.add h.continuousOn
      subset_kappa := h.subset_kappa
      countable_diff := h.countable_diff
      not_isRightScattered := h.not_isRightScattered
      hasDeltaDerivAt := fun t ht ↦ by
        simpa using (T.hasDeltaDerivAt_const x₀ t).add (h.hasDeltaDerivAt t ht) }

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- **Theorem 8.13 on a time scale (uniqueness).** Two pre-antiderivatives of `f` that agree at
one point `t₀ ∈ T` agree on all of `T`. -/
theorem IsPreAntiderivative.eqOn (hF : T.IsPreAntiderivative F f) {G : ℝ → E}
    (hG : T.IsPreAntiderivative G f) {t₀ : ℝ} (ht₀ : t₀ ∈ T) (h₀ : F t₀ = G t₀) :
    Set.EqOn F G (T : Set ℝ) := fun t ht ↦ by
  have h := hF.sub_eq hG ht₀ ht
  rw [h₀, sub_self] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- **Theorem 8.13 on a time scale.** For a regulated `f`, `t₀ ∈ T` and `x₀ ∈ E` there is a
pre-antiderivative `F` of `f` with `F(t₀) = x₀`, and it is unique on `T`. -/
theorem existsUnique_preAntiderivative (hf : T.IsRegulated f) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (x₀ : E) :
    (∃ F, T.IsPreAntiderivative F f ∧ F t₀ = x₀) ∧
      ∀ F G, T.IsPreAntiderivative F f → F t₀ = x₀ → T.IsPreAntiderivative G f → G t₀ = x₀ →
        Set.EqOn F G (T : Set ℝ) :=
  ⟨exists_preAntiderivative_eq hf ht₀ x₀,
    fun _ _ hF hF₀ hG hG₀ ↦ hF.eqOn hG ht₀ (hF₀.trans hG₀.symm)⟩

end PreAntiderivative

end TimeScale
