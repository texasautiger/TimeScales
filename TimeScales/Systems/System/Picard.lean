/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.System.IntSol

/-!
# Forward existence by Picard iteration (auxiliary to Theorem 5.8)

For rd-continuous `A : ℝ → (E →L[ℝ] E)` and `f : ℝ → E`, and `a ∈ T`, `y₀ ∈ E`, the integral
equation `y(t) = y₀ + ∫_a^t (A y + f) Δs`, `t ≥ a`, has a solution (`TimeScale.Systems.exists_intSol`).

The iterates are frozen to the left of `a`. On `[a, b]` with `‖A‖ ≤ K` the differences of
consecutive iterates satisfy `‖y_{n+1}(t) - y_n(t)‖ ≤ M e_{2K}(t, a) / 2ⁿ`, as in
`TimeScale.SelfAdjoint.picard_diff_le`, so the iterates converge uniformly on `(-∞, b] ∩ T`.
-/

@[expose] public section
open Set Filter Topology

namespace TimeScale.Systems

open TimeScale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

variable {T : TimeScale} {A : ℝ → E →L[ℝ] E} {f : ℝ → E}

/-- The Picard iterates started at `a` with value `y₀`, frozen to the left of `a`. -/
noncomputable def picard (T : TimeScale) (A : ℝ → E →L[ℝ] E) (f : ℝ → E) (a : ℝ) (y₀ : E) :
    ℕ → ℝ → E
  | 0 => fun _ ↦ y₀
  | n + 1 => fun t ↦ y₀ + T.deltaIntegral (fun s ↦ A s (picard T A f a y₀ n s) + f s) a (max t a)

section Picard

variable {a : ℝ} {y₀ : E}

local notation "P" => picard T A f a y₀

theorem continuousOn_deltaIntegral_max {g : ℝ → E} (hg : T.IsRdContinuous g) (ha : a ∈ T) :
    ContinuousOn (fun t ↦ T.deltaIntegral g a (max t a)) (T : Set ℝ) := by
  have hF : ContinuousOn (fun t ↦ T.deltaIntegral g a t) (T : Set ℝ) := fun t ht ↦
    (T.hasDeltaDerivAt_deltaIntegral hg ha ht).continuousWithinAt ht
  refine hF.comp (continuous_id.max continuous_const).continuousOn fun t ht ↦ ?_
  rcases max_choice t a with h | h <;> simp only [h] <;> assumption

theorem picard_continuousOn (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f) (ha : a ∈ T)
    (n : ℕ) : ContinuousOn (P n) (T : Set ℝ) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih => exact continuousOn_const.add (continuousOn_deltaIntegral_max
      (rd_integrand hA hf ih) ha)

theorem picard_of_le (n : ℕ) {t : ℝ} (hta : t ≤ a) : P n t = y₀ := by
  cases n with
  | zero => rfl
  | succ n => simp [picard, max_eq_right hta]

theorem picard_succ_eq (n : ℕ) {t : ℝ} (hat : a ≤ t) :
    P (n + 1) t = y₀ + T.deltaIntegral (fun s ↦ A s (P n s) + f s) a t := by
  simp only [picard, max_eq_left hat]

/-- Successive differences of the iterates. -/
theorem picard_diff_succ (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f) (ha : a ∈ T)
    (n : ℕ) {t : ℝ} (ht : t ∈ T) (hat : a ≤ t) :
    P (n + 2) t - P (n + 1) t = T.deltaIntegral (fun s ↦ A s (P (n + 1) s - P n s)) a t := by
  rw [picard_succ_eq (n + 1) hat, picard_succ_eq n hat, add_sub_add_left_eq_sub,
    ← T.deltaIntegral_sub (rd_integrand hA hf (picard_continuousOn hA hf ha (n + 1)))
      (rd_integrand hA hf (picard_continuousOn hA hf ha n)) ha ht]
  congr 1; funext s; simp only [map_sub]; abel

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
theorem picard_diff_le (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f) (ha : a ∈ T)
    {b K M : ℝ} (hK : 0 < K) (hAK : ∀ r ∈ T, a ≤ r → r ≤ b → ‖A r‖ ≤ K)
    (hM : ∀ r ∈ T, a ≤ r → r ≤ b → ‖P 1 r - P 0 r‖ ≤ M) (n : ℕ) :
    ∀ t ∈ T, a ≤ t → t ≤ b →
      ‖P (n + 1) t - P n t‖ ≤ M * T.deltaExpReal (fun _ ↦ 2 * K) t a / 2 ^ n := by
  obtain ⟨wpos, wcont, wint, wge⟩ := weight_props (T := T) hK ha
  set w := fun t ↦ T.deltaExpReal (fun _ ↦ 2 * K) t a with hw
  have hM0 : ∀ r ∈ T, a ≤ r → r ≤ b → 0 ≤ M := fun r hr har hrb ↦
    (norm_nonneg _).trans (hM r hr har hrb)
  induction n with
  | zero =>
    intro t ht hat htb
    have hM0' := hM0 t ht hat htb
    have hwt := wge t ht hat
    have : M ≤ M * w t / 2 ^ 0 := by rw [pow_zero, div_one]; nlinarith
    exact (hM t ht hat htb).trans this
  | succ n ih =>
    intro t ht hat htb
    rw [picard_diff_succ hA hf ha n ht hat]
    have r : T.IsRdContinuous (fun s ↦ P (n + 1) s - P n s) :=
      IsRdContinuous.of_continuousOn ((picard_continuousOn hA hf ha (n + 1)).sub
        (picard_continuousOn hA hf ha n))
    have hrw : T.IsRdContinuous (fun s ↦ M / 2 ^ n * (K * w s)) :=
      ((IsRdContinuous.of_continuousOn wcont).const_mul K).const_mul _
    have hM0' := hM0 t ht hat htb
    have hfin : M / 2 ^ n * ((w t - 1) / 2) ≤ M * w t / 2 ^ (n + 1) := by
      have e : M / 2 ^ n * ((w t - 1) / 2) = M * (w t - 1) / 2 ^ (n + 1) := by
        rw [pow_succ]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    refine (T.norm_deltaIntegral_le_deltaIntegral_norm hat).trans ?_
    refine (T.deltaIntegral_mono (hA.clm_apply r).norm hrw ha ht hat fun s hs ↦ ?_).trans ?_
    · have hs' := ih s hs.1 hs.2.1 (hs.2.2.le.trans htb)
      calc ‖A s (P (n + 1) s - P n s)‖ ≤ ‖A s‖ * ‖P (n + 1) s - P n s‖ := (A s).le_opNorm _
        _ ≤ K * (M * w s / 2 ^ n) :=
            mul_le_mul (hAK s hs.1 hs.2.1 (hs.2.2.le.trans htb)) hs' (norm_nonneg _) hK.le
        _ = M / 2 ^ n * (K * w s) := by ring
    · rw [T.deltaIntegral_const_mul, wint t ht]
      exact hfin

/-- Uniform geometric bound for the differences on `(-∞, b]`. -/
theorem picard_diff_unif (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f) (ha : a ∈ T)
    (b : ℝ) : ∃ C, 0 ≤ C ∧ ∀ n, ∀ t ∈ T, t ≤ b → ‖P (n + 1) t - P n t‖ ≤ C / 2 ^ n := by
  obtain ⟨K₀, hK₀, hAK⟩ := hA.exists_norm_le_on_Icc a b
  have hg : T.IsRdContinuous (fun s ↦ P 1 s - P 0 s) :=
    IsRdContinuous.of_continuousOn ((picard_continuousOn hA hf ha 1).sub
      (picard_continuousOn hA hf ha 0))
  obtain ⟨M, hM0, hM⟩ := hg.exists_norm_le_on_Icc a b
  have hK : (0 : ℝ) < K₀ + 1 := by linarith
  obtain ⟨wpos, wcont, -, -⟩ := weight_props (T := T) hK ha
  obtain ⟨W, hW0, hW⟩ := (IsRdContinuous.of_continuousOn wcont).exists_norm_le_on_Icc a b
  refine ⟨M * W, mul_nonneg hM0 hW0, fun n t ht htb ↦ ?_⟩
  rcases lt_or_ge t a with hta | hat
  · rw [picard_of_le (n + 1) hta.le, picard_of_le n hta.le, sub_self, norm_zero]
    positivity
  · have h := picard_diff_le hA hf ha hK (fun r hr har hrb ↦ (hAK r ⟨hr, har, hrb⟩).trans
      (by linarith)) (fun r hr har hrb ↦ hM r ⟨hr, har, hrb⟩) n t ht hat htb
    refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have := hW t ⟨ht, hat, htb⟩
    rw [Real.norm_eq_abs, abs_of_pos (wpos t ht)] at this
    exact mul_le_mul_of_nonneg_left this hM0

end Picard

/-- A sequence in a complete space with `‖x (n+1) - x n‖ ≤ C / 2ⁿ` converges, and
`‖L - x n‖ ≤ 2 C / 2ⁿ`. -/
theorem exists_lim_of_geom {x : ℕ → E} {C : ℝ} (hx : ∀ n, ‖x (n + 1) - x n‖ ≤ C / 2 ^ n) :
    ∃ L, Tendsto x atTop (𝓝 L) ∧ ∀ n, ‖L - x n‖ ≤ 2 * C / 2 ^ n := by
  have hd : ∀ n, dist (x n) (x (n + 1)) ≤ 2 * C / 2 / 2 ^ n := fun n ↦ by
    rw [dist_comm, dist_eq_norm, mul_div_cancel_left₀ C two_ne_zero]; exact hx n
  have hc := cauchySeq_of_le_geometric_two hd
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, hL, fun n ↦ ?_⟩
  have := dist_le_of_le_geometric_two_of_tendsto hd hL n
  rw [dist_comm, dist_eq_norm] at this
  exact this

section Limit

variable {a : ℝ} {y₀ : E}

local notation "P" => picard T A f a y₀

/-- The limit of the Picard iterates. -/
noncomputable def picardLim (T : TimeScale) (A : ℝ → E →L[ℝ] E) (f : ℝ → E) (a : ℝ) (y₀ : E)
    (t : ℝ) : E :=
  limUnder atTop (fun n ↦ picard T A f a y₀ n t)

local notation "Q" => picardLim T A f a y₀

theorem picardLim_sub_le (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f) (ha : a ∈ T)
    (b : ℝ) : ∃ C, 0 ≤ C ∧ ∀ n, ∀ t ∈ T, t ≤ b → ‖Q t - P n t‖ ≤ 2 * C / 2 ^ n := by
  obtain ⟨C, hC, hd⟩ := picard_diff_unif hA hf ha b
  refine ⟨C, hC, fun n t ht htb ↦ ?_⟩
  obtain ⟨L, hL, hLb⟩ := exists_lim_of_geom (x := fun n ↦ P n t) (fun n ↦ hd n t ht htb)
  have : Q t = L := hL.limUnder_eq
  rw [this]
  exact hLb n

theorem picardLim_tendsto (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f) (ha : a ∈ T)
    {t : ℝ} (ht : t ∈ T) : Tendsto (fun n ↦ P n t) atTop (𝓝 (Q t)) := by
  obtain ⟨C, _, hb⟩ := picardLim_sub_le (y₀ := y₀) hA hf ha t
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((tendsto_const_nhds (x := 2 * C)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  rw [norm_sub_rev]; exact hb n t ht le_rfl

theorem picardLim_continuousOn (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f)
    (ha : a ∈ T) : ContinuousOn Q (T : Set ℝ) := by
  intro t ht
  obtain ⟨C, hC, hb⟩ := picardLim_sub_le (y₀ := y₀) hA hf ha (t + 1)
  have hunif : TendstoUniformlyOn (fun n ↦ P n) Q atTop ((T : Set ℝ) ∩ Iio (t + 1)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ ↦ 2 * C / 2 ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    filter_upwards [(hlim.eventually (gt_mem_nhds hε))] with n hn s hs
    rw [dist_eq_norm]
    exact (hb n s hs.1 hs.2.le).trans_lt hn
  have hcont : ContinuousWithinAt Q ((T : Set ℝ) ∩ Iio (t + 1)) t :=
    hunif.continuousOn (Filter.Eventually.of_forall fun n ↦
      (picard_continuousOn hA hf ha n).mono inter_subset_left).frequently t ⟨ht, lt_add_one t⟩
  have hnhds : (T : Set ℝ) ∩ Iio (t + 1) ∈ 𝓝[(T : Set ℝ)] t :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith))
  exact (hcont.mono_of_mem_nhdsWithin hnhds)

theorem picardLim_of_le {t : ℝ} (hta : t ≤ a) : Q t = y₀ := by
  have : (fun n ↦ P n t) = fun _ ↦ y₀ := funext fun n ↦ picard_of_le n hta
  simp only [picardLim, this]
  exact tendsto_const_nhds.limUnder_eq

/-- **Forward existence.** -/
theorem exists_intSol (hA : T.IsRdContinuous A) (hf : T.IsRdContinuous f) {a : ℝ} (ha : a ∈ T)
    (y₀ : E) : ∃ y, IntSol T A f a y ∧ y a = y₀ := by
  have hQc := picardLim_continuousOn (y₀ := y₀) hA hf ha
  have hQa : (picardLim T A f a y₀) a = y₀ := picardLim_of_le le_rfl
  refine ⟨(picardLim T A f a y₀), ⟨hQc, fun t ht hat ↦ ?_⟩, hQa⟩
  rw [hQa]
  obtain ⟨C, hC, hb⟩ := picardLim_sub_le (y₀ := y₀) hA hf ha t
  obtain ⟨K, hK, hAK⟩ := hA.exists_norm_le_on_Icc a t
  -- `P (n+1) t → (picardLim T A f a y₀) t` and `P (n+1) t = y₀ + ∫ (A P n + f) → y₀ + ∫ (A (picardLim T A f a y₀) + f)`.
  have h1 : Tendsto (fun n ↦ picard T A f a y₀ (n + 1) t) atTop (𝓝 ((picardLim T A f a y₀) t)) :=
    (picardLim_tendsto hA hf ha ht).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n ↦ picard T A f a y₀ (n + 1) t) atTop
      (𝓝 (y₀ + T.deltaIntegral (fun s ↦ A s ((picardLim T A f a y₀) s) + f s) a t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (((tendsto_const_nhds (x := K * (2 * C) * (t - a))).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)))
    rw [picard_succ_eq n hat, add_sub_add_left_eq_sub,
      ← T.deltaIntegral_sub (rd_integrand hA hf (picard_continuousOn hA hf ha n))
        (rd_integrand hA hf hQc) ha ht]
    have e : (fun s ↦ A s (picard T A f a y₀ n s) + f s - (A s ((picardLim T A f a y₀) s) + f s)) =
        fun s ↦ A s (picard T A f a y₀ n s - (picardLim T A f a y₀) s) := by
      funext s; simp only [map_sub]; abel
    rw [e]
    refine (T.norm_deltaIntegral_le_of_norm_le (M := K * (2 * C / 2 ^ n)) ha ht hat
      fun s hs ↦ ?_).trans (le_of_eq ?_)
    · calc ‖A s (picard T A f a y₀ n s - (picardLim T A f a y₀) s)‖
            ≤ ‖A s‖ * ‖picard T A f a y₀ n s - (picardLim T A f a y₀) s‖ := (A s).le_opNorm _
        _ ≤ K * (2 * C / 2 ^ n) := by
            refine mul_le_mul (hAK s ⟨hs.1, hs.2.1, hs.2.2.le⟩) ?_ (norm_nonneg _) hK
            rw [norm_sub_rev]; exact hb n s hs.1 hs.2.2.le
    · ring
  exact tendsto_nhds_unique h1 h2

end Limit

end TimeScale.Systems
