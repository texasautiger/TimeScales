/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.DeltaIntegral

/-!
# Differentiating a parameter-dependent `Δ`-integral (Bohner & Peterson, Theorem 1.117)

For `f : ℝ → ℝ → E` write `f^Δ(t, r)` for the `Δ`-derivative of `f(·, r)` at `t`. Theorem 1.117
says that `g(t) = ∫_a^t f(t, r) Δr` and `h(t) = ∫_t^b f(t, r) Δr` satisfy
`g^Δ(t) = ∫_a^t f^Δ(t, r) Δr + f(σ(t), t)` and `h^Δ(t) = ∫_t^b f^Δ(t, r) Δr - f(σ(t), t)`.

## Main statements

* `TimeScale.hasDeltaDerivAt_deltaIntegral_fixed`: the parameter integral over a fixed interval.
* `TimeScale.hasDeltaDerivAt_deltaIntegral_diag`: `(∫_t^s f(s, r) Δr)^Δ = f(σ(t), t)` at `s = t`.
* `TimeScale.hasDeltaDerivAt_deltaIntegral_param` (Theorem 1.117 (i)) and
  `TimeScale.hasDeltaDerivAt_deltaIntegral_param_left` (Theorem 1.117 (ii), Exercise 1.118),
  under the weakened hypotheses described below.
* `TimeScale.hasDeltaDerivAt_deltaIntegral_param_of_continuousWithinAt` and
  `TimeScale.hasDeltaDerivAt_deltaIntegral_param_left_of_continuousWithinAt`: Theorem 1.117 with
  the hypotheses as printed.

## Implementation notes

The book assumes that `f` is continuous at `(t, t)`. We only need this when `σ(t) = t`; at a
right-scattered `t` it suffices that `f` is bounded near `(t, t)`. The weaker form is what the
application to `f(t, r) = h_k(t, σ(r)) g(r)` (Taylor monomials `h_k`, `g` merely rd-continuous)
needs for the convolution theorem (Theorem 3.106): that `f` is in general not continuous at
`(t, t)` when `t` is right-scattered and left-dense.
The uniform estimate is only needed for `r ∈ [a, t)` (resp. between `t` and `b`), rather than
`r ∈ [a, σ(t)]`, and the integrability of `f(s, ·)` that the book leaves implicit is assumed
as rd-continuity. The proof splits `∫_a^s f(s, r) Δr = ∫_a^t f(s, r) Δr + ∫_t^s f(s, r) Δr`
instead of following the printed `ε`-estimate.
-/

@[expose] public section

open Set Filter Topology Metric

namespace TimeScale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- If `a, b ∈ ℝ` and `τ` lies in `[min a b, max a b)`, then `|τ - a| ≤ |b - a|`. -/
theorem abs_sub_le_of_mem_Ico_min_max {a b τ : ℝ} (h1 : min a b ≤ τ) (h2 : τ < max a b) :
    |τ - a| ≤ |b - a| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h] at h1
    rw [max_eq_right h] at h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right h] at h1
    rw [max_eq_left h] at h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

variable (T : TimeScale)

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- The norm bound for `∫_a^b f(t) Δt` in either orientation:
`‖∫_a^b f‖ ≤ M |b - a|` when `‖f‖ ≤ M` on `T ∩ [min a b, max a b)`. -/
theorem norm_deltaIntegral_le_of_norm_le_abs {f : ℝ → E} {a b M : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hbound : ∀ τ ∈ T, min a b ≤ τ → τ < max a b → ‖f τ‖ ≤ M) :
    ‖T.deltaIntegral f a b‖ ≤ M * |b - a| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    refine T.norm_deltaIntegral_le_of_norm_le ha hb hab fun τ hτ ↦ ?_
    exact hbound τ hτ.1 (by rw [min_eq_left hab]; exact hτ.2.1)
      (by rw [max_eq_right hab]; exact hτ.2.2)
  · rw [T.deltaIntegral_symm, norm_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
    refine T.norm_deltaIntegral_le_of_norm_le hb ha hba fun τ hτ ↦ ?_
    exact hbound τ hτ.1 (by rw [min_eq_right hba]; exact hτ.2.1)
      (by rw [max_eq_left hba]; exact hτ.2.2)

/-- For `τ ∈ T` between `s` and `σ(t)`, `|τ - t| ≤ |s - t|` (there is no point of `T` in
`(t, σ(t))`). -/
theorem abs_sub_le_of_mem_Ico_sigma {t s τ : ℝ} (hτ : τ ∈ T) (h1 : min s (T.σ t) ≤ τ)
    (h2 : τ < max s (T.σ t)) : |τ - t| ≤ |s - t| := by
  rcases le_total s (T.σ t) with h | h
  · rw [min_eq_left h] at h1
    rw [max_eq_right h] at h2
    have hτt : τ ≤ t := by
      by_contra hc
      exact T.not_mem_of_lt_of_lt_sigma (not_le.mp hc) h2 hτ
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right h] at h1
    rw [max_eq_left h] at h2
    have := T.le_sigma t
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

omit [CompleteSpace E] in
/-- **The parameter integral over a fixed interval.** If the `Δ`-difference quotients of
`f(·, r)` at `t` converge to `f^Δ(t, r)` uniformly for `r ∈ T` between `c` and `d`, then
`(∫_c^d f(·, r) Δr)^Δ(t) = ∫_c^d f^Δ(t, r) Δr`. -/
theorem hasDeltaDerivAt_deltaIntegral_fixed {f f' : ℝ → ℝ → E} {c d t : ℝ} (hc : c ∈ T)
    (hd : d ∈ T) (ht : t ∈ T) (hf : ∀ s ∈ T, T.IsRdContinuous (f s))
    (hf' : T.IsRdContinuous (f' t))
    (hu : ∀ ε > 0, ∀ᶠ s in 𝓝[(T : Set ℝ)] t, ∀ r ∈ T, min c d ≤ r → r < max c d →
      ‖f (T.σ t) r - f s r - (T.σ t - s) • f' t r‖ ≤ ε * |T.σ t - s|) :
    T.HasDeltaDerivAt (fun s ↦ T.deltaIntegral (f s) c d) (T.deltaIntegral (f' t) c d) t := by
  intro ε hε
  have hpos : 0 < |d - c| + 1 := by positivity
  filter_upwards [hu (ε / (|d - c| + 1)) (div_pos hε hpos), self_mem_nhdsWithin] with s hs hsT
  have hσ := hf (T.σ t) (T.sigma_mem ht)
  have hfs := hf s hsT
  have e : T.deltaIntegral (f (T.σ t)) c d - T.deltaIntegral (f s) c d -
      (T.σ t - s) • T.deltaIntegral (f' t) c d =
      T.deltaIntegral (fun r ↦ f (T.σ t) r - f s r - (T.σ t - s) • f' t r) c d := by
    rw [T.deltaIntegral_sub (hσ.sub hfs) ((isRdContinuous_const T (T.σ t - s)).smul hf') hc hd,
      T.deltaIntegral_sub hσ hfs hc hd, T.deltaIntegral_const_smul]
  rw [e]
  calc ‖T.deltaIntegral (fun r ↦ f (T.σ t) r - f s r - (T.σ t - s) • f' t r) c d‖
      ≤ ε / (|d - c| + 1) * |T.σ t - s| * |d - c| :=
        T.norm_deltaIntegral_le_of_norm_le_abs hc hd fun r hr h1 h2 ↦ hs r hr h1 h2
    _ ≤ ε * |T.σ t - s| := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hpos]
        nlinarith [abs_nonneg (T.σ t - s), abs_nonneg (d - c),
          mul_nonneg hε.le (abs_nonneg (T.σ t - s))]

/-- **The diagonal term.** If `f` is bounded near `(t, t)`, and continuous at `(t, t)` when
`σ(t) = t`, then `s ↦ ∫_t^s f(s, r) Δr` has `Δ`-derivative `f(σ(t), t)` at `t`. -/
theorem hasDeltaDerivAt_deltaIntegral_diag {f : ℝ → ℝ → E} {t : ℝ} (ht : t ∈ T)
    (hf : ∀ s ∈ T, T.IsRdContinuous (f s))
    (hbdd : ∃ M, ∀ᶠ p in 𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t), ‖f p.1 p.2‖ ≤ M)
    (hcont : T.σ t = t →
      ContinuousWithinAt (Function.uncurry f) ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t)) :
    T.HasDeltaDerivAt (fun s ↦ T.deltaIntegral (f s) t s) (f (T.σ t) t) t := by
  intro ε hε
  have key : ∀ s : ℝ, T.deltaIntegral (f (T.σ t)) t (T.σ t) - T.deltaIntegral (f s) t s -
      (T.σ t - s) • f (T.σ t) t = (s - t) • f (T.σ t) t - T.deltaIntegral (f s) t s := by
    intro s
    rw [T.deltaIntegral_sigma _ ht, TimeScale.μ]
    rw [show (s - t) • f (T.σ t) t = (T.σ t - t) • f (T.σ t) t - (T.σ t - s) • f (T.σ t) t by
      rw [← sub_smul]; congr 1; ring]
    abel
  rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
  · -- `σ(t) = t`: use continuity of `f` at `(t, t)`.
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuousWithinAt_iff.mp (hcont hσ) ε hε
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds t hδ)]
      with s hsT hsδ
    rw [key, hσ]
    have hsδ' : |s - t| < δ := by rwa [mem_ball, Real.dist_eq] at hsδ
    have e : (s - t) • f t t - T.deltaIntegral (f s) t s =
        -T.deltaIntegral (fun r ↦ f s r - f t t) t s := by
      rw [T.deltaIntegral_sub (hf s hsT) (isRdContinuous_const T _) ht hsT,
        T.deltaIntegral_const ht hsT]
      abel
    rw [e, norm_neg, abs_sub_comm]
    refine T.norm_deltaIntegral_le_of_norm_le_abs ht hsT fun r hr h1 h2 ↦ ?_
    have hr' := abs_sub_le_of_mem_Ico_min_max h1 h2
    have hd : dist (s, r) (t, t) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hsδ' (hr'.trans_lt hsδ')
    have := (hδf ⟨hsT, hr⟩ hd).le
    rwa [dist_eq_norm] at this
  · -- `t` right-scattered: `f` is bounded near `(t, t)` and `|σ(t) - s| ≥ μ(t) / 2`.
    obtain ⟨M, hM⟩ := hbdd
    obtain ⟨δ, hδ, hδM⟩ := Metric.mem_nhdsWithin_iff.mp hM
    set K := max M 0 + ‖f (T.σ t) t‖
    have hK : 0 ≤ K := by positivity
    have hμ := hrs.mu_pos
    have hη : 0 < min δ (min (T.μ t / 2) (ε * (T.μ t / 2) / (K + 1))) := by positivity
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds t hη)]
      with s hsT hsδ
    rw [key]
    rw [mem_ball, Real.dist_eq, lt_min_iff, lt_min_iff] at hsδ
    obtain ⟨hs1, hs2, hs3⟩ := hsδ
    have hI : ‖T.deltaIntegral (f s) t s‖ ≤ max M 0 * |s - t| := by
      refine T.norm_deltaIntegral_le_of_norm_le_abs ht hsT fun r hr h1 h2 ↦ ?_
      have hr' := abs_sub_le_of_mem_Ico_min_max h1 h2
      have hd : (s, r) ∈ ball (t, t) δ := by
        rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt hs1 (hr'.trans_lt hs1)
      exact (hδM ⟨hd, hsT, hr⟩).trans (le_max_left _ _)
    have hσs : T.μ t / 2 ≤ |T.σ t - s| := by
      rw [← T.add_mu t, le_abs]
      left
      have := (abs_lt.mp hs2).2
      linarith
    calc ‖(s - t) • f (T.σ t) t - T.deltaIntegral (f s) t s‖
        ≤ |s - t| * ‖f (T.σ t) t‖ + max M 0 * |s - t| := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ hI)
          rw [norm_smul, Real.norm_eq_abs]
      _ = K * |s - t| := by ring
      _ ≤ (K + 1) * (ε * (T.μ t / 2) / (K + 1)) := by
          refine mul_le_mul (by linarith) hs3.le (abs_nonneg _) (by linarith)
      _ = ε * (T.μ t / 2) := by field_simp
      _ ≤ ε * |T.σ t - s| := mul_le_mul_of_nonneg_left hσs hε.le

/-- **Theorem 1.117 (i).** Let `a, t ∈ T` with `a ≤ t`, and suppose that the `Δ`-difference
quotients of `f(·, r)` at `t` converge to `f^Δ(t, r)` uniformly for `r ∈ T ∩ [a, t)`, that `f` is
bounded near `(t, t)` and, if `σ(t) = t`, continuous at `(t, t)`. Then
`g(s) = ∫_a^s f(s, r) Δr` satisfies `g^Δ(t) = ∫_a^t f^Δ(t, r) Δr + f(σ(t), t)`. -/
theorem hasDeltaDerivAt_deltaIntegral_param {f f' : ℝ → ℝ → E} {a t : ℝ} (ha : a ∈ T)
    (ht : t ∈ T) (hat : a ≤ t) (hf : ∀ s ∈ T, T.IsRdContinuous (f s))
    (hf' : T.IsRdContinuous (f' t))
    (hu : ∀ ε > 0, ∀ᶠ s in 𝓝[(T : Set ℝ)] t, ∀ r ∈ T, a ≤ r → r < t →
      ‖f (T.σ t) r - f s r - (T.σ t - s) • f' t r‖ ≤ ε * |T.σ t - s|)
    (hbdd : ∃ M, ∀ᶠ p in 𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t), ‖f p.1 p.2‖ ≤ M)
    (hcont : T.σ t = t →
      ContinuousWithinAt (Function.uncurry f) ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t)) :
    T.HasDeltaDerivAt (fun s ↦ T.deltaIntegral (f s) a s)
      (T.deltaIntegral (f' t) a t + f (T.σ t) t) t := by
  have h1 := T.hasDeltaDerivAt_deltaIntegral_fixed ha ht ht hf hf' (by
    simpa only [min_eq_left hat, max_eq_right hat] using hu)
  have h2 := T.hasDeltaDerivAt_deltaIntegral_diag ht hf hbdd hcont
  exact (h1.add h2).congr ht fun s hs ↦ T.deltaIntegral_add_adjacent (hf s hs) ha ht hs

/-- **Theorem 1.117 (ii)** (Exercise 1.118). Under the analogous hypotheses (uniform convergence
for `r ∈ T` between `t` and `b`), `h(s) = ∫_s^b f(s, r) Δr` satisfies
`h^Δ(t) = ∫_t^b f^Δ(t, r) Δr - f(σ(t), t)`. -/
theorem hasDeltaDerivAt_deltaIntegral_param_left {f f' : ℝ → ℝ → E} {b t : ℝ} (hb : b ∈ T)
    (ht : t ∈ T) (hf : ∀ s ∈ T, T.IsRdContinuous (f s)) (hf' : T.IsRdContinuous (f' t))
    (hu : ∀ ε > 0, ∀ᶠ s in 𝓝[(T : Set ℝ)] t, ∀ r ∈ T, min t b ≤ r → r < max t b →
      ‖f (T.σ t) r - f s r - (T.σ t - s) • f' t r‖ ≤ ε * |T.σ t - s|)
    (hbdd : ∃ M, ∀ᶠ p in 𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t), ‖f p.1 p.2‖ ≤ M)
    (hcont : T.σ t = t →
      ContinuousWithinAt (Function.uncurry f) ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t)) :
    T.HasDeltaDerivAt (fun s ↦ T.deltaIntegral (f s) s b)
      (T.deltaIntegral (f' t) t b - f (T.σ t) t) t := by
  have h1 := T.hasDeltaDerivAt_deltaIntegral_fixed ht hb ht hf hf' hu
  have h2 := T.hasDeltaDerivAt_deltaIntegral_diag ht hf hbdd hcont
  refine (h1.sub h2).congr ht fun s hs ↦ ?_
  rw [← T.deltaIntegral_add_adjacent (hf s hs) ht hs hb]
  abel

omit [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] in
/-- Continuity at `(t, t)` gives the local bound used above. -/
theorem exists_bound_of_continuousWithinAt {f : ℝ → ℝ → E} {t : ℝ}
    (hcont : ContinuousWithinAt (Function.uncurry f) ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t)) :
    ∃ M, ∀ᶠ p in 𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t), ‖f p.1 p.2‖ ≤ M :=
  ⟨‖f t t‖ + 1, (hcont.norm.eventually (eventually_lt_nhds (lt_add_one _))).mono
    fun _ hp ↦ hp.le⟩

/-- **Theorem 1.117 (i)**, with the hypotheses as printed: `f` continuous at `(t, t)`, and the
uniform estimate for `r ∈ T ∩ [a, σ(t)]`. -/
theorem hasDeltaDerivAt_deltaIntegral_param_of_continuousWithinAt {f f' : ℝ → ℝ → E} {a t : ℝ}
    (ha : a ∈ T) (ht : t ∈ T) (hat : a ≤ t) (hf : ∀ s ∈ T, T.IsRdContinuous (f s))
    (hcont : ContinuousWithinAt (Function.uncurry f) ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t))
    (hf' : T.IsRdContinuous (f' t))
    (hu : ∀ ε > 0, ∀ᶠ s in 𝓝[(T : Set ℝ)] t, ∀ r ∈ T, a ≤ r → r ≤ T.σ t →
      ‖f (T.σ t) r - f s r - (T.σ t - s) • f' t r‖ ≤ ε * |T.σ t - s|) :
    T.HasDeltaDerivAt (fun s ↦ T.deltaIntegral (f s) a s)
      (T.deltaIntegral (f' t) a t + f (T.σ t) t) t :=
  T.hasDeltaDerivAt_deltaIntegral_param ha ht hat hf hf'
    (fun ε hε ↦ (hu ε hε).mono fun _ hs r hr h1 h2 ↦
      hs r hr h1 (h2.le.trans (T.le_sigma t)))
    (T.exists_bound_of_continuousWithinAt hcont) fun _ ↦ hcont

/-- **Theorem 1.117 (ii)**, with the hypotheses as printed (the uniform estimate for `r ∈ T`
between `t` and `b`, endpoints included). -/
theorem hasDeltaDerivAt_deltaIntegral_param_left_of_continuousWithinAt {f f' : ℝ → ℝ → E}
    {b t : ℝ} (hb : b ∈ T) (ht : t ∈ T) (hf : ∀ s ∈ T, T.IsRdContinuous (f s))
    (hcont : ContinuousWithinAt (Function.uncurry f) ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t))
    (hf' : T.IsRdContinuous (f' t))
    (hu : ∀ ε > 0, ∀ᶠ s in 𝓝[(T : Set ℝ)] t, ∀ r ∈ T, min t b ≤ r → r ≤ max t b →
      ‖f (T.σ t) r - f s r - (T.σ t - s) • f' t r‖ ≤ ε * |T.σ t - s|) :
    T.HasDeltaDerivAt (fun s ↦ T.deltaIntegral (f s) s b)
      (T.deltaIntegral (f' t) t b - f (T.σ t) t) t :=
  T.hasDeltaDerivAt_deltaIntegral_param_left hb ht hf hf'
    (fun ε hε ↦ (hu ε hε).mono fun _ hs r hr h1 h2 ↦ hs r hr h1 h2.le)
    (T.exists_bound_of_continuousWithinAt hcont) fun _ ↦ hcont

end TimeScale
