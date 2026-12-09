/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Leibniz
public import TimeScales.Extensions.NablaIntegral

/-!
# Mixed Leibniz Rules (Bohner & Peterson, Theorem 8.50)

For `f : ℝ → ℝ → E` write `f^Δ(t, s)` and `f^∇(t, s)` for the delta and nabla derivatives of
`f(·, s)` at `t`. Theorem 8.50 (Atıcı and Guseinov) differentiates parameter integrals:

* (i) `[∫_a^t f(t, s) Δs]^Δ = ∫_a^t f^Δ(t, s) Δs + f(σ(t), t)` (this is Theorem 1.117,
  `TimeScale.hasDeltaDerivAt_deltaIntegral_param`);
* (ii) `[∫_a^t f(t, s) Δs]^∇ = ∫_a^t f^∇(t, s) Δs + f(ρ(t), ρ(t))`;
* (iii) `[∫_a^t f(t, s) ∇s]^Δ = ∫_a^t f^Δ(t, s) ∇s + f(σ(t), σ(t))`;
* (iv) `[∫_a^t f(t, s) ∇s]^∇ = ∫_a^t f^∇(t, s) ∇s + f(ρ(t), t)`.

## Implementation notes

The book assumes that "`f`, `f^Δ`, `f^∇` are continuous". As for Theorem 1.117 in
`TimeScales.Leibniz`, we assume instead what the proof uses: that the difference quotients of
`f(·, s)` converge uniformly in `s` between `a` and `t`, that `f` is bounded near `(t, t)` and
continuous at `(t, t)` when `t` is dense on the relevant side, and that the integrands are
integrable (rd- or ld-continuous in `s`).

Parts (ii) and (iii) are proved from generic lemmas for alpha derivatives
(`TimeScale.Alpha.hasAlphaDerivAt_deltaIntegral_fixed`,
`TimeScale.Alpha.hasAlphaDerivAt_deltaIntegral_diag`), part (iii) and (iv) by duality from
parts (ii) and (i) on `-T`.
-/

@[expose] public section

open Set Filter Topology Metric

namespace TimeScale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

namespace Alpha

variable (T : TimeScale) {α : ℝ → ℝ}

omit [CompleteSpace E] in
/-- **The parameter integral over a fixed interval**, for an alpha derivative. -/
theorem hasAlphaDerivAt_deltaIntegral_fixed {f f' : ℝ → ℝ → E} {c d t : ℝ} (hc : c ∈ T)
    (hd : d ∈ T) (hαt : α t ∈ T) (hf : ∀ s ∈ T, T.IsRdContinuous (f s))
    (hf' : T.IsRdContinuous (f' t))
    (hu : ∀ ε > 0, ∀ᶠ s in 𝓝[(T : Set ℝ)] t, ∀ r ∈ T, min c d ≤ r → r < max c d →
      ‖f (α t) r - f s r - (α t - s) • f' t r‖ ≤ ε * |α t - s|) :
    HasAlphaDerivAt (T : Set ℝ) α (fun s ↦ T.deltaIntegral (f s) c d)
      (T.deltaIntegral (f' t) c d) t := by
  intro ε hε
  have hpos : 0 < |d - c| + 1 := by positivity
  filter_upwards [hu (ε / (|d - c| + 1)) (div_pos hε hpos), self_mem_nhdsWithin] with s hs hsT
  have hσ := hf (α t) hαt
  have hfs := hf s hsT
  have e : T.deltaIntegral (f (α t)) c d - T.deltaIntegral (f s) c d -
      (α t - s) • T.deltaIntegral (f' t) c d =
      T.deltaIntegral (fun r ↦ f (α t) r - f s r - (α t - s) • f' t r) c d := by
    rw [T.deltaIntegral_sub (hσ.sub hfs) ((isRdContinuous_const T (α t - s)).smul hf') hc hd,
      T.deltaIntegral_sub hσ hfs hc hd, T.deltaIntegral_const_smul]
  rw [e]
  calc ‖T.deltaIntegral (fun r ↦ f (α t) r - f s r - (α t - s) • f' t r) c d‖
      ≤ ε / (|d - c| + 1) * |α t - s| * |d - c| :=
        T.norm_deltaIntegral_le_of_norm_le_abs hc hd fun r hr h1 h2 ↦ hs r hr h1 h2
    _ ≤ ε * |α t - s| := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hpos]
        nlinarith [abs_nonneg (α t - s), abs_nonneg (d - c),
          mul_nonneg hε.le (abs_nonneg (α t - s))]

/-- **The diagonal term**, for an alpha derivative: if `∫_t^{α(t)} f(α(t), r) Δr = (α(t) - t) c`,
`c = f(t, t)` when `α(t) = t`, and `f` is bounded near `(t, t)` and continuous there when
`α(t) = t`, then `s ↦ ∫_t^s f(s, r) Δr` has alpha derivative `c` at `t`. -/
theorem hasAlphaDerivAt_deltaIntegral_diag {f : ℝ → ℝ → E} {t : ℝ} {c : E} (ht : t ∈ T)
    (hf : ∀ s ∈ T, T.IsRdContinuous (f s))
    (hD : T.deltaIntegral (f (α t)) t (α t) = (α t - t) • c) (hc : α t = t → c = f t t)
    (hbdd : ∃ M, ∀ᶠ p in 𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t), ‖f p.1 p.2‖ ≤ M)
    (hcont : α t = t →
      ContinuousWithinAt (Function.uncurry f) ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t)) :
    HasAlphaDerivAt (T : Set ℝ) α (fun s ↦ T.deltaIntegral (f s) t s) c t := by
  intro ε hε
  have key : ∀ s : ℝ, T.deltaIntegral (f (α t)) t (α t) - T.deltaIntegral (f s) t s -
      (α t - s) • c = (s - t) • c - T.deltaIntegral (f s) t s := by
    intro s
    rw [hD, show (s - t) • c = (α t - t) • c - (α t - s) • c by rw [← sub_smul]; congr 1; ring]
    abel
  by_cases hα : α t = t
  · obtain ⟨δ, hδ, hδf⟩ := Metric.continuousWithinAt_iff.mp (hcont hα) ε hε
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds t hδ)]
      with s hsT hsδ
    rw [key, hα, hc hα]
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
  · obtain ⟨M, hM⟩ := hbdd
    obtain ⟨δ, hδ, hδM⟩ := Metric.mem_nhdsWithin_iff.mp hM
    set K := max M 0 + ‖c‖
    have hK : 0 ≤ K := by positivity
    have hμ : 0 < |α t - t| := abs_pos.mpr (sub_ne_zero.mpr hα)
    have hη : 0 < min δ (min (|α t - t| / 2) (ε * (|α t - t| / 2) / (K + 1))) := by
      positivity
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
    have hσs : |α t - t| / 2 ≤ |α t - s| := by
      have := abs_sub_abs_le_abs_sub (α t - t) (α t - s)
      rw [show α t - t - (α t - s) = s - t by ring] at this
      linarith
    calc ‖(s - t) • c - T.deltaIntegral (f s) t s‖
        ≤ |s - t| * ‖c‖ + max M 0 * |s - t| := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ hI)
          rw [norm_smul, Real.norm_eq_abs]
      _ = K * |s - t| := by ring
      _ ≤ (K + 1) * (ε * (|α t - t| / 2) / (K + 1)) := by
          refine mul_le_mul (by linarith) hs3.le (abs_nonneg _) (by linarith)
      _ = ε * (|α t - t| / 2) := by field_simp
      _ ≤ ε * |α t - s| := mul_le_mul_of_nonneg_left hσs hε.le

end Alpha

variable (T : TimeScale)

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- `∫_t^{ρ(t)} f(r) Δr = (ρ(t) - t) f(ρ(t))`. -/
theorem deltaIntegral_rho {f : ℝ → E} {t : ℝ} (ht : t ∈ T) :
    T.deltaIntegral f t (T.ρ t) = (T.ρ t - t) • f (T.ρ t) := by
  by_cases hρ : T.ρ t = t
  · rw [hρ, deltaIntegral_self, sub_self, zero_smul]
  · have hls : T.IsLeftScattered t := ⟨ht, lt_of_le_of_ne (T.rho_le t) hρ⟩
    have h := T.deltaIntegral_sigma (f := f) (T.rho_mem ht)
    rw [μ, T.sigma_rho_of_isLeftScattered hls] at h
    rw [deltaIntegral_symm, h, ← neg_smul, neg_sub]

/-- **Theorem 8.50 (ii)**: `[∫_a^t f(t, s) Δs]^∇ = ∫_a^t f^∇(t, s) Δs + f(ρ(t), ρ(t))`. -/
theorem hasNablaDerivAt_deltaIntegral_param {f f' : ℝ → ℝ → E} {a t : ℝ} (ha : a ∈ T)
    (ht : t ∈ T) (hat : a ≤ t) (hf : ∀ s ∈ T, T.IsRdContinuous (f s))
    (hf' : T.IsRdContinuous (f' t))
    (hu : ∀ ε > 0, ∀ᶠ s in 𝓝[(T : Set ℝ)] t, ∀ r ∈ T, a ≤ r → r < t →
      ‖f (T.ρ t) r - f s r - (T.ρ t - s) • f' t r‖ ≤ ε * |T.ρ t - s|)
    (hbdd : ∃ M, ∀ᶠ p in 𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t), ‖f p.1 p.2‖ ≤ M)
    (hcont : T.ρ t = t →
      ContinuousWithinAt (Function.uncurry f) ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t)) :
    T.HasNablaDerivAt (fun s ↦ T.deltaIntegral (f s) a s)
      (T.deltaIntegral (f' t) a t + f (T.ρ t) (T.ρ t)) t := by
  have h1 := Alpha.hasAlphaDerivAt_deltaIntegral_fixed T (α := T.ρ) ha ht (T.rho_mem ht) hf hf'
    (by simpa only [min_eq_left hat, max_eq_right hat] using hu)
  have h2 := Alpha.hasAlphaDerivAt_deltaIntegral_diag T (α := T.ρ) (c := f (T.ρ t) (T.ρ t)) ht
    hf (T.deltaIntegral_rho ht) (fun h ↦ by rw [h]) hbdd hcont
  exact HasNablaDerivAt.congr (Alpha.HasAlphaDerivAt.add h1 h2) ht
    fun s hs ↦ T.deltaIntegral_add_adjacent (hf s hs) ha ht hs

/-- **Theorem 8.50 (ii)**, with variable lower limit:
`[∫_t^b f(t, s) Δs]^∇ = ∫_t^b f^∇(t, s) Δs - f(ρ(t), ρ(t))`. -/
theorem hasNablaDerivAt_deltaIntegral_param_left {f f' : ℝ → ℝ → E} {b t : ℝ} (hb : b ∈ T)
    (ht : t ∈ T) (hf : ∀ s ∈ T, T.IsRdContinuous (f s)) (hf' : T.IsRdContinuous (f' t))
    (hu : ∀ ε > 0, ∀ᶠ s in 𝓝[(T : Set ℝ)] t, ∀ r ∈ T, min t b ≤ r → r < max t b →
      ‖f (T.ρ t) r - f s r - (T.ρ t - s) • f' t r‖ ≤ ε * |T.ρ t - s|)
    (hbdd : ∃ M, ∀ᶠ p in 𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t), ‖f p.1 p.2‖ ≤ M)
    (hcont : T.ρ t = t →
      ContinuousWithinAt (Function.uncurry f) ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t)) :
    T.HasNablaDerivAt (fun s ↦ T.deltaIntegral (f s) s b)
      (T.deltaIntegral (f' t) t b - f (T.ρ t) (T.ρ t)) t := by
  have h1 := Alpha.hasAlphaDerivAt_deltaIntegral_fixed T (α := T.ρ) ht hb (T.rho_mem ht) hf hf'
    hu
  have h2 := Alpha.hasAlphaDerivAt_deltaIntegral_diag T (α := T.ρ) (c := f (T.ρ t) (T.ρ t)) ht
    hf (T.deltaIntegral_rho ht) (fun h ↦ by rw [h]) hbdd hcont
  refine HasNablaDerivAt.congr (Alpha.HasAlphaDerivAt.sub h1 h2) ht fun s hs ↦ ?_
  simp only [Pi.sub_apply]
  rw [← T.deltaIntegral_add_adjacent (hf s hs) ht hs hb]
  abel

/-! ### Duality for functions of two variables -/

omit [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] in
theorem map_neg_prod_nhdsWithin_dual (t : ℝ) :
    Filter.map (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) (𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t)) =
      𝓝[(T.dual : Set ℝ) ×ˢ (T.dual : Set ℝ)] (-t, -t) := by
  let h := (Homeomorph.neg ℝ).prodCongr (Homeomorph.neg ℝ)
  have hh : ∀ p : ℝ × ℝ, h p = (-p.1, -p.2) := fun p ↦ rfl
  have himg : h '' ((T : Set ℝ) ×ˢ (T : Set ℝ)) = (T.dual : Set ℝ) ×ˢ (T.dual : Set ℝ) := by
    ext ⟨x, y⟩
    simp only [mem_image, hh, mem_prod, mem_dual, SetLike.mem_coe, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩; simpa using ⟨ha, hb⟩
    · rintro ⟨hx, hy⟩; exact ⟨-x, -y, ⟨hx, hy⟩, neg_neg x, neg_neg y⟩
  have := h.isEmbedding.map_nhdsWithin_eq ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t)
  rw [himg, hh] at this
  exact this

omit [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] in
theorem exists_bound_dual {f : ℝ → ℝ → E} {t : ℝ}
    (hbdd : ∃ M, ∀ᶠ p in 𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t), ‖f p.1 p.2‖ ≤ M) :
    ∃ M, ∀ᶠ p in 𝓝[(T.dual : Set ℝ) ×ˢ (T.dual : Set ℝ)] (-t, -t),
      ‖(fun y x ↦ f (-y) (-x)) p.1 p.2‖ ≤ M := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M, ?_⟩
  rw [← map_neg_prod_nhdsWithin_dual, eventually_map]
  simpa using hM

omit [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] in
theorem continuousWithinAt_uncurry_dual {f : ℝ → ℝ → E} {t : ℝ}
    (hcont : ContinuousWithinAt (Function.uncurry f) ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t)) :
    ContinuousWithinAt (Function.uncurry fun y x ↦ f (-y) (-x))
      ((T.dual : Set ℝ) ×ˢ (T.dual : Set ℝ)) (-t, -t) := by
  unfold ContinuousWithinAt
  rw [← map_neg_prod_nhdsWithin_dual, tendsto_map'_iff]
  simp only [Function.comp_def, Function.uncurry, neg_neg]
  exact hcont

/-- **Theorem 8.50 (iv)**: `[∫_a^t f(t, s) ∇s]^∇ = ∫_a^t f^∇(t, s) ∇s + f(ρ(t), t)`. -/
theorem hasNablaDerivAt_nablaIntegral_param {f f' : ℝ → ℝ → E} {a t : ℝ} (ha : a ∈ T)
    (ht : t ∈ T) (hf : ∀ s ∈ T, T.IsLdContinuous (f s)) (hf' : T.IsLdContinuous (f' t))
    (hu : ∀ ε > 0, ∀ᶠ s in 𝓝[(T : Set ℝ)] t, ∀ r ∈ T, min t a < r → r ≤ max t a →
      ‖f (T.ρ t) r - f s r - (T.ρ t - s) • f' t r‖ ≤ ε * |T.ρ t - s|)
    (hbdd : ∃ M, ∀ᶠ p in 𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t), ‖f p.1 p.2‖ ≤ M)
    (hcont : T.ρ t = t →
      ContinuousWithinAt (Function.uncurry f) ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t)) :
    T.HasNablaDerivAt (fun s ↦ T.nablaIntegral (f s) a s)
      (T.nablaIntegral (f' t) a t + f (T.ρ t) t) t := by
  rw [hasNablaDerivAt_iff_dual]
  have hu' : ∀ ε > 0, ∀ᶠ y in 𝓝[(T.dual : Set ℝ)] (-t), ∀ x ∈ T.dual,
      min (-t) (-a) ≤ x → x < max (-t) (-a) →
      ‖f (-T.dual.σ (-t)) (-x) - f (-y) (-x) - (T.dual.σ (-t) - y) • -f' (- -t) (-x)‖ ≤
        ε * |T.dual.σ (-t) - y| := by
    intro ε hε
    rw [eventually_nhdsWithin_dual]
    filter_upwards [hu ε hε] with s hs x hx h1 h2
    rw [min_neg_neg] at h1
    rw [max_neg_neg] at h2
    have := hs (-x) hx (by linarith) (by linarith)
    simp only [sigma_dual, neg_neg]
    rw [show -T.ρ t - -s = -(T.ρ t - s) by ring, abs_neg, neg_smul, smul_neg, neg_neg]
    exact this
  have h := T.dual.hasDeltaDerivAt_deltaIntegral_param_left (f := fun y x ↦ f (-y) (-x))
    (f' := fun y x ↦ -f' (-y) (-x)) (b := -a) (t := -t) (by simpa using ha) (by simpa using ht)
    (fun y hy ↦ (hf (-y) hy).dual) (by simpa using hf'.dual.neg) hu' (T.exists_bound_dual hbdd)
    (fun h ↦ T.continuousWithinAt_uncurry_dual (hcont (by
      rw [sigma_dual, neg_neg] at h; linarith)))
  convert h using 1
  · ext x; simp [nablaIntegral]
  · simp only [nablaIntegral, sigma_dual, neg_neg, T.dual.deltaIntegral_neg]
    abel

/-- **Theorem 8.50 (iii)**: `[∫_a^t f(t, s) ∇s]^Δ = ∫_a^t f^Δ(t, s) ∇s + f(σ(t), σ(t))`. -/
theorem hasDeltaDerivAt_nablaIntegral_param {f f' : ℝ → ℝ → E} {a t : ℝ} (ha : a ∈ T)
    (ht : t ∈ T) (hf : ∀ s ∈ T, T.IsLdContinuous (f s)) (hf' : T.IsLdContinuous (f' t))
    (hu : ∀ ε > 0, ∀ᶠ s in 𝓝[(T : Set ℝ)] t, ∀ r ∈ T, min t a < r → r ≤ max t a →
      ‖f (T.σ t) r - f s r - (T.σ t - s) • f' t r‖ ≤ ε * |T.σ t - s|)
    (hbdd : ∃ M, ∀ᶠ p in 𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t), ‖f p.1 p.2‖ ≤ M)
    (hcont : T.σ t = t →
      ContinuousWithinAt (Function.uncurry f) ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t)) :
    T.HasDeltaDerivAt (fun s ↦ T.nablaIntegral (f s) a s)
      (T.nablaIntegral (f' t) a t + f (T.σ t) (T.σ t)) t := by
  rw [hasDeltaDerivAt_iff_dual]
  have hu' : ∀ ε > 0, ∀ᶠ y in 𝓝[(T.dual : Set ℝ)] (-t), ∀ x ∈ T.dual,
      min (-t) (-a) ≤ x → x < max (-t) (-a) →
      ‖f (-T.dual.ρ (-t)) (-x) - f (-y) (-x) - (T.dual.ρ (-t) - y) • -f' (- -t) (-x)‖ ≤
        ε * |T.dual.ρ (-t) - y| := by
    intro ε hε
    rw [eventually_nhdsWithin_dual]
    filter_upwards [hu ε hε] with s hs x hx h1 h2
    rw [min_neg_neg] at h1
    rw [max_neg_neg] at h2
    have := hs (-x) hx (by linarith) (by linarith)
    simp only [rho_dual, neg_neg]
    rw [show -T.σ t - -s = -(T.σ t - s) by ring, abs_neg, neg_smul, smul_neg, neg_neg]
    exact this
  have h := T.dual.hasNablaDerivAt_deltaIntegral_param_left (f := fun y x ↦ f (-y) (-x))
    (f' := fun y x ↦ -f' (-y) (-x)) (b := -a) (t := -t) (by simpa using ha) (by simpa using ht)
    (fun y hy ↦ (hf (-y) hy).dual) (by simpa using hf'.dual.neg) hu' (T.exists_bound_dual hbdd)
    (fun h ↦ T.continuousWithinAt_uncurry_dual (hcont (by
      rw [rho_dual, neg_neg] at h; linarith)))
  convert h using 1
  · ext x; simp [nablaIntegral]
  · simp only [nablaIntegral, rho_dual, neg_neg, T.dual.deltaIntegral_neg]
    abel

end TimeScale
