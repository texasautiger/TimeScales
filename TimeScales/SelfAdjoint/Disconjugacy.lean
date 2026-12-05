/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.Oscillation
public import TimeScales.SelfAdjoint.Cauchy

/-!
# Disconjugacy, Picone's identity and Jacobi's condition (Bohner & Peterson, §4.3)

## Main definitions

* `TimeScale.SelfAdjoint.IsPiecewiseC1rd T u u' a c`: `u ∈ C¹_prd([a, c])` with (piecewise)
  derivative `u'`.
* `TimeScale.SelfAdjoint.IsAdmissible T a b u u'`: `u ∈ 𝒜`, i.e. `u ∈ C¹_prd([a, σ²(b)])`,
  `u(a) = u(σ²(b)) = 0`.
* `TimeScale.SelfAdjoint.quadFunctional T p q a b u u'`:
  `ℱ(u) = ∫_a^{σ²(b)} (p (u^Δ)² - q (u^σ)²) Δt`.
* `TimeScale.SelfAdjoint.IsPosDefOn T p q a b` (Definition 4.54).

## Main statements

* `TimeScale.SelfAdjoint.disconjugate_iff_exists_pos` (Theorem 4.53).
* `TimeScale.SelfAdjoint.picone` (Theorem 4.55, Picone's identity).
* `TimeScale.SelfAdjoint.quadFunctional_cutoff` (Theorem 4.56).
* `TimeScale.SelfAdjoint.jacobi` (Theorem 4.57, Jacobi's condition).
* `TimeScale.SelfAdjoint.disconjugate_q_zero` (Exercise 4.58).

## Implementation notes

* A function in `C¹_prd` is given together with its derivative `u'`: there is a partition
  `a = τ₀ < ⋯ < τₙ = c` of points of `T` such that on each `[τᵢ, τᵢ₊₁]` the function `u` agrees
  with a function in `C¹_rd(T)`, whose derivative is `u'` on `[τᵢ, τᵢ₊₁)`. At a right-scattered
  break point `u'` is therefore the forward difference quotient, as in the book; at a
  right-dense break point its value does not affect `ℱ`.
* Theorem 4.56 is stated with the cut-off function `u` written out (`u = 0` on `[a, c]`, `u = x`
  on `[σ(c), d]`, `u = 0` on `[σ(d), σ²(b)]`; the display is lost in the text extract and was
  rebuilt from the proof), and `u'` given by forward difference quotients at `c` and `d`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

variable (T : TimeScale)

/-- `u ∈ C¹_prd([a, c])` with derivative `u'`: on each interval of a finite partition of
`[a, c]` by points of `T`, `u` agrees with a `C¹_rd` function whose derivative is `u'`. -/
def IsPiecewiseC1rd (u u' : ℝ → ℝ) (a c : ℝ) : Prop :=
  ∃ (n : ℕ) (τ : ℕ → ℝ) (v v' : ℕ → ℝ → ℝ), τ 0 = a ∧ τ n = c ∧ (∀ i ≤ n, τ i ∈ T) ∧
    (∀ i < n, τ i ≤ τ (i + 1)) ∧
    ∀ i < n, T.IsRdContinuous (v' i) ∧ (∀ t ∈ T.kappa, T.HasDeltaDerivAt (v i) (v' i t) t) ∧
      (∀ t ∈ T, τ i ≤ t → t ≤ τ (i + 1) → u t = v i t) ∧
      (∀ t ∈ T, τ i ≤ t → t < τ (i + 1) → u' t = v' i t)

/-- The class `𝒜`: `u ∈ C¹_prd([a, σ²(b)])` with `u(a) = u(σ²(b)) = 0`. -/
def IsAdmissible (a b : ℝ) (u u' : ℝ → ℝ) : Prop :=
  IsPiecewiseC1rd T u u' a (T.σ (T.σ b)) ∧ u a = 0 ∧ u (T.σ (T.σ b)) = 0

/-- The quadratic functional `ℱ(u) = ∫_a^{σ²(b)} (p(t) (u^Δ(t))² - q(t) u²(σ(t))) Δt`. -/
noncomputable def quadFunctional (p q : ℝ → ℝ) (a b : ℝ) (u u' : ℝ → ℝ) : ℝ :=
  T.deltaIntegral (fun t ↦ p t * u' t ^ 2 - q t * u (T.σ t) ^ 2) a (T.σ (T.σ b))

/-- **Definition 4.54.** `ℱ` is *positive definite* on `𝒜` if `ℱ(u) ≥ 0` for all `u ∈ 𝒜` and
`ℱ(u) = 0` only for `u = 0`. -/
def IsPosDefOn (p q : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ u u', IsAdmissible T a b u u' →
    0 ≤ quadFunctional T p q a b u u' ∧
      (quadFunctional T p q a b u u' = 0 → ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → u t = 0)

variable {T}

/-- A function with `f^Δ > 0` on `[a, b)` that is continuous at `b` satisfies `f(a) < f(b)`. -/
theorem lt_of_hasDeltaDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a < b) (hd : ∀ t ∈ T, a ≤ t → t < b → T.HasDeltaDerivAt f (f' t) t ∧ 0 < f' t)
    (hc : ContinuousWithinAt f (T : Set ℝ) b) : f a < f b := by
  have hmono : ∀ s ∈ T, a ≤ s → s ≤ b → f s ≤ f b := by
    intro s hs has hsb
    have := le_of_hasDeltaDerivAt_nonpos (f := fun r ↦ -f r) (f' := fun r ↦ -f' r) hs hb hsb
      (fun t ht h1 h2 ↦ ⟨(hd t ht (has.trans h1) h2).1.neg,
        by linarith [(hd t ht (has.trans h1) h2).2]⟩) hc.neg
    linarith
  obtain ⟨hda, hpa⟩ := hd a ha le_rfl hab
  rcases T.sigma_eq_self_or_isRightScattered ha with hσ | hrs
  · have hrd : T.IsRightDense a := ⟨ha, hσ, b, hb, hab⟩
    have := (T.isRightDense_iff_nhdsWithin_Ioi_neBot ha).mp hrd
    have hev := hda (f' a / 2) (by linarith)
    rw [hσ] at hev
    have hev' : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi a] a,
        ‖f a - f s - (a - s) • f' a‖ ≤ f' a / 2 * |a - s| :=
      nhdsWithin_mono a inter_subset_left hev
    have hb' : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi a] a, s < b :=
      nhdsWithin_le_nhds (Iio_mem_nhds hab)
    have hm : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi a] a, s ∈ (T : Set ℝ) ∩ Ioi a :=
      self_mem_nhdsWithin
    obtain ⟨s, h1, h2, hsT, has⟩ := (hev'.and (hb'.and hm)).exists
    rw [Set.mem_Ioi] at has
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_neg (by linarith : a - s < 0)] at h1
    have h3 := (abs_le.mp h1).2
    have := hmono s hsT has.le h2.le
    nlinarith
  · have e := hda.apply_sigma ha
    rw [smul_eq_mul] at e
    have hμ : 0 < T.μ a := lt_of_le_of_ne (T.mu_nonneg a)
      (fun h ↦ hrs.2.ne ((T.mu_eq_zero_iff a).mp h.symm).symm)
    have := hmono _ (T.sigma_mem ha) (T.le_sigma a) (T.sigma_le_of_lt hb hab)
    nlinarith

/-- Generalized zeros of `-v` are those of `v`. -/
theorem isGenZeroIn_neg {p v : ℝ → ℝ} {c d t : ℝ} (h : IsGenZeroIn T p v c d t) :
    IsGenZeroIn T p (fun s ↦ -1 * v s + 0 * v s) c d t := by
  obtain ⟨h1, h2, h3, h4 | h4⟩ := h
  · exact ⟨h1, h2, h3, Or.inl (by simp [h4])⟩
  · exact ⟨h1, h2, h3, Or.inr ⟨h4.1, h4.2.1, by nlinarith [h4.2.2]⟩⟩

/-- The core of Theorem 4.53: if `x > 0` on `[c₀, d]` and `W(x, v) = C/p` with `C > 0`, then
`v` has no two generalized zeros in `[c, d]`. -/
theorem not_two_genZero_aux {p q x v : ℝ → ℝ} (hp : ∀ t ∈ T, 0 < p t)
    (hx : IsSolution T p q 0 x) (hv : IsSolution T p q 0 v) {c₀ c d C : ℝ}
    (hpos : ∀ t ∈ T, c₀ ≤ t → t ≤ d → 0 < x t)
    (hC : ∀ t ∈ T.kappa, wronskian T x v t = C / p t) (hC0 : 0 < C) {t₁ t₂ : ℝ}
    (h12 : t₁ < t₂) (g1 : IsGenZeroIn T p v c d t₁) (g2 : IsGenZeroIn T p v c d t₂)
    (hc₀ : c₀ ≤ c) (hρ₁ : c < t₁ → c₀ ≤ T.ρ t₁) (hρ₂ : c < t₂ → c₀ ≤ T.ρ t₂) : False := by
  obtain ⟨ht₁, hct₁, ht₁d, g1⟩ := g1
  obtain ⟨ht₂, hct₂, ht₂d, g2⟩ := g2
  have hxc := hx.1.continuousOn
  have hvc := hv.1.continuousOn
  have hderiv : ∀ s ∈ T, c₀ ≤ s → s < t₂ →
      T.HasDeltaDerivAt (fun r ↦ v r / x r) (C / p s / (x s * x (T.σ s))) s ∧
        0 < C / p s / (x s * x (T.σ s)) := by
    intro s hs h1 h2
    have hsk := T.mem_kappa_of_lt hs ht₂ h2
    have hσ : T.σ s ≤ d := (T.sigma_le_of_lt ht₂ h2).trans ht₂d
    have hxs := hpos s hs h1 (h2.le.trans ht₂d)
    have hxσ := hpos _ (T.sigma_mem hs) (h1.trans (T.le_sigma s)) hσ
    refine ⟨?_, div_pos (div_pos hC0 (hp s hs)) (mul_pos hxs hxσ)⟩
    convert (hv.1.1 s hsk).hasDeltaDerivAt.div (hx.1.1 s hsk).hasDeltaDerivAt hs hxs.ne'
      hxσ.ne' using 1
    rw [← hC s hsk, wronskian]
    ring
  have hmono : ∀ s ∈ T, ∀ t ∈ T, c₀ ≤ s → s < t → t ≤ t₂ → v s / x s < v t / x t := by
    intro s hs t ht h1 h2 h3
    refine lt_of_hasDeltaDerivAt_pos hs ht h2
      (fun r hr hr1 hr2 ↦ hderiv r hr (h1.trans hr1) (hr2.trans_le h3))
      ((hvc t ht).div (hxc t ht) (hpos t ht (h1.trans h2.le) (h3.trans ht₂d)).ne')
  have hsc : ∀ t ∈ T, c₀ ≤ T.ρ t → T.ρ t < t → t ≤ t₂ → t ≤ d →
      p (T.ρ t) * v (T.ρ t) * v t < 0 → v (T.ρ t) / x (T.ρ t) < 0 ∧ 0 < v t / x t := by
    intro t ht hρ hρt htt₂ htd hneg
    have hρT := T.rho_mem ht
    have hxρ := hpos _ hρT hρ (hρt.le.trans htd)
    have hxt := hpos t ht (hρ.trans hρt.le) htd
    have hm := hmono _ hρT t ht hρ hρt htt₂
    have hpρ := hp _ hρT
    have e : p (T.ρ t) * v (T.ρ t) * v t =
        (p (T.ρ t) * x (T.ρ t) * x t) * (v (T.ρ t) / x (T.ρ t) * (v t / x t)) := by
      field_simp
    rw [e] at hneg
    have hpos3 : 0 < p (T.ρ t) * x (T.ρ t) * x t := by positivity
    have hprod : v (T.ρ t) / x (T.ρ t) * (v t / x t) < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    constructor <;> nlinarith
  -- `t₁` gives `w(t₁) ≥ 0`
  have hw1 : 0 ≤ v t₁ / x t₁ := by
    rcases g1 with h0 | ⟨hct, hls, hneg⟩
    · rw [h0, zero_div]
    · exact (hsc t₁ ht₁ (hρ₁ hct) hls.2 h12.le ht₁d hneg).2.le
  -- `t₂` gives `w(t₁) < 0`
  have hw2 : v t₁ / x t₁ < 0 := by
    rcases g2 with h0 | ⟨hct, hls, hneg⟩
    · have := hmono t₁ ht₁ t₂ ht₂ (hc₀.trans hct₁) h12 le_rfl
      rwa [h0, zero_div] at this
    · have h := (hsc t₂ ht₂ (hρ₂ hct) hls.2 le_rfl ht₂d hneg).1
      have hle : t₁ ≤ T.ρ t₂ := T.le_rho_of_lt ht₁ h12
      rcases hle.lt_or_eq with hlt | heq
      · exact (hmono t₁ ht₁ _ (T.rho_mem ht₂) (hc₀.trans hct₁) hlt (T.rho_le t₂)).trans h
      · rwa [heq]
  linarith

/-- Theorem 4.53, second part, with an explicit lower end `c₀` for the positivity of `x`. -/
theorem disconjugate_of_pos_aux {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hx : IsSolution T p q 0 x) {c d : ℝ} (v : ℝ → ℝ)
    (hv : IsSolution T p q 0 v) {t₁ t₂ : ℝ} (h12 : t₁ < t₂) (g1 : IsGenZeroIn T p v c d t₁)
    (g2 : IsGenZeroIn T p v c d t₂) {c₀ : ℝ} (hc₀ : c₀ ≤ c)
    (hρ₁ : c < t₁ → c₀ ≤ T.ρ t₁) (hρ₂ : c < t₂ → c₀ ≤ T.ρ t₂)
    (hpos : ∀ t ∈ T, c₀ ≤ t → t ≤ d → 0 < x t) : ∀ t ∈ T, v t = 0 := by
  obtain ⟨C, hC⟩ := abel hyp hx hv
  have ht₁k : t₁ ∈ T.kappa := T.mem_kappa_of_lt g1.1 g2.1 h12
  rcases lt_trichotomy C 0 with hneg | h0 | hpos'
  · have hv' := hv.linear_comb hv (-1) 0
    have hC' : ∀ t ∈ T.kappa, wronskian T x (fun s ↦ -1 * v s + 0 * v s) t = -C / p t := by
      intro t ht
      rw [wronskian, (hasDeltaDerivAt_linear_comb (hv.1.1 t ht) (hv.1.1 t ht) _ _).deltaDeriv_eq ht,
        neg_div, ← hC t ht, wronskian]
      ring
    exact (not_two_genZero_aux hp hx hv' hpos hC' (by linarith) h12 (isGenZeroIn_neg g1)
      (isGenZeroIn_neg g2) hc₀ hρ₁ hρ₂).elim
  · -- `v` is a multiple of `x`
    have hxt₁ := hpos t₁ g1.1 (hc₀.trans g1.2.1) g1.2.2.1
    have hW := hC t₁ ht₁k
    rw [h0, zero_div, wronskian] at hW
    have hk := hv.eq_of_initial hyp (hx.linear_comb hx (v t₁ / x t₁) 0) ht₁k
      (by field_simp; ring) (by
        rw [(hasDeltaDerivAt_linear_comb (hx.1.1 t₁ ht₁k) (hx.1.1 t₁ ht₁k) _ _).deltaDeriv_eq
          ht₁k]
        field_simp
        linarith)
    have hv0 : v t₁ = 0 := by
      rcases g1.2.2.2 with h | ⟨hct, hls, hneg⟩
      · exact h
      · have hρT := T.rho_mem g1.1
        have hxρ := hpos _ hρT (hρ₁ hct) ((T.rho_le t₁).trans g1.2.2.1)
        rw [hk _ hρT] at hneg
        have hpρ := hp _ hρT
        by_contra hne
        have : 0 < p (T.ρ t₁) * (v t₁ / x t₁ * x (T.ρ t₁) + 0 * x (T.ρ t₁)) * v t₁ := by
          have e : p (T.ρ t₁) * (v t₁ / x t₁ * x (T.ρ t₁) + 0 * x (T.ρ t₁)) * v t₁ =
              p (T.ρ t₁) * x (T.ρ t₁) / x t₁ * (v t₁ * v t₁) := by ring
          rw [e]
          exact mul_pos (div_pos (mul_pos hpρ hxρ) hxt₁) (mul_self_pos.mpr hne)
        linarith
    intro t ht
    rw [hk t ht, hv0]
    ring
  · exact (not_two_genZero_aux hp hx hv hpos hC hpos' h12 g1 g2 hc₀ hρ₁ hρ₂).elim

/-- The solutions `u` (`u(a) = 0`, `u^Δ(a) = 1`) and `v` (`v(σ²(b)) = 0`, `v^Δ(σ(b)) = -1`) of a
disconjugate equation: `u > 0` on `(a, σ²(b)]` and `v > 0` on `[a, σ²(b))`. -/
theorem exists_pos_pair_of_disconjugate {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (hdis : IsDisconjugateOn T p q a (T.σ (T.σ b))) :
    ∃ u v, IsSolution T p q 0 u ∧ IsSolution T p q 0 v ∧ u a = 0 ∧ T.deltaDeriv u a = 1 ∧
      v (T.σ (T.σ b)) = 0 ∧ T.deltaDeriv v (T.σ b) = -1 ∧
      (∀ t ∈ T, a < t → t ≤ T.σ (T.σ b) → 0 < u t) ∧
      ∀ t ∈ T, a ≤ t → t < T.σ (T.σ b) → 0 < v t := by
  set B := T.σ (T.σ b) with hBdef
  have hbT := T.kappa_subset hb.1
  have hσbT := T.sigma_mem hbT
  have hBT : B ∈ T := T.sigma_mem hσbT
  have hbσb := T.le_sigma b
  have hσbB : T.σ b ≤ B := T.le_sigma _
  have haB : a ≤ B := hab.trans (hbσb.trans hσbB)
  have hak : a ∈ T.kappa := mem_kappa_of_le ha hb.1 hab
  have h0 : T.IsRdContinuous (0 : ℝ → ℝ) := isRdContinuous_const T (0 : ℝ)
  have hd0 : ∀ y : ℝ → ℝ, (∀ t ∈ T, y t = 0) → ∀ t ∈ T.kappa, T.deltaDeriv y t = 0 :=
    fun y hy t ht ↦ ((hasDeltaDerivAt_const T (0 : ℝ) t).congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin] with s hs using (hy s hs).symm)
      (hy _ (T.sigma_mem (T.kappa_subset ht))).symm).deltaDeriv_eq ht
  -- `u(a) = 0`, `u^Δ(a) = 1`
  obtain ⟨u, hu, hu0, hu1⟩ := exists_isSolution hyp h0 hak 0 1
  have hza : IsGenZeroIn T p u a B a := ⟨ha, le_rfl, haB, Or.inl hu0⟩
  have hnu : ∀ s, a < s → ¬IsGenZeroIn T p u a B s := fun s has g ↦ by
    have := hd0 u (hdis u hu ⟨a, s, has, hza, g⟩) a hak
    rw [hu1] at this
    exact one_ne_zero this
  have hcu := hu.1.continuousOn
  have hupos : ∀ t ∈ T, a ≤ t → t ≤ B → a < t → 0 < u t := by
    refine T.induction_Icc ha (fun h ↦ absurd h (lt_irrefl a)) ?_ ?_ ?_
    · intro t ht hat htB hrs hS _
      have hσB : T.σ t ≤ B := T.sigma_le_of_lt hBT htB
      have hσT := T.sigma_mem ht
      rcases hat.lt_or_eq with hat' | rfl
      · have hut := hS hat'
        by_contra hle
        rw [not_lt] at hle
        rcases hle.lt_or_eq with hneg | hzero
        · refine hnu _ (hat'.trans hrs.2) ⟨hσT, (hat'.trans hrs.2).le, hσB, Or.inr
            ⟨hat'.trans hrs.2, T.isLeftScattered_sigma_of_isRightScattered hrs, ?_⟩⟩
          rw [T.rho_sigma_of_isRightScattered hrs]
          have := mul_pos (hp t ht) hut
          nlinarith
        · exact hnu _ (hat'.trans hrs.2) ⟨hσT, (hat'.trans hrs.2).le, hσB, Or.inl hzero⟩
      · have e := (hu.1.1 a hak).hasDeltaDerivAt.apply_sigma ht
        rw [smul_eq_mul, hu0, hu1] at e
        rw [e]
        have hμ : 0 < T.μ a := lt_of_le_of_ne (T.mu_nonneg a)
          (fun h ↦ hrs.2.ne ((T.mu_eq_zero_iff a).mp h.symm).symm)
        linarith
    · intro t ht hat _ hrd hS
      rcases hat.lt_or_eq with hat' | rfl
      · have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, 0 < u s := (hcu t ht).eventually
          (lt_mem_nhds (hS hat'))
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        exact ⟨δ, hδ, fun s hs hts hsδ _ _ ↦
          hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith) hs⟩
      · have hev := (hu.1.1 a hak).hasDeltaDerivAt (1 / 2) (by norm_num)
        rw [hrd.2.1, hu1, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        refine ⟨δ, hδ, fun s hs hts hsδ _ _ ↦ ?_⟩
        have h1 := hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith) hs
        rw [smul_eq_mul, Real.norm_eq_abs, abs_of_neg (by linarith : a - s < 0), hu0] at h1
        have := (abs_le.mp h1).2
        linarith
    · intro t ht hat htB hld hprev _
      have := (T.isLeftDense_iff_nhdsWithin_Iio_neBot ht).mp hld
      have hge : 0 ≤ u t := by
        refine ge_of_tendsto ((hcu t ht).tendsto.mono_left
          (nhdsWithin_mono t (inter_subset_left : (T : Set ℝ) ∩ Iio t ⊆ T))) ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hat), self_mem_nhdsWithin]
          with s hs1 hs2
        exact (hprev s hs2.1 (le_of_lt hs1) hs2.2 hs1).le
      exact lt_of_le_of_ne hge fun h ↦ hnu t hat ⟨ht, hat.le, htB, Or.inl h.symm⟩
  -- `v(σ(b)) = μ(σ(b))`, `v^Δ(σ(b)) = -1`, so `v(σ²(b)) = 0`
  obtain ⟨v, hv, hv0, hv1⟩ := exists_isSolution hyp h0 hb.2 (T.μ (T.σ b)) (-1)
  have hvB : v B = 0 := by
    have e := (hv.1.1 _ hb.2).hasDeltaDerivAt.apply_sigma hσbT
    rw [smul_eq_mul, hv0, hv1] at e
    rw [hBdef, e]
    ring
  have hzB : IsGenZeroIn T p v a B B := ⟨hBT, haB, le_rfl, Or.inl hvB⟩
  have hnv : ∀ s, s < B → ¬IsGenZeroIn T p v a B s := fun s hsB g ↦ by
    have := hd0 v (hdis v hv ⟨s, B, hsB, g, hzB⟩) _ hb.2
    rw [hv1] at this
    norm_num at this
  have hcv := hv.1.continuousOn
  have hvpos : ∀ t ∈ T, t ≤ B → a ≤ t → t < B → 0 < v t := by
    refine T.induction_left hBT (fun _ h ↦ absurd h (lt_irrefl B)) ?_ ?_ ?_
    · intro t ht htB hls hS hρa hρB
      have hρT := T.rho_mem ht
      have hσρ : T.σ (T.ρ t) = t := T.sigma_rho_of_isLeftScattered hls
      rcases htB.lt_or_eq with htB' | rfl
      · have hvt := hS (hρa.trans (T.rho_le t)) htB'
        by_contra hle
        rw [not_lt] at hle
        rcases hle.lt_or_eq with hneg | hzero
        · refine hnv t htB' ⟨ht, hρa.trans (T.rho_le t), htB, Or.inr
            ⟨hρa.trans_lt hls.2, hls, ?_⟩⟩
          have := mul_pos (hp _ hρT) hvt
          nlinarith
        · exact hnv _ hρB ⟨hρT, hρa, hρB.le, Or.inl hzero⟩
      · -- `t = σ²(b)` is left-scattered
        by_cases hσ : T.σ b < T.σ (T.σ b)
        · have hrs : T.IsRightScattered (T.σ b) := ⟨hσbT, hσ⟩
          rw [T.rho_sigma_of_isRightScattered hrs, hv0]
          exact lt_of_le_of_ne (T.mu_nonneg _)
            (fun h ↦ hσ.ne ((T.mu_eq_zero_iff _).mp h.symm).symm)
        · have hσeq : T.σ (T.σ b) = T.σ b := le_antisymm (not_lt.mp hσ) (T.le_sigma _)
          have hBσ : B = T.σ b := by rw [hBdef, hσeq]
          have hσr : T.σ (T.ρ B) = T.σ b := by rw [hσρ, hBσ]
          have hrlt : T.ρ B < T.σ b := by rw [← hBσ]; exact hls.2
          have hr2 : T.ρ B ∈ kappa2 T := mem_kappa2_of_lt hρT hb.2 hrlt
          have hμr : 0 < T.μ (T.ρ B) := lt_of_le_of_ne (T.mu_nonneg _)
            (fun h ↦ by
              have := (T.mu_eq_zero_iff _).mp h.symm
              rw [hσr] at this
              exact hrlt.ne this.symm)
          have hvσr : v (T.σ (T.ρ B)) = 0 := by rw [hσρ]; exact hvB
          have hL : T.deltaDeriv (quasiDeriv T p v) (T.ρ B) + q (T.ρ B) * v (T.σ (T.ρ B)) = 0 :=
            hv.2 _ hr2
          rw [hvσr, mul_zero, add_zero] at hL
          have eq := (hv.1.3 _ hr2).hasDeltaDerivAt.apply_sigma hρT
          rw [smul_eq_mul, hL, mul_zero, add_zero, hσr] at eq
          simp only [quasiDeriv] at eq
          rw [hv1] at eq
          have ev := (hv.1.1 _ hr2.1).hasDeltaDerivAt.apply_sigma hρT
          rw [smul_eq_mul, hvσr] at ev
          have hpr := hp _ hρT
          have hpσ := hp _ hσbT
          have hd : T.deltaDeriv v (T.ρ B) < 0 := by nlinarith
          nlinarith
    · intro t ht htB hld hS
      rcases htB.lt_or_eq with htB' | rfl
      · by_cases hat : a ≤ t
        · have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, 0 < v s := (hcv t ht).eventually
            (lt_mem_nhds (hS hat htB'))
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
          obtain ⟨δ, hδ, hball⟩ := hev
          exact ⟨δ, hδ, fun s hs hts hst _ _ ↦
            hball (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith) hs⟩
        · exact ⟨1, one_pos, fun s _ _ hst has _ ↦ absurd (has.trans hst.le) hat⟩
      · -- `σ²(b)` is left-dense, so `σ(b) = σ²(b)` is right-dense
        have hσeq : T.σ (T.σ b) = T.σ b := by
          by_contra hne
          have hrs : T.IsRightScattered (T.σ b) :=
            ⟨hσbT, lt_of_le_of_ne (T.le_sigma _) (Ne.symm hne)⟩
          have := (T.isLeftScattered_sigma_of_isRightScattered hrs).2
          rw [hld.2.1] at this
          exact lt_irrefl _ this
        have hσσ : T.σ (T.σ b) = T.σ (T.σ (T.σ b)) := by rw [hσeq, hσeq]
        have hev := (hv.1.1 _ hb.2).hasDeltaDerivAt (1 / 2) (by norm_num)
        rw [hv1, ← hσeq, ← hσσ, eventually_nhdsWithin_iff,
          Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        refine ⟨δ, hδ, fun s hs hts hst _ _ ↦ ?_⟩
        have h1 := hball (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith) hs
        rw [smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < T.σ (T.σ b) - s)]
          at h1
        rw [← hBdef, hvB] at h1
        have := (abs_le.mp h1).2
        linarith
    · intro t ht htB hrd hnext hat _
      have := (T.isRightDense_iff_nhdsWithin_Ioi_neBot ht).mp hrd
      have hge : 0 ≤ v t := by
        refine ge_of_tendsto ((hcv t ht).tendsto.mono_left
          (nhdsWithin_mono t (inter_subset_left : (T : Set ℝ) ∩ Ioi t ⊆ T))) ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htB), self_mem_nhdsWithin]
          with s hs1 hs2
        exact (hnext s hs2.1 hs2.2 hs1.le (hat.trans (le_of_lt hs2.2)) hs1).le
      exact lt_of_le_of_ne hge fun h ↦ hnv t htB ⟨ht, hat, htB.le, Or.inl h.symm⟩
  exact ⟨u, v, hu, hv, hu0, hu1, hvB, hv1, fun t ht hat htB ↦ hupos t ht hat.le htB hat,
    fun t ht hat htB ↦ hvpos t ht htB.le hat htB⟩

/-- **Theorem 4.53** (first part). Let `p > 0`. If (4.1) is disconjugate on `[a, σ²(b)]`, then
(4.1) has a solution that is positive on `[a, σ²(b)]`. -/
theorem exists_pos_of_disconjugate {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (hdis : IsDisconjugateOn T p q a (T.σ (T.σ b))) :
    ∃ x, IsSolution T p q 0 x ∧ ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 < x t := by
  set B := T.σ (T.σ b) with hBdef
  have haB : a ≤ B := hab.trans ((T.le_sigma b).trans (T.le_sigma _))
  have hak : a ∈ T.kappa := mem_kappa_of_le ha hb.1 hab
  have h0 : T.IsRdContinuous (0 : ℝ → ℝ) := isRdContinuous_const T (0 : ℝ)
  rcases haB.lt_or_eq with haB' | haB'
  swap
  · obtain ⟨w, hw, hw0, -⟩ := exists_isSolution hyp h0 hak 1 0
    refine ⟨w, hw, fun t _ h1 h2 ↦ ?_⟩
    rw [le_antisymm (h2.trans haB'.symm.le) h1, hw0]
    exact one_pos
  obtain ⟨u, v, hu, hv, hu0, -, hvB, -, hupos, hvpos⟩ :=
    exists_pos_pair_of_disconjugate hyp hp ha hb hab hdis
  refine ⟨fun s ↦ 1 * u s + 1 * v s, hu.linear_comb hv 1 1, fun t ht h1 h2 ↦ ?_⟩
  simp only [one_mul]
  rcases h1.lt_or_eq with hat | rfl
  · rcases h2.lt_or_eq with htB | rfl
    · linarith [hupos t ht hat h2, hvpos t ht h1 htB]
    · rw [hvB]
      linarith [hupos _ ht hat le_rfl]
  · rw [hu0]
    linarith [hvpos _ ht le_rfl haB']

/-- **Theorem 4.53** (second part). Let `p > 0`. If (4.1) has a solution that is positive on
`[c, d]`, then (4.1) is disconjugate on `[c, d]`. -/
theorem disconjugate_of_pos {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hx : IsSolution T p q 0 x) {c d : ℝ} (hc : c ∈ T)
    (hpos : ∀ t ∈ T, c ≤ t → t ≤ d → 0 < x t) : IsDisconjugateOn T p q c d := by
  rintro v hv ⟨t₁, t₂, h12, g1, g2⟩
  exact disconjugate_of_pos_aux hyp hp hx v hv h12 g1 g2 le_rfl
    (fun h ↦ T.le_rho_of_lt hc h) (fun h ↦ T.le_rho_of_lt hc h) hpos

/-- **Theorem 4.53.** For `p > 0`, (4.1) is disconjugate on `[a, σ²(b)]` if and only if it has
a solution that is positive on `[a, σ²(b)]`. -/
theorem disconjugate_iff_exists_pos {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ kappa2 T) (hab : a ≤ b) :
    IsDisconjugateOn T p q a (T.σ (T.σ b)) ↔
      ∃ x, IsSolution T p q 0 x ∧ ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 < x t := by
  refine ⟨exists_pos_of_disconjugate hyp hp ha hb hab, ?_⟩
  rintro ⟨x, hx, hpos⟩
  exact disconjugate_of_pos hyp hp hx ha hpos

/-- **Theorem 4.55** (Picone's identity), pointwise form. If `z^Δ(t) = -q(t) - z²(t)/(p + μz)(t)`
with `p(t) + μ(t) z(t) > 0` and `u^Δ(t) = u'`, then
`(z u²)^Δ(t) = p (u')² - q (u^σ)² - (z u^σ - (p + μz) u')² / (p + μz)`. -/
theorem picone {p q z u : ℝ → ℝ} {t u' : ℝ} (ht : t ∈ T)
    (hz : T.HasDeltaDerivAt z (-q t - z t ^ 2 / (p t + T.μ t * z t)) t)
    (hpos : 0 < p t + T.μ t * z t) (hu : T.HasDeltaDerivAt u u' t) :
    T.HasDeltaDerivAt (fun s ↦ z s * u s ^ 2)
      (p t * u' ^ 2 - q t * u (T.σ t) ^ 2 -
        (z t * u (T.σ t) - (p t + T.μ t * z t) * u') ^ 2 / (p t + T.μ t * z t)) t := by
  have hP := hpos.ne'
  have e := hu.apply_sigma ht
  rw [smul_eq_mul] at e
  have h := hz.mul' (hu.mul hu ht) ht
  have hf : (fun s ↦ z s * (u s * u s)) = fun s ↦ z s * u s ^ 2 := by
    funext s
    ring
  rw [hf] at h
  convert h using 1
  rw [e]
  field_simp
  ring

open MeasureTheory in
/-- A point with `σ(e) = e` has `Δ`-measure `0`. -/
theorem deltaMeasure_singleton_eq_zero {e : ℝ} (he : T.σ e = e) : T.deltaMeasure {e} = 0 := by
  rw [deltaMeasure, FunLike.coe_add, Pi.add_apply, Measure.sum_apply _ (measurableSet_singleton e),
    Measure.restrict_apply (measurableSet_singleton e),
    measure_mono_null inter_subset_left (Real.volume_singleton), zero_add]
  refine tsum_eq_zero_iff.mpr fun u ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton e)]
  have hmem : (u : ℝ) ∉ ({e} : Set ℝ) := by
    intro h
    rw [mem_singleton_iff] at h
    have := u.2.lt_sigma
    rw [h, he] at this
    exact lt_irrefl _ this
  simp [hmem]

open MeasureTheory in
/-- Two functions agreeing on `T ∩ [a, b)` off a `Δ`-null set `S`: if the second is
rd-continuous, the first is integrable on `[a, b)` and the integrals agree. -/
theorem deltaIntegral_congr_Ico_ae {f g : ℝ → ℝ} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (hg : T.IsRdContinuous g) {S : Set ℝ} (hS : T.deltaMeasure S = 0)
    (h : ∀ t ∈ T, a ≤ t → t < b → t ∉ S → f t = g t) :
    MeasureTheory.IntegrableOn f (Ico a b) T.deltaMeasure ∧
      T.deltaIntegral f a b = T.deltaIntegral g a b := by
  have hae : ∀ᵐ t ∂T.deltaMeasure, t ∈ Ico a b → f t = g t := by
    filter_upwards [T.ae_mem_deltaMeasure, MeasureTheory.compl_mem_ae_iff.mpr hS]
      with t ht htS htI
    exact h t ht htI.1 htI.2 htS
  refine ⟨(hg.integrableOn_Ico ha hb).congr_fun_ae ?_, ?_⟩
  · exact ((MeasureTheory.ae_restrict_iff' measurableSet_Ico).mpr hae).mono
      fun t ht ↦ ht.symm
  · rw [T.deltaIntegral_of_le f hab, T.deltaIntegral_of_le g hab]
    exact MeasureTheory.setIntegral_congr_ae measurableSet_Ico hae

open MeasureTheory in
/-- Additivity over adjacent intervals for functions integrable on both pieces. -/
theorem deltaIntegral_add_adjacent_of_integrableOn {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) (h1 : MeasureTheory.IntegrableOn f (Ico a b) T.deltaMeasure)
    (h2 : MeasureTheory.IntegrableOn f (Ico b c) T.deltaMeasure) :
    MeasureTheory.IntegrableOn f (Ico a c) T.deltaMeasure ∧
      T.deltaIntegral f a b + T.deltaIntegral f b c = T.deltaIntegral f a c := by
  refine ⟨by simpa [Ico_union_Ico_eq_Ico hab hbc] using h1.union h2, ?_⟩
  rw [T.deltaIntegral_of_le f hab, T.deltaIntegral_of_le f hbc,
    T.deltaIntegral_of_le f (hab.trans hbc),
    ← MeasureTheory.setIntegral_union (Set.disjoint_left.mpr fun _ h h' ↦ not_lt.mpr h'.1 h.2 :
      Disjoint (Ico a b) (Ico b c)) measurableSet_Ico h1 h2,
    Ico_union_Ico_eq_Ico hab hbc]

open MeasureTheory in
/-- The `Δ`-measure of `{t | t = e ∧ μ(e) = 0}` is `0`. -/
theorem deltaMeasure_rd_point (e : ℝ) : T.deltaMeasure {t | t = e ∧ T.μ e = 0} = 0 := by
  by_cases hμ : T.μ e = 0
  · exact measure_mono_null (fun t ht ↦ ht.1)
      (deltaMeasure_singleton_eq_zero ((T.mu_eq_zero_iff e).mp hμ))
  · exact measure_mono_null (fun t ht ↦ (hμ ht.2).elim) MeasureTheory.measure_empty

/-- Points of `T` below an element of `T^κ` lie in `T^κ`. -/
theorem mem_kappa_of_le' {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T.kappa) (h : t ≤ s) :
    t ∈ T.kappa := by
  rcases h.lt_or_eq with h | rfl
  · exact T.mem_kappa_of_lt ht (T.kappa_subset hs) h
  · exact hs

/-- Every function is `Δ`-integrable on `[e, σ(e))`. -/
theorem integrableOn_Ico_sigma (F : ℝ → ℝ) {e : ℝ} (he : e ∈ T) :
    MeasureTheory.IntegrableOn F (Ico e (T.σ e)) T.deltaMeasure := by
  refine (deltaIntegral_congr_Ico_ae (f := F) he (T.sigma_mem he) (T.le_sigma e)
    (isRdContinuous_const T (F e)) MeasureTheory.measure_empty
    (fun t ht h1 h2 _ ↦ ?_)).1
  rcases h1.lt_or_eq with h1 | h1
  · exact absurd ht (T.not_mem_of_lt_of_lt_sigma h1 h2)
  · rw [h1]

/-- Theorem 4.56 for a cut-off function given through its values, allowing `σ(c) = d`. The value
of `u'` at `c` (resp. `d`) only matters when `μ(c) > 0` (resp. `μ(d) > 0`). -/
theorem quadFunctional_cutoff_aux {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q 0 x) {a b c d : ℝ} (ha : a ∈ T) (hb : b ∈ kappa2 T) (hc : c ∈ T)
    (hd : d ∈ T) (hac : a ≤ c) (hcd : T.σ c ≤ d) (hcd' : c < d) (hdb : d ≤ T.σ b)
    {u u' : ℝ → ℝ} (hu0 : ∀ t, t ≤ c → u t = 0) (hux : ∀ t, c < t → t ≤ d → u t = x t)
    (hu1 : ∀ t, d < t → u t = 0) (hu'0 : ∀ t, t < c → u' t = 0)
    (hu'c : T.μ c ≠ 0 → u' c = (u (T.σ c) - u c) / T.μ c)
    (hu'd : T.μ d ≠ 0 → u' d = (u (T.σ d) - u d) / T.μ d)
    (hu'x : ∀ t, c < t → t < d → u' t = T.deltaDeriv x t) (hu'1 : ∀ t, d < t → u' t = 0) :
    quadFunctional T p q a b u u' =
      (if T.μ c = 0 then -(p c * x c * T.deltaDeriv x c)
        else p c * x c * x (T.σ c) / T.μ c) +
      (if T.μ d = 0 then p d * x d * T.deltaDeriv x d
        else p d * x d * x (T.σ d) / T.μ d) := by
  classical
  have hσc : T.σ c ∈ T := T.sigma_mem hc
  have hσd : T.σ d ∈ T := T.sigma_mem hd
  have hσb : T.σ b ∈ T.kappa := hb.2
  have hσσb : T.σ (T.σ b) ∈ T := T.sigma_mem (T.kappa_subset hσb)
  have hdσσ : T.σ d ≤ T.σ (T.σ b) := T.sigma_mono (T.kappa_subset hσb) hdb
  have hdκ : d ∈ T.kappa := mem_kappa_of_le' hd hσb hdb
  have hκ2 : ∀ r ∈ T, r < d → r ∈ kappa2 T := by
    intro r hr hrd
    refine mem_kappa2_of_le hr hb ?_
    by_contra h
    rw [not_le] at h
    have := T.sigma_le_of_lt hr h
    linarith
  change T.deltaIntegral (fun t ↦ p t * u' t ^ 2 - q t * u (T.σ t) ^ 2) a (T.σ (T.σ b)) = _
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t ↦ p t * u' t ^ 2 - q t * u (T.σ t) ^ 2 := ⟨_, rfl⟩
  rw [← hF]
  -- `[a, c)`: the integrand vanishes
  obtain ⟨i1, e1⟩ := deltaIntegral_congr_Ico_ae (f := F) ha hc hac (isRdContinuous_const T 0)
    MeasureTheory.measure_empty (fun t _ _ h2 _ ↦ by
      rw [hF]
      beta_reduce
      rw [hu'0 t h2, hu0 _ (T.sigma_le_of_lt hc h2)]
      ring)
  rw [T.deltaIntegral_const ha hc, smul_zero] at e1
  -- `[σ(c), d)`: integration by parts
  have hQe := IsRdContinuous.of_continuousOn (continuousOn_extend_kappa hx.1.2)
  have hxσ := (IsRdContinuous.of_continuousOn hx.1.continuousOn).sigmaComp
  have hg3 : T.IsRdContinuous (fun t ↦
      (if t ∈ T.kappa then quasiDeriv T p x t else 0) *
        (if t ∈ T.kappa then quasiDeriv T p x t else 0) * (p t)⁻¹ -
        q t * (x (T.σ t) * x (T.σ t))) :=
    ((hQe.mul hQe).mul hyp.rdContinuous_inv_p).sub (hyp.rdContinuous_q.mul (hxσ.mul hxσ))
  obtain ⟨i3, e3⟩ := deltaIntegral_congr_Ico_ae (f := F) hσc hd hcd hg3
    (deltaMeasure_rd_point c) (fun t ht h1 h2 hS ↦ by
      have hct : c < t := lt_of_le_of_ne ((T.le_sigma c).trans h1) (fun h ↦ hS ⟨h.symm,
        (T.mu_eq_zero_iff c).mpr (le_antisymm (by rw [h] at h1 ⊢; exact h1) (T.le_sigma c))⟩)
      have htκ := hκ2 t ht h2
      have hp0 : p t * (p t)⁻¹ = 1 := mul_inv_cancel₀ (hyp.ne_zero t ht)
      rw [hF]
      beta_reduce
      rw [hu'x t hct h2, hux _ (hct.trans_le (T.le_sigma t)) (T.sigma_le_of_lt hd h2),
        ite_eq_left htκ.1]
      unfold quasiDeriv
      linear_combination (-(p t * T.deltaDeriv x t ^ 2)) * hp0)
  rw [deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico hg3 hσc hd hcd
    (F := fun t ↦ x t * quasiDeriv T p x t) (fun r hr _ h2 ↦ by
      have hr2 := hκ2 r hr h2
      have hL := hx.2 r hr2
      unfold L at hL
      simp only [Pi.zero_apply] at hL
      have hp0 : p r * (p r)⁻¹ = 1 := mul_inv_cancel₀ (hyp.ne_zero r hr)
      convert (hx.1.1 r hr2.1).hasDeltaDerivAt.mul (hx.1.3 r hr2).hasDeltaDerivAt hr using 1
      simp only [ite_eq_left hr2.1]
      rw [show T.deltaDeriv (quasiDeriv T p x) r = -(q r * x (T.σ r)) by linarith]
      unfold quasiDeriv
      linear_combination (p r * T.deltaDeriv x r ^ 2) * hp0)
    ((hx.1.continuousOn d hd).mul
      ((hx.1.2 d hdκ).mono_of_mem_nhdsWithin (eventually_mem_kappa hdκ)))] at e3
  -- `[σ(d), σ²(b))`: the integrand vanishes
  obtain ⟨i5, e5⟩ := deltaIntegral_congr_Ico_ae (f := F) hσd hσσb hdσσ
    (isRdContinuous_const T 0) (deltaMeasure_rd_point d) (fun t ht h1 _ hS ↦ by
      have hdt : d < t := lt_of_le_of_ne ((T.le_sigma d).trans h1) (fun h ↦ hS ⟨h.symm,
        (T.mu_eq_zero_iff d).mpr (le_antisymm (by rw [h] at h1 ⊢; exact h1) (T.le_sigma d))⟩)
      rw [hF]
      beta_reduce
      rw [hu'1 t hdt, hu1 _ (hdt.trans_le (T.le_sigma t))]
      ring)
  rw [T.deltaIntegral_const hσd hσσb, smul_zero] at e5
  -- assemble
  obtain ⟨i12, s1⟩ := deltaIntegral_add_adjacent_of_integrableOn hac (T.le_sigma c) i1
    (integrableOn_Ico_sigma F hc)
  obtain ⟨i123, s2⟩ := deltaIntegral_add_adjacent_of_integrableOn (hac.trans (T.le_sigma c))
    hcd i12 i3
  obtain ⟨i1234, s3⟩ := deltaIntegral_add_adjacent_of_integrableOn
    ((hac.trans (T.le_sigma c)).trans hcd) (T.le_sigma d) i123 (integrableOn_Ico_sigma F hd)
  obtain ⟨-, s4⟩ := deltaIntegral_add_adjacent_of_integrableOn
    (((hac.trans (T.le_sigma c)).trans hcd).trans (T.le_sigma d)) hdσσ i1234 i5
  rw [← s4, ← s3, ← s2, ← s1, e1, e3, e5, T.deltaIntegral_sigma F hc, T.deltaIntegral_sigma F hd,
    smul_eq_mul, smul_eq_mul]
  have hC : T.μ c * F c - x (T.σ c) * quasiDeriv T p x (T.σ c) =
      if T.μ c = 0 then -(p c * x c * T.deltaDeriv x c)
        else p c * x c * x (T.σ c) / T.μ c := by
    have hc2 : c ∈ kappa2 T := hκ2 c hc hcd'
    by_cases hμc : T.μ c = 0
    · rw [ite_eq_left hμc, hμc, zero_mul, (T.mu_eq_zero_iff c).mp hμc]
      unfold quasiDeriv
      ring
    · rw [ite_eq_right hμc]
      have hσc_gt : c < T.σ c := lt_of_le_of_ne (T.le_sigma c)
        (fun h ↦ hμc ((T.mu_eq_zero_iff c).mpr h.symm))
      have ex := (hx.1.1 c hc2.1).hasDeltaDerivAt.apply_sigma hc
      have eQ := (hx.1.3 c hc2).hasDeltaDerivAt.apply_sigma hc
      rw [smul_eq_mul] at ex eQ
      have hL := hx.2 c hc2
      unfold L at hL
      simp only [Pi.zero_apply] at hL
      rw [eQ, show T.deltaDeriv (quasiDeriv T p x) c = -(q c * x (T.σ c)) by linarith, hF]
      beta_reduce
      rw [hu'c hμc, hux _ hσc_gt hcd, hu0 c le_rfl]
      unfold quasiDeriv
      rw [ex]
      field_simp
      ring
  have hD : x d * quasiDeriv T p x d + T.μ d * F d =
      if T.μ d = 0 then p d * x d * T.deltaDeriv x d
        else p d * x d * x (T.σ d) / T.μ d := by
    by_cases hμd : T.μ d = 0
    · rw [ite_eq_left hμd, hμd, zero_mul, add_zero]
      unfold quasiDeriv
      ring
    · rw [ite_eq_right hμd]
      have hσd_gt : d < T.σ d := lt_of_le_of_ne (T.le_sigma d)
        (fun h ↦ hμd ((T.mu_eq_zero_iff d).mpr h.symm))
      have ex := (hx.1.1 d hdκ).hasDeltaDerivAt.apply_sigma hd
      rw [smul_eq_mul] at ex
      rw [hF]
      beta_reduce
      rw [hu'd hμd, hu1 _ hσd_gt, hux d hcd' le_rfl]
      unfold quasiDeriv
      rw [ex]
      field_simp
      ring
  rw [← hC, ← hD]
  ring

/-- **Theorem 4.56.** Let `x` solve (4.1), `a ≤ c ≤ σ(c) < d ≤ σ(b)`, and let `u = 0` on
`[a, c]`, `u = x` on `[σ(c), d]`, `u = 0` on `[σ(d), σ²(b)]`,
with `u^Δ` the forward difference quotient at `c` and `d`. Then
`ℱ(u) = C + D`, where `C = -p(c) x(c) x^Δ(c)` if `μ(c) = 0` and `C = p(c) x(c) x^σ(c) / μ(c)` if
`μ(c) > 0`, and `D = p(d) x(d) x^Δ(d)` if `μ(d) = 0` and `D = p(d) x(d) x^σ(d) / μ(d)` if
`μ(d) > 0`. -/
theorem quadFunctional_cutoff {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q 0 x) {a b c d : ℝ} (ha : a ∈ T) (hb : b ∈ kappa2 T) (hc : c ∈ T)
    (hd : d ∈ T) (hac : a ≤ c) (hcd : T.σ c < d) (hdb : d ≤ T.σ b) :
    let u : ℝ → ℝ := fun t ↦ if t ≤ c then 0 else if t ≤ d then x t else 0
    let u' : ℝ → ℝ := fun t ↦
      if t < c then 0
      else if t = c ∨ t = d then (u (T.σ t) - u t) / T.μ t
      else if t < d then T.deltaDeriv x t else 0
    quadFunctional T p q a b u u' =
      (if T.μ c = 0 then -(p c * x c * T.deltaDeriv x c)
        else p c * x c * x (T.σ c) / T.μ c) +
      (if T.μ d = 0 then p d * x d * T.deltaDeriv x d
        else p d * x d * x (T.σ d) / T.μ d) := by
  classical
  intro u u'
  have hcd' : c < d := (T.le_sigma c).trans_lt hcd
  -- values of `u` and `u'`
  have hu0 : ∀ t, t ≤ c → u t = 0 := fun t ht ↦ by
    change (if t ≤ c then (0 : ℝ) else if t ≤ d then x t else 0) = 0
    rw [ite_eq_left ht]
  have hux : ∀ t, c < t → t ≤ d → u t = x t := fun t h1 h2 ↦ by
    change (if t ≤ c then (0 : ℝ) else if t ≤ d then x t else 0) = x t
    rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2]
  have hu1 : ∀ t, d < t → u t = 0 := fun t h ↦ by
    change (if t ≤ c then (0 : ℝ) else if t ≤ d then x t else 0) = 0
    rw [ite_eq_right (not_le.mpr (hcd'.trans h)), ite_eq_right (not_le.mpr h)]
  have hu'0 : ∀ t, t < c → u' t = 0 := fun t ht ↦ by
    change (if t < c then (0 : ℝ) else if t = c ∨ t = d then (u (T.σ t) - u t) / T.μ t
      else if t < d then T.deltaDeriv x t else 0) = 0
    rw [ite_eq_left ht]
  have hu'c : u' c = (u (T.σ c) - u c) / T.μ c := by
    change (if c < c then (0 : ℝ) else if c = c ∨ c = d then (u (T.σ c) - u c) / T.μ c
      else if c < d then T.deltaDeriv x c else 0) = _
    rw [ite_eq_right (lt_irrefl c), ite_eq_left (Or.inl rfl)]
  have hu'd : u' d = (u (T.σ d) - u d) / T.μ d := by
    change (if d < c then (0 : ℝ) else if d = c ∨ d = d then (u (T.σ d) - u d) / T.μ d
      else if d < d then T.deltaDeriv x d else 0) = _
    rw [ite_eq_right (not_lt.mpr hcd'.le), ite_eq_left (Or.inr rfl)]
  have hu'x : ∀ t, c < t → t < d → u' t = T.deltaDeriv x t := fun t h1 h2 ↦ by
    change (if t < c then (0 : ℝ) else if t = c ∨ t = d then (u (T.σ t) - u t) / T.μ t
      else if t < d then T.deltaDeriv x t else 0) = _
    rw [ite_eq_right (not_lt.mpr h1.le), ite_eq_right (by rintro (h | h) <;> linarith),
      ite_eq_left h2]
  have hu'1 : ∀ t, d < t → u' t = 0 := fun t h ↦ by
    change (if t < c then (0 : ℝ) else if t = c ∨ t = d then (u (T.σ t) - u t) / T.μ t
      else if t < d then T.deltaDeriv x t else 0) = 0
    rw [ite_eq_right (not_lt.mpr (hcd'.trans h).le),
      ite_eq_right (by rintro (h' | h') <;> linarith), ite_eq_right (not_lt.mpr h.le)]
  exact quadFunctional_cutoff_aux hyp hx ha hb hc hd hac hcd.le hcd' hdb hu0 hux hu1 hu'0
    (fun _ ↦ hu'c) (fun _ ↦ hu'd) hu'x hu'1

open MeasureTheory in
/-- An rd-continuous function that vanishes `Δ`-almost everywhere on `[s, e)` vanishes at every
point of `T ∩ [s, e)`. -/
theorem eq_zero_of_ae_eq_zero {g : ℝ → ℝ} (hg : T.IsRdContinuous g) {s e : ℝ} (he : e ∈ T)
    (h0 : ∀ᵐ t ∂(T.deltaMeasure.restrict (Ico s e)), g t = 0) {t : ℝ} (ht : t ∈ T)
    (hst : s ≤ t) (hte : t < e) : g t = 0 := by
  by_contra hne
  obtain ⟨t', ht', htt', ht'e, hne'⟩ : ∃ t' ∈ T, t < t' ∧ t' ≤ e ∧
      ∀ r ∈ T, t ≤ r → r < t' → g r ≠ 0 := by
    rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
    · have hev : ∀ᶠ r in 𝓝[(T : Set ℝ)] t, g r ≠ 0 :=
        (hg.continuousWithinAt_of_sigma_eq t ht hσ).eventually_ne hne
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
      have hrd : T.IsRightDense t := ⟨ht, hσ, e, he, hte⟩
      have := (T.isRightDense_iff_nhdsWithin_Ioi_neBot ht).mp hrd
      have hev2 : ∀ᶠ r in 𝓝[(T : Set ℝ) ∩ Ioi t] t, r < min (t + ε) e :=
        nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by linarith) hte))
      have hm : ∀ᶠ r in 𝓝[(T : Set ℝ) ∩ Ioi t] t, r ∈ (T : Set ℝ) ∩ Ioi t :=
        self_mem_nhdsWithin
      obtain ⟨t', h1, ht'T, ht'⟩ := (hev2.and hm).exists
      rw [Set.mem_Ioi] at ht'
      have h3 := h1.trans_le (min_le_left _ _)
      refine ⟨t', ht'T, ht', (h1.trans_le (min_le_right _ _)).le,
        fun r hr htr hrt' ↦ hball ⟨?_, hr⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    · refine ⟨T.σ t, T.sigma_mem ht, hrs.lt_sigma, T.sigma_le_of_lt he hte,
        fun r hr htr hrt ↦ ?_⟩
      rcases htr.lt_or_eq with h | h
      · exact absurd hr (T.not_mem_of_lt_of_lt_sigma h hrt)
      · rw [← h]
        exact hne
  have hpos : 0 < T.deltaMeasure (Ico t t') := by
    rw [T.deltaMeasure_Ico ht ht']
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have h1 : ∀ᵐ r ∂T.deltaMeasure, r ∈ Ico s e → g r = 0 :=
    (ae_restrict_iff' measurableSet_Ico).mp h0
  refine hpos.ne' (measure_mono_null (fun r hr ↦ ?_) (ae_iff.mp (h1.and T.ae_mem_deltaMeasure)))
  rintro ⟨h3, h4⟩
  exact hne' r h4 hr.1 hr.2 (h3 ⟨hst.trans hr.1, hr.2.trans_le ht'e⟩)

set_option maxHeartbeats 800000 in
-- the proof handles every piece of the partition and the clipped solution in one declaration
open MeasureTheory in
/-- The first half of Theorem 4.57: if (4.1) has a solution that is positive on `[a, σ²(b)]`
and `p > 0`, then `ℱ` is positive definite on `𝒜` (by Picone's identity). -/
theorem posDefOn_of_pos_solution {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hx : IsSolution T p q 0 x) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (hpos : ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 < x t) : IsPosDefOn T p q a b := by
  classical
  rintro u u' ⟨⟨n, τ, v, v', hτ0, hτn, hτT, hτmono, hpc⟩, hua, huB⟩
  have hbT : b ∈ T := T.kappa_subset hb.1
  have hσbκ : T.σ b ∈ T.kappa := hb.2
  have hσbT : T.σ b ∈ T := T.kappa_subset hσbκ
  have hBT : T.σ (T.σ b) ∈ T := T.sigma_mem hσbT
  have hσbB : T.σ b ≤ T.σ (T.σ b) := T.le_sigma _
  have haσb : a ≤ T.σ b := hab.trans (T.le_sigma b)
  have haB : a ≤ T.σ (T.σ b) := haσb.trans hσbB
  have hκ2' : ∀ r ∈ T, r < T.σ b → r ∈ kappa2 T := by
    intro r hr hrb
    refine mem_kappa2_of_le hr hb ?_
    by_contra h
    rw [not_le] at h
    have := T.sigma_le_of_lt hr h
    linarith
  have hκ' : ∀ r ∈ T, r ≤ T.σ b → r ∈ T.kappa := fun r hr h ↦ mem_kappa_of_le' hr hσbκ h
  have hxpos' : ∀ r ∈ T, a ≤ r → r ≤ T.σ b → 0 < x r ∧ 0 < x (T.σ r) := fun r hr h1 h2 ↦
    ⟨hpos r hr h1 (h2.trans hσbB), hpos _ (T.sigma_mem hr) (h1.trans (T.le_sigma r))
      (T.sigma_mono hσbT h2)⟩
  have hxσ_eq : ∀ r ∈ T.kappa, x (T.σ r) = x r + T.μ r * T.deltaDeriv x r := fun r hr ↦ by
    have := (hx.1.1 r hr).hasDeltaDerivAt.apply_sigma (T.kappa_subset hr)
    rwa [smul_eq_mul] at this
  have hpz : ∀ r ∈ T.kappa, x r ≠ 0 →
      p r + T.μ r * riccatiSubst T p x r = p r * x (T.σ r) / x r := fun r hr hx0 ↦ by
    unfold riccatiSubst quasiDeriv
    rw [hxσ_eq r hr]
    field_simp
  -- the clipped solution, positive and continuous on `T`
  obtain ⟨xt, hxt⟩ : ∃ xt : ℝ → ℝ, xt = fun t ↦ x (max a (min t (T.σ (T.σ b)))) := ⟨_, rfl⟩
  have hclipT : ∀ t ∈ T, max a (min t (T.σ (T.σ b))) ∈ T := by
    intro t ht
    rcases max_choice a (min t (T.σ (T.σ b))) with h | h <;> rw [h]
    · exact ha
    · rcases min_choice t (T.σ (T.σ b)) with h' | h' <;> rw [h']
      · exact ht
      · exact hBT
  have hxtpos : ∀ t ∈ T, 0 < xt t := fun t ht ↦ by
    rw [hxt]
    exact hpos _ (hclipT t ht) (le_max_left _ _) (max_le haB (min_le_right _ _))
  have hxtcont : ContinuousOn xt (T : Set ℝ) := by
    rw [hxt]
    exact hx.1.continuousOn.comp (by fun_prop) (fun t ht ↦ hclipT t ht)
  have hxt_eq : ∀ t, a ≤ t → t ≤ T.σ (T.σ b) → xt t = x t := fun t h1 h2 ↦ by
    simp only [hxt]
    rw [min_eq_left h2, max_eq_right h1]
  have hQe := IsRdContinuous.of_continuousOn (continuousOn_extend_kappa hx.1.2)
  have hxti : T.IsRdContinuous (fun t ↦ (xt t)⁻¹) :=
    .of_continuousOn (hxtcont.inv₀ (fun t ht ↦ (hxtpos t ht).ne'))
  have hxtσ := (IsRdContinuous.of_continuousOn hxtcont).sigmaComp
  have hxtiσ := hxti.sigmaComp
  have hvc : ∀ i < n, ContinuousOn (v i) (T : Set ℝ) := fun i hi ↦
    T.continuousOn_of_hasDeltaDerivAt (hpc i hi).2.1
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun t ↦ p t * u' t ^ 2 - q t * u (T.σ t) ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t ↦ (quasiDeriv T p x t * u (T.σ t) -
      p t * x (T.σ t) * u' t) ^ 2 / (x t * p t * x (T.σ t)) := ⟨_, rfl⟩
  -- one piece of the partition
  have hpiece : ∀ i < n, ∀ s e, s ∈ T → e ∈ T → τ i ≤ s → s ≤ e → e ≤ τ (i + 1) →
      e ≤ T.σ b → a ≤ s →
      IntegrableOn F (Ico s e) T.deltaMeasure ∧ IntegrableOn G (Ico s e) T.deltaMeasure ∧
      T.deltaIntegral F s e = riccatiSubst T p x e * u e ^ 2 -
        riccatiSubst T p x s * u s ^ 2 + T.deltaIntegral G s e ∧
      ((∀ᵐ t ∂(T.deltaMeasure.restrict (Ico s e)), G t = 0) →
        ∀ t ∈ T, s ≤ t → t ≤ e → u t / x t = u s / x s) := by
    intro i hi s e hs he his hse hei heb has
    obtain ⟨hv'rd, hvd, huv, hu'v⟩ := hpc i hi
    have hτ1 : τ (i + 1) ∈ T := hτT (i + 1) hi
    have hvσ := (IsRdContinuous.of_continuousOn (hvc i hi)).sigmaComp
    obtain ⟨Ft, hFt⟩ : ∃ Ft : ℝ → ℝ,
        Ft = fun t ↦ p t * (v' i t * v' i t) - q t * (v i (T.σ t) * v i (T.σ t)) := ⟨_, rfl⟩
    obtain ⟨Gt, hGt⟩ : ∃ Gt : ℝ → ℝ, Gt = fun t ↦
        ((if t ∈ T.kappa then quasiDeriv T p x t else 0) * v i (T.σ t) -
          p t * xt (T.σ t) * v' i t) *
        ((if t ∈ T.kappa then quasiDeriv T p x t else 0) * v i (T.σ t) -
          p t * xt (T.σ t) * v' i t) * (xt t)⁻¹ * (p t)⁻¹ * (xt (T.σ t))⁻¹ := ⟨_, rfl⟩
    have hFtr : T.IsRdContinuous Ft := by
      rw [hFt]
      exact (hyp.rdContinuous_p.mul (hv'rd.mul hv'rd)).sub
        (hyp.rdContinuous_q.mul (hvσ.mul hvσ))
    have hA : T.IsRdContinuous (fun t ↦
        (if t ∈ T.kappa then quasiDeriv T p x t else 0) * v i (T.σ t) -
          p t * xt (T.σ t) * v' i t) :=
      (hQe.mul hvσ).sub ((hyp.rdContinuous_p.mul hxtσ).mul hv'rd)
    have hGtr : T.IsRdContinuous Gt := by
      rw [hGt]
      exact (((hA.mul hA).mul hxti).mul hyp.rdContinuous_inv_p).mul hxtiσ
    -- facts at points of `[s, e)`
    have hpt : ∀ t ∈ T, s ≤ t → t < e → t ∈ kappa2 T ∧ u' t = v' i t ∧
        u (T.σ t) = v i (T.σ t) ∧ xt t = x t ∧ xt (T.σ t) = x (T.σ t) ∧
        0 < x t ∧ 0 < x (T.σ t) := by
      intro t ht h1 h2
      have hσt : T.σ t ≤ e := T.sigma_le_of_lt he h2
      have hp' := hxpos' t ht (has.trans h1) (h2.le.trans heb)
      exact ⟨hκ2' t ht (h2.trans_le heb), hu'v t ht (his.trans h1) (h2.trans_le hei),
        huv _ (T.sigma_mem ht) ((his.trans h1).trans (T.le_sigma t)) (hσt.trans hei),
        hxt_eq t (has.trans h1) ((h2.le.trans heb).trans hσbB),
        hxt_eq _ ((has.trans h1).trans (T.le_sigma t)) (hσt.trans (heb.trans hσbB)), hp'⟩
    have hGcongr : ∀ t ∈ T, s ≤ t → t < e → G t = Gt t := by
      intro t ht h1 h2
      obtain ⟨ht2, e1, e2, e3, e4, -, -⟩ := hpt t ht h1 h2
      rw [hG, hGt]
      beta_reduce
      rw [ite_eq_left ht2.1, e1, e2, e3, e4]
      ring
    obtain ⟨iF, eF⟩ := deltaIntegral_congr_Ico_ae (f := F) hs he hse hFtr measure_empty
      (fun t ht h1 h2 _ ↦ by
        obtain ⟨-, e1, e2, -⟩ := hpt t ht h1 h2
        rw [hF, hFt]
        beta_reduce
        rw [e1, e2]
        ring)
    obtain ⟨iG, eG⟩ := deltaIntegral_congr_Ico_ae (f := G) hs he hse hGtr measure_empty
      (fun t ht h1 h2 _ ↦ hGcongr t ht h1 h2)
    have hFTC := deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico (hFtr.sub hGtr) hs he hse
      (F := fun t ↦ riccatiSubst T p x t * v i t ^ 2) (fun r hr h1 h2 ↦ by
        obtain ⟨hr2, -, -, e3, e4, hxr, hxσr⟩ := hpt r hr h1 h2
        have hz := hasDeltaDerivAt_riccatiSubst_of_isSolution hyp hx hr2 hxr.ne' hxσr.ne'
        have hpz' := hpz r hr2.1 hxr.ne'
        have hP := hp r hr
        convert picone hr hz (by rw [hpz']; exact div_pos (mul_pos hP hxσr) hxr) (hvd r hr2.1)
          using 1
        rw [hFt, hGt]
        beta_reduce
        rw [ite_eq_left hr2.1, e3, e4, hpz']
        unfold riccatiSubst
        field_simp)
      ((((hx.1.2 e (hκ' e he heb)).mono_of_mem_nhdsWithin
        (eventually_mem_kappa (hκ' e he heb))).div (hx.1.continuousOn e he)
        (hxpos' e he (has.trans hse) heb).1.ne').mul (((hvc i hi) e he).pow 2))
    rw [T.deltaIntegral_sub hFtr hGtr hs he] at hFTC
    have hve : v i e = u e := (huv e he (his.trans hse) hei).symm
    have hvs : v i s = u s := (huv s hs his (hse.trans hei)).symm
    refine ⟨iF, iG, ?_, ?_⟩
    · rw [eF, eG, ← hve, ← hvs]
      linarith
    · intro hG0 t ht hst hte
      have hGt0 : ∀ᵐ r ∂(T.deltaMeasure.restrict (Ico s e)), Gt r = 0 := by
        filter_upwards [hG0, ae_restrict_of_ae T.ae_mem_deltaMeasure,
          ae_restrict_mem measurableSet_Ico] with r h0 hrT hrI
        rw [← hGcongr r hrT hrI.1 hrI.2]
        exact h0
      have hd : ∀ r ∈ T, s ≤ r → r < t → T.HasDeltaDerivAt (fun r ↦ v i r / x r) 0 r := by
        intro r hr h1 h2
        have h2' := h2.trans_le hte
        obtain ⟨hr2, -, -, e3, e4, hxr, hxσr⟩ := hpt r hr h1 h2'
        have h0 := eq_zero_of_ae_eq_zero hGtr he hGt0 hr h1 h2'
        rw [hGt] at h0
        beta_reduce at h0
        rw [ite_eq_left hr2.1, e3, e4] at h0
        have hAr := mul_self_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
          ((mul_eq_zero.mp h0).resolve_right (inv_ne_zero hxσr.ne'))).resolve_right
          (inv_ne_zero (hp r hr).ne'))).resolve_right (inv_ne_zero hxr.ne'))
        have ev := (hvd r hr2.1).apply_sigma hr
        rw [smul_eq_mul] at ev
        rw [ev, hxσ_eq r hr2.1] at hAr
        unfold quasiDeriv at hAr
        have hnum : p r * (v' i r * x r - v i r * T.deltaDeriv x r) = 0 := by
          linear_combination (-1 : ℝ) * hAr
        have hnum' := (mul_eq_zero.mp hnum).resolve_left (hp r hr).ne'
        convert (hvd r hr2.1).div (hx.1.1 r hr2.1).hasDeltaDerivAt hr hxr.ne' hxσr.ne' using 1
        rw [hnum', zero_div]
      have htκ := hκ' t ht (hte.trans heb)
      have hxt0 := (hxpos' t ht (has.trans hst) (hte.trans heb)).1
      have h := eq_of_hasDeltaDerivAt_zero_Ico hs ht hst hd
        (((hvc i hi) t ht).div (hx.1.continuousOn t ht) hxt0.ne')
      beta_reduce at h
      rw [huv t ht (his.trans hst) (hte.trans hei), ← hvs]
      exact h
  -- the partition clipped at `σ(b)`
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun k ↦ min (τ k) (T.σ b) := ⟨_, rfl⟩
  have hτa : ∀ k ≤ n, a ≤ τ k := by
    intro k hk
    induction k with
    | zero => rw [hτ0]
    | succ k ih => exact (ih (by omega)).trans (hτmono k (by omega))
  have he_mem : ∀ k ≤ n, e k ∈ T := fun k hk ↦ by
    simp only [he]
    rcases min_choice (τ k) (T.σ b) with h | h <;> rw [h]
    · exact hτT k hk
    · exact hσbT
  have hae : ∀ k ≤ n, a ≤ e k := fun k hk ↦ by
    simp only [he]
    exact le_min (hτa k hk) haσb
  have he0 : e 0 = a := by simp only [he]; rw [hτ0, min_eq_left haσb]
  have hen : e n = T.σ b := by simp only [he]; rw [hτn, min_eq_right hσbB]
  have he_mono : ∀ k < n, e k ≤ e (k + 1) := fun k hk ↦ by
    simp only [he]
    exact min_le_min (hτmono k hk) le_rfl
  have he_le : ∀ k, e k ≤ τ k ∧ e k ≤ T.σ b := fun k ↦ by
    simp only [he]
    exact ⟨min_le_left _ _, min_le_right _ _⟩
  have he_case : ∀ k < n, (τ k ≤ T.σ b ∧ e k = τ k) ∨ (e k = T.σ b ∧ e (k + 1) = T.σ b) := by
    intro k hk
    by_cases h : τ k ≤ T.σ b
    · exact Or.inl ⟨h, by simp only [he]; rw [min_eq_left h]⟩
    · rw [not_le] at h
      exact Or.inr ⟨by simp only [he]; rw [min_eq_right h.le],
        by simp only [he]; rw [min_eq_right (h.le.trans (hτmono k hk))]⟩
  have hind : ∀ k ≤ n, IntegrableOn F (Ico a (e k)) T.deltaMeasure ∧
      IntegrableOn G (Ico a (e k)) T.deltaMeasure ∧
      T.deltaIntegral F a (e k) = riccatiSubst T p x (e k) * u (e k) ^ 2 +
        T.deltaIntegral G a (e k) := by
    intro k hk
    induction k with
    | zero =>
      rw [he0, Ico_self, hua]
      simp
    | succ k ih =>
      obtain ⟨iF, iG, eq⟩ := ih (by omega)
      have hkn : k < n := by omega
      rcases he_case k hkn with ⟨hτk, hek⟩ | ⟨h1, h2⟩
      · obtain ⟨jF, jG, jeq, -⟩ := hpiece k hkn (e k) (e (k + 1)) (he_mem k hkn.le)
          (he_mem (k + 1) hk) hek.ge (he_mono k hkn) (he_le _).1 (he_le _).2 (hae k hkn.le)
        obtain ⟨iF', sF⟩ := deltaIntegral_add_adjacent_of_integrableOn (hae k hkn.le)
          (he_mono k hkn) iF jF
        obtain ⟨iG', sG⟩ := deltaIntegral_add_adjacent_of_integrableOn (hae k hkn.le)
          (he_mono k hkn) iG jG
        refine ⟨iF', iG', ?_⟩
        rw [← sF, ← sG, eq, jeq]
        ring
      · rw [h2, ← h1]
        exact ⟨iF, iG, eq⟩
  have hzero : (∀ᵐ t ∂(T.deltaMeasure.restrict (Ico a (T.σ b))), G t = 0) →
      ∀ k ≤ n, ∀ t ∈ T, a ≤ t → t ≤ e k → u t = 0 := by
    intro hG0 k hk
    induction k with
    | zero =>
      intro t ht h1 h2
      rw [he0] at h2
      rw [le_antisymm h2 h1]
      exact hua
    | succ k ih =>
      intro t ht h1 h2
      have hkn : k < n := by omega
      by_cases hte : t ≤ e k
      · exact ih (by omega) t ht h1 hte
      · rw [not_le] at hte
        rcases he_case k hkn with ⟨hτk, hek⟩ | ⟨h3, h4⟩
        · have hsub := (hpiece k hkn (e k) (e (k + 1)) (he_mem k hkn.le) (he_mem (k + 1) hk)
            hek.ge (he_mono k hkn) (he_le _).1 (he_le _).2 (hae k hkn.le)).2.2.2
            (ae_restrict_of_ae_restrict_of_subset
              (Ico_subset_Ico (hae k hkn.le) (he_le _).2) hG0) t ht hte.le h2
          rw [ih (by omega) (e k) (he_mem k hkn.le) (hae k hkn.le) le_rfl, zero_div] at hsub
          exact (div_eq_zero_iff.mp hsub).resolve_right
            (hxpos' t ht h1 (h2.trans (he_le _).2)).1.ne'
        · rw [h4, ← h3] at h2
          exact absurd h2 (not_le.mpr hte)
  -- assemble
  obtain ⟨iFn, iGn, eqn⟩ := hind n le_rfl
  rw [hen] at iFn iGn eqn
  obtain ⟨-, hsplit⟩ := deltaIntegral_add_adjacent_of_integrableOn haσb hσbB iFn
    (integrableOn_Ico_sigma F hσbT)
  rw [T.deltaIntegral_sigma F hσbT, smul_eq_mul] at hsplit
  have hGnn : ∀ t ∈ T, a ≤ t → t < T.σ b → 0 ≤ G t := by
    intro t ht h1 h2
    obtain ⟨hx1, hx2⟩ := hxpos' t ht h1 h2.le
    rw [hG]
    exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos hx1 (hp t ht)) hx2).le
  have hGae : 0 ≤ᵐ[T.deltaMeasure.restrict (Ico a (T.σ b))] G := by
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure,
      ae_restrict_mem measurableSet_Ico] with t htT htI
    exact hGnn t htT htI.1 htI.2
  have hGint : 0 ≤ T.deltaIntegral G a (T.σ b) := by
    rw [T.deltaIntegral_of_le G haσb]
    exact setIntegral_nonneg_of_ae_restrict hGae
  have hK : 0 ≤ riccatiSubst T p x (T.σ b) * u (T.σ b) ^ 2 + T.μ (T.σ b) * F (T.σ b) := by
    by_cases hμ : T.μ (T.σ b) = 0
    · rw [(T.mu_eq_zero_iff _).mp hμ] at huB
      rw [huB, hμ]
      simp
    · have hlt : T.σ b < T.σ (T.σ b) := lt_of_le_of_ne hσbB
        (fun h ↦ hμ ((T.mu_eq_zero_iff _).mpr h.symm))
      have hex : ∃ k, T.σ b < τ k := ⟨n, by rw [hτn]; exact hlt⟩
      have hk₀ := Nat.find_spec hex
      have hk₀n : Nat.find hex ≤ n := Nat.find_min' hex (by rw [hτn]; exact hlt)
      have hk₀0 : Nat.find hex ≠ 0 := by
        intro h
        rw [h, hτ0] at hk₀
        linarith
      obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := Nat.exists_eq_succ_of_ne_zero hk₀0
      have hτi : τ i ≤ T.σ b := not_lt.mp (Nat.find_min hex (by omega))
      rw [hi] at hk₀
      obtain ⟨-, hvd, huv, hu'v⟩ := hpc i (by omega)
      have ev := (hvd _ hσbκ).apply_sigma hσbT
      rw [smul_eq_mul, ← hu'v _ hσbT hτi hk₀,
        ← huv _ hσbT hτi hk₀.le, ← huv _ hBT (hτi.trans hσbB)
          (T.sigma_le_of_lt (hτT (i + 1) (by omega)) hk₀), huB] at ev
      have hμpos : 0 < T.μ (T.σ b) := lt_of_le_of_ne (T.mu_nonneg _) (Ne.symm hμ)
      have hX := (hxpos' _ hσbT haσb le_rfl)
      have hpz' := hpz _ hσbκ hX.1.ne'
      have hP := hp _ hσbT
      have hu'eq : u' (T.σ b) = -u (T.σ b) / T.μ (T.σ b) := by
        field_simp
        linarith
      have : riccatiSubst T p x (T.σ b) * u (T.σ b) ^ 2 + T.μ (T.σ b) * F (T.σ b) =
          u (T.σ b) ^ 2 * (p (T.σ b) + T.μ (T.σ b) * riccatiSubst T p x (T.σ b)) /
            T.μ (T.σ b) := by
        rw [hF]
        beta_reduce
        rw [huB, hu'eq]
        field_simp
        ring
      rw [this, hpz']
      exact div_nonneg (mul_nonneg (sq_nonneg _) (div_pos (mul_pos hP hX.2) hX.1).le) hμpos.le
  have hFeq : quadFunctional T p q a b u u' =
      riccatiSubst T p x (T.σ b) * u (T.σ b) ^ 2 + T.μ (T.σ b) * F (T.σ b) +
        T.deltaIntegral G a (T.σ b) := by
    rw [show quadFunctional T p q a b u u' = T.deltaIntegral F a (T.σ (T.σ b)) by
      rw [hF]; rfl, ← hsplit, eqn]
    ring
  refine ⟨by rw [hFeq]; linarith, fun h0 t ht h1 h2 ↦ ?_⟩
  have hG0 : T.deltaIntegral G a (T.σ b) = 0 := by linarith
  rw [T.deltaIntegral_of_le G haσb, setIntegral_eq_zero_iff_of_nonneg_ae hGae iGn] at hG0
  by_cases htb : t ≤ T.σ b
  · exact hzero (hG0.mono fun r hr ↦ hr) n le_rfl t ht h1 (by rw [hen]; exact htb)
  · rw [not_le] at htb
    rw [le_antisymm h2 (T.sigma_le_of_lt ht htb)]
    exact huB

/-- A function vanishing on `T ∩ [c, d]` has `Δ`-derivative `0` at `c` if `σ(c) = c`. -/
theorem eq_zero_of_hasDeltaDerivAt_of_eq_zero {f : ℝ → ℝ} {c d f' : ℝ} (hc : c ∈ T) (hd : d ∈ T)
    (hcd : c < d) (hσ : T.σ c = c) (hf : T.HasDeltaDerivAt f f' c)
    (h0 : ∀ t ∈ T, c ≤ t → t ≤ d → f t = 0) : f' = 0 := by
  have hrd : T.IsRightDense c := ⟨hc, hσ, d, hd, hcd⟩
  have := (T.isRightDense_iff_nhdsWithin_Ioi_neBot hc).mp hrd
  by_contra hne
  have hpos : 0 < |f'| := abs_pos.mpr hne
  have hev := hf (|f'| / 2) (by linarith)
  rw [hσ] at hev
  have hev' : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi c] c,
      ‖f c - f s - (c - s) • f'‖ ≤ |f'| / 2 * |c - s| :=
    nhdsWithin_mono c inter_subset_left hev
  have hb' : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi c] c, s < d :=
    nhdsWithin_le_nhds (Iio_mem_nhds hcd)
  have hm : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Ioi c] c, s ∈ (T : Set ℝ) ∩ Ioi c :=
    self_mem_nhdsWithin
  obtain ⟨s, h1, h2, hsT, hcs⟩ := (hev'.and (hb'.and hm)).exists
  rw [Set.mem_Ioi] at hcs
  rw [h0 c hc le_rfl hcd.le, h0 s hsT hcs.le h2.le, smul_eq_mul, Real.norm_eq_abs, sub_zero,
    zero_sub, abs_neg, abs_mul] at h1
  have hcs' : 0 < |c - s| := abs_pos.mpr (by linarith)
  have := le_of_mul_le_mul_left (by linarith : |c - s| * |f'| ≤ |c - s| * (|f'| / 2)) hcs'
  linarith

/-- The second half of Theorem 4.57: if `ℱ` is positive definite on `𝒜`, then (4.1) is
disconjugate on `[a, σ²(b)]` (via Theorem 4.56; this half does not need `p > 0`). -/
theorem disconjugate_of_posDefOn {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ kappa2 T)
    (hpd : IsPosDefOn T p q a b) : IsDisconjugateOn T p q a (T.σ (T.σ b)) := by
  classical
  rintro x hx ⟨t₁, t₂, h12, g1, g2⟩
  have hσbκ : T.σ b ∈ T.kappa := hb.2
  have hσbT : T.σ b ∈ T := T.kappa_subset hσbκ
  have hBT : T.σ (T.σ b) ∈ T := T.sigma_mem hσbT
  have hσbB : T.σ b ≤ T.σ (T.σ b) := T.le_sigma _
  have hmu : ∀ t, T.μ t = T.σ t - t := fun _ ↦ rfl
  -- a solution with `x(c) = x^Δ(c) = 0` is trivial
  have htriv : ∀ c ∈ T.kappa, x c = 0 → T.deltaDeriv x c = 0 → ∀ t ∈ T, x t = 0 := by
    intro c hcκ h0 h1 t ht
    have := hx.eq_of_initial hyp (hx.linear_comb hx 0 0) hcκ (by simp [h0]) (by
      rw [(hasDeltaDerivAt_linear_comb (hx.1.1 c hcκ) (hx.1.1 c hcκ) 0 0).deltaDeriv_eq hcκ, h1]
      ring) t ht
    simpa using this
  -- the core argument, with `c` and `d` as in the proof of the book
  have hcore : ∀ c d, c ∈ T → d ∈ T → a ≤ c → T.σ c ≤ d → c < d → d ≤ T.σ b →
      (T.μ c = 0 → x c = 0) → p c * x c * x (T.σ c) ≤ 0 → (x c = 0 ∨ x (T.σ c) ≠ 0) →
      (T.μ d = 0 → x d = 0) → p d * x d * x (T.σ d) ≤ 0 → ∀ t ∈ T, x t = 0 := by
    intro c d hc hd hac hcd hcd' hdb hc1 hc2 hc3 hd1 hd2
    have hcκ : c ∈ T.kappa := T.mem_kappa_of_lt hc hd hcd'
    have hdκ : d ∈ T.kappa := mem_kappa_of_le' hd hσbκ hdb
    obtain ⟨U, hU⟩ : ∃ U : ℝ → ℝ,
        U = fun t ↦ if t ≤ c then 0 else if t ≤ d then x t else 0 := ⟨_, rfl⟩
    obtain ⟨U', hU'⟩ : ∃ U' : ℝ → ℝ, U' = fun t ↦
        if t < c then 0
        else if t = c then (if T.μ c = 0 then T.deltaDeriv x c else (U (T.σ c) - U c) / T.μ c)
        else if t = d then (U (T.σ d) - U d) / T.μ d
        else if t < d then T.deltaDeriv x t else 0 := ⟨_, rfl⟩
    have hu0 : ∀ t, t ≤ c → U t = 0 := fun t ht ↦ by
      rw [hU]
      beta_reduce
      rw [ite_eq_left ht]
    have hux : ∀ t, c < t → t ≤ d → U t = x t := fun t h1 h2 ↦ by
      rw [hU]
      beta_reduce
      rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2]
    have hu1 : ∀ t, d < t → U t = 0 := fun t h ↦ by
      rw [hU]
      beta_reduce
      rw [ite_eq_right (not_le.mpr (hcd'.trans h)), ite_eq_right (not_le.mpr h)]
    have hu'0 : ∀ t, t < c → U' t = 0 := fun t ht ↦ by
      rw [hU']
      beta_reduce
      rw [ite_eq_left ht]
    have hu'c : T.μ c ≠ 0 → U' c = (U (T.σ c) - U c) / T.μ c := fun h ↦ by
      rw [hU']
      beta_reduce
      rw [ite_eq_right (lt_irrefl c), ite_eq_left rfl, ite_eq_right h]
    have hu'c0 : T.μ c = 0 → U' c = T.deltaDeriv x c := fun h ↦ by
      rw [hU']
      beta_reduce
      rw [ite_eq_right (lt_irrefl c), ite_eq_left rfl, ite_eq_left h]
    have hu'd : U' d = (U (T.σ d) - U d) / T.μ d := by
      rw [hU']
      beta_reduce
      rw [ite_eq_right (not_lt.mpr hcd'.le), ite_eq_right hcd'.ne', ite_eq_left rfl]
    have hu'x : ∀ t, c < t → t < d → U' t = T.deltaDeriv x t := fun t h1 h2 ↦ by
      rw [hU']
      beta_reduce
      rw [ite_eq_right (not_lt.mpr h1.le), ite_eq_right h1.ne', ite_eq_right h2.ne,
        ite_eq_left h2]
    have hu'1 : ∀ t, d < t → U' t = 0 := fun t h ↦ by
      rw [hU']
      beta_reduce
      rw [ite_eq_right (not_lt.mpr (hcd'.trans h).le), ite_eq_right (hcd'.trans h).ne',
        ite_eq_right h.ne', ite_eq_right (not_lt.mpr h.le)]
    have hval := quadFunctional_cutoff_aux hyp hx ha hb hc hd hac hcd hcd' hdb hu0 hux hu1 hu'0
      hu'c (fun _ ↦ hu'd) hu'x hu'1
    have hCD : quadFunctional T p q a b U U' ≤ 0 := by
      rw [hval]
      have hC : (if T.μ c = 0 then -(p c * x c * T.deltaDeriv x c)
          else p c * x c * x (T.σ c) / T.μ c) ≤ 0 := by
        split_ifs with h
        · rw [hc1 h]
          simp
        · exact div_nonpos_iff.mpr (Or.inr ⟨hc2, T.mu_nonneg c⟩)
      have hD : (if T.μ d = 0 then p d * x d * T.deltaDeriv x d
          else p d * x d * x (T.σ d) / T.μ d) ≤ 0 := by
        split_ifs with h
        · rw [hd1 h]
          simp
        · exact div_nonpos_iff.mpr (Or.inr ⟨hd2, T.mu_nonneg d⟩)
      linarith
    -- `U` is admissible
    have hQe := IsRdContinuous.of_continuousOn (continuousOn_extend_kappa hx.1.2)
    have hxd : ∀ t ∈ T.kappa, (if t ∈ T.kappa then quasiDeriv T p x t else 0) * (p t)⁻¹ =
        T.deltaDeriv x t := fun t ht ↦ by
      rw [ite_eq_left ht]
      unfold quasiDeriv
      field_simp [hyp.ne_zero t (T.kappa_subset ht)]
    have hadm : IsAdmissible T a b U U' := by
      refine ⟨⟨5, fun i ↦ match i with
          | 0 => a | 1 => c | 2 => T.σ c | 3 => d | 4 => T.σ d | _ => T.σ (T.σ b),
        fun i ↦ match i with
          | 0 => fun _ ↦ 0 | 1 => fun t ↦ x (T.σ c) / T.μ c * (t - c) | 2 => x
          | 3 => fun t ↦ x d + -x d / T.μ d * (t - d) | _ => fun _ ↦ 0,
        fun i ↦ match i with
          | 0 => fun _ ↦ 0 | 1 => fun _ ↦ x (T.σ c) / T.μ c
          | 2 => fun t ↦ (if t ∈ T.kappa then quasiDeriv T p x t else 0) * (p t)⁻¹
          | 3 => fun _ ↦ -x d / T.μ d | _ => fun _ ↦ 0,
        rfl, rfl, ?_, ?_, ?_⟩, hu0 a hac, ?_⟩
      · intro i hi
        interval_cases i
        exacts [ha, hc, T.sigma_mem hc, hd, T.sigma_mem hd, hBT]
      · intro i hi
        interval_cases i
        exacts [hac, T.le_sigma c, hcd, T.le_sigma d, T.sigma_mono hσbT hdb]
      · intro i hi
        interval_cases i
        · exact ⟨isRdContinuous_const T 0, fun t _ ↦ hasDeltaDerivAt_const T 0 t,
            fun t _ _ h2 ↦ hu0 t h2, fun t _ _ h2 ↦ hu'0 t h2⟩
        · refine ⟨isRdContinuous_const T _, fun t _ ↦ ?_,
            fun t ht (h1 : c ≤ t) (h2 : t ≤ T.σ c) ↦ ?_,
            fun t ht (h1 : c ≤ t) (h2 : t < T.σ c) ↦ ?_⟩
          · change T.HasDeltaDerivAt (fun t ↦ x (T.σ c) / T.μ c * (t - c))
              (x (T.σ c) / T.μ c) t
            convert ((hasDeltaDerivAt_id T t).sub (hasDeltaDerivAt_const T c t)).const_mul
              (x (T.σ c) / T.μ c) using 1
            ring
          · change U t = x (T.σ c) / T.μ c * (t - c)
            rcases h1.lt_or_eq with h1 | h1
            · have hts : t = T.σ c := by
                by_contra hne
                exact T.not_mem_of_lt_of_lt_sigma h1 (lt_of_le_of_ne h2 hne) ht
              have hμ : T.μ c ≠ 0 := by rw [hmu]; linarith
              rw [hts, hux _ (hts ▸ h1) hcd, hmu]
              field_simp [show T.σ c - c ≠ 0 by rw [← hmu]; exact hμ]
            · rw [← h1, hu0 c le_rfl]
              ring
          · change U' t = x (T.σ c) / T.μ c
            have htc : t = c := by
              by_contra hne
              exact T.not_mem_of_lt_of_lt_sigma (lt_of_le_of_ne h1 (Ne.symm hne)) h2 ht
            have hμ : T.μ c ≠ 0 := by rw [hmu]; rw [htc] at h2; linarith
            rw [htc, hu'c hμ, hux _ (by rw [htc] at h2; exact h2) hcd, hu0 c le_rfl, sub_zero]
        · refine ⟨hQe.mul hyp.rdContinuous_inv_p, fun t ht ↦ ?_,
            fun t ht (h1 : T.σ c ≤ t) (h2 : t ≤ d) ↦ ?_,
            fun t ht (h1 : T.σ c ≤ t) (h2 : t < d) ↦ ?_⟩
          · change T.HasDeltaDerivAt x
              ((if t ∈ T.kappa then quasiDeriv T p x t else 0) * (p t)⁻¹) t
            rw [hxd t ht]
            exact (hx.1.1 t ht).hasDeltaDerivAt
          · change U t = x t
            rcases ((T.le_sigma c).trans h1).lt_or_eq with h | h
            · exact hux t h h2
            · have hμ : T.μ c = 0 := (T.mu_eq_zero_iff c).mpr
                (le_antisymm (by rw [h] at h1 ⊢; exact h1) (T.le_sigma c))
              rw [← h, hu0 c le_rfl, hc1 hμ]
          · change U' t = (if t ∈ T.kappa then quasiDeriv T p x t else 0) * (p t)⁻¹
            have htκ : t ∈ T.kappa := T.mem_kappa_of_lt ht hd h2
            rw [hxd t htκ]
            rcases ((T.le_sigma c).trans h1).lt_or_eq with h | h
            · exact hu'x t h h2
            · have hμ : T.μ c = 0 := (T.mu_eq_zero_iff c).mpr
                (le_antisymm (by rw [h] at h1 ⊢; exact h1) (T.le_sigma c))
              rw [← h, hu'c0 hμ]
        · refine ⟨isRdContinuous_const T _, fun t _ ↦ ?_,
            fun t ht (h1 : d ≤ t) (h2 : t ≤ T.σ d) ↦ ?_,
            fun t ht (h1 : d ≤ t) (h2 : t < T.σ d) ↦ ?_⟩
          · change T.HasDeltaDerivAt (fun t ↦ x d + -x d / T.μ d * (t - d)) (-x d / T.μ d) t
            convert (hasDeltaDerivAt_const T (x d) t).add
              (((hasDeltaDerivAt_id T t).sub (hasDeltaDerivAt_const T d t)).const_mul
                (-x d / T.μ d)) using 1
            ring
          · change U t = x d + -x d / T.μ d * (t - d)
            rcases h1.lt_or_eq with h1 | h1
            · have hts : t = T.σ d := by
                by_contra hne
                exact T.not_mem_of_lt_of_lt_sigma h1 (lt_of_le_of_ne h2 hne) ht
              have hμ : T.σ d - d ≠ 0 := by linarith
              rw [hts, hu1 _ (hts ▸ h1), hmu]
              field_simp
              ring
            · rw [← h1, hux d hcd' le_rfl]
              ring
          · change U' t = -x d / T.μ d
            have htd : t = d := by
              by_contra hne
              exact T.not_mem_of_lt_of_lt_sigma (lt_of_le_of_ne h1 (Ne.symm hne)) h2 ht
            have hdσ : d < T.σ d := by rw [htd] at h2; exact h2
            rw [htd, hu'd, hu1 _ hdσ, hux d hcd' le_rfl, zero_sub, neg_div]
        · refine ⟨isRdContinuous_const T 0, fun t _ ↦ hasDeltaDerivAt_const T 0 t,
            fun t ht (h1 : T.σ d ≤ t) (h2 : t ≤ T.σ (T.σ b)) ↦ ?_,
            fun t ht (h1 : T.σ d ≤ t) (h2 : t < T.σ (T.σ b)) ↦ ?_⟩
          · change U t = 0
            rcases ((T.le_sigma d).trans h1).lt_or_eq with h | h
            · exact hu1 t h
            · have hμ : T.μ d = 0 := (T.mu_eq_zero_iff d).mpr
                (le_antisymm (by rw [h] at h1 ⊢; exact h1) (T.le_sigma d))
              rw [← h, hux d hcd' le_rfl, hd1 hμ]
          · change U' t = 0
            rcases ((T.le_sigma d).trans h1).lt_or_eq with h | h
            · exact hu'1 t h
            · have hμ : T.μ d = 0 := (T.mu_eq_zero_iff d).mpr
                (le_antisymm (by rw [h] at h1 ⊢; exact h1) (T.le_sigma d))
              rw [← h, hu'd, hμ, div_zero]
      · rcases (hdb.trans hσbB).lt_or_eq with h | h
        · exact hu1 _ h
        · have hσd : T.σ d = d := by
            have h' : d = T.σ b := le_antisymm hdb (h ▸ hσbB)
            calc T.σ d = T.σ (T.σ b) := by rw [h']
              _ = d := h.symm
          rw [← h, hux d hcd' le_rfl, hd1 ((T.mu_eq_zero_iff d).mpr hσd)]
    obtain ⟨hnn, hzero⟩ := hpd U U' hadm
    have hU0 := hzero (le_antisymm hCD hnn)
    have hx0 : ∀ t ∈ T, c < t → t ≤ d → x t = 0 := fun t ht h1 h2 ↦ by
      rw [← hux t h1 h2]
      exact hU0 t ht (hac.trans h1.le) (h2.trans (hdb.trans hσbB))
    by_cases hμ : T.μ c = 0
    · have hσ : T.σ c = c := (T.mu_eq_zero_iff c).mp hμ
      have hxc := hc1 hμ
      refine htriv c hcκ hxc (eq_zero_of_hasDeltaDerivAt_of_eq_zero hc hd hcd' hσ
        (hx.1.1 c hcκ).hasDeltaDerivAt fun t ht h1 h2 ↦ ?_)
      rcases h1.lt_or_eq with h | h
      · exact hx0 t ht h h2
      · rw [← h]
        exact hxc
    · have hlt : c < T.σ c :=
        lt_of_le_of_ne (T.le_sigma c) (fun h ↦ hμ (by rw [hmu, ← h]; ring))
      have hxσ0 := hx0 _ (T.sigma_mem hc) hlt hcd
      have hxc : x c = 0 := hc3.resolve_right (not_not.mpr hxσ0)
      have ev := (hx.1.1 c hcκ).hasDeltaDerivAt.apply_sigma hc
      rw [smul_eq_mul, hxσ0, hxc, zero_add] at ev
      exact htriv c hcκ hxc ((mul_eq_zero.mp ev.symm).resolve_left hμ)
  -- choose `d` from `t₂`
  obtain ⟨ht₁T, hat₁, -, g1⟩ := g1
  obtain ⟨ht₂T, -, ht₂B, g2⟩ := g2
  obtain ⟨d, hdT, ht₁d, hdb, hd1, hd2, hdeg⟩ : ∃ d ∈ T, t₁ ≤ d ∧ d ≤ T.σ b ∧
      (T.μ d = 0 → x d = 0) ∧ p d * x d * x (T.σ d) ≤ 0 ∧
      (t₁ < d ∨ (t₁ = d ∧ t₁ < T.σ d ∧ (x t₁ = 0 → x (T.σ d) = 0))) := by
    by_cases hls : T.IsLeftScattered t₂
    · have hσρ := T.sigma_rho_of_isLeftScattered hls
      have hρlt := hls.rho_lt
      refine ⟨T.ρ t₂, T.rho_mem ht₂T, T.le_rho_of_lt ht₁T h12, ?_, fun h ↦ ?_, ?_, ?_⟩
      · by_cases h : t₂ ≤ T.σ b
        · exact (T.rho_le t₂).trans h
        · rw [not_le] at h
          have heq : t₂ = T.σ (T.σ b) := le_antisymm ht₂B (T.sigma_le_of_lt ht₂T h)
          rw [heq, T.rho_sigma_of_isRightScattered ⟨hσbT, heq ▸ h⟩]
      · rw [hmu, hσρ] at h
        linarith
      · rw [hσρ]
        rcases g2 with h | ⟨-, -, h⟩
        · rw [h, mul_zero]
        · exact h.le
      · rcases (T.le_rho_of_lt ht₁T h12).lt_or_eq with h | h
        · exact Or.inl h
        · refine Or.inr ⟨h, by rw [hσρ]; exact h12, fun hx1 ↦ ?_⟩
          rw [hσρ]
          rcases g2 with h' | ⟨-, -, h'⟩
          · exact h'
          · rw [← h, hx1, mul_zero, zero_mul] at h'
            exact absurd h' (lt_irrefl 0)
    · have hx2 : x t₂ = 0 := by
        rcases g2 with h | ⟨-, h, -⟩
        · exact h
        · exact absurd h hls
      refine ⟨t₂, ht₂T, h12.le, ?_, fun _ ↦ hx2, by rw [hx2]; simp, Or.inl h12⟩
      by_contra h
      rw [not_le] at h
      have heq : t₂ = T.σ (T.σ b) := le_antisymm ht₂B (T.sigma_le_of_lt ht₂T h)
      exact hls (heq ▸ T.isLeftScattered_sigma_of_isRightScattered ⟨hσbT, heq ▸ h⟩)
  -- choose `c` from `t₁`
  by_cases hx1 : x t₁ = 0
  · rcases hdeg with hlt | ⟨heq, hσlt, hσ0⟩
    · exact hcore t₁ d ht₁T hdT hat₁ (T.sigma_le_of_lt hdT hlt) hlt hdb (fun _ ↦ hx1)
        (by rw [hx1]; simp) (Or.inl hx1) hd1 hd2
    · rw [← heq] at hσlt hσ0
      have hκ : t₁ ∈ T.kappa := T.mem_kappa_of_lt ht₁T (T.sigma_mem ht₁T) hσlt
      have ev := (hx.1.1 t₁ hκ).hasDeltaDerivAt.apply_sigma ht₁T
      rw [smul_eq_mul, hσ0 hx1, hx1, zero_add] at ev
      have hμ : T.μ t₁ ≠ 0 := by rw [hmu]; linarith
      exact htriv t₁ hκ hx1 ((mul_eq_zero.mp ev.symm).resolve_left hμ)
  · obtain ⟨hat, hls, hneg⟩ := g1.resolve_left hx1
    have hσρ := T.sigma_rho_of_isLeftScattered hls
    have hρlt := hls.rho_lt
    refine hcore (T.ρ t₁) d (T.rho_mem ht₁T) hdT (T.le_rho_of_lt ha hat) (by rw [hσρ]; exact ht₁d)
      (hρlt.trans_le ht₁d) hdb (fun h ↦ ?_) (by rw [hσρ]; exact hneg.le)
      (Or.inr (by rw [hσρ]; exact hx1)) hd1 hd2
    rw [hmu, hσρ] at h
    linarith

/-- **Theorem 4.57** (Jacobi's condition). Let `p > 0`. Then (4.1) is disconjugate on
`[a, σ²(b)]` if and only if `ℱ` is positive definite on `𝒜`. -/
theorem jacobi {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ kappa2 T) (hab : a ≤ b) :
    IsDisconjugateOn T p q a (T.σ (T.σ b)) ↔ IsPosDefOn T p q a b := by
  refine ⟨fun hdis ↦ ?_, disconjugate_of_posDefOn hyp ha hb⟩
  obtain ⟨x, hx, hpos⟩ := exists_pos_of_disconjugate hyp hp ha hb hab hdis
  exact posDefOn_of_pos_solution hyp hp hx ha hb hab hpos

/-- **Exercise 4.58.** If `p > 0`, then `(p x^Δ)^Δ = 0` is disconjugate on every interval. -/
theorem disconjugate_q_zero {p : ℝ → ℝ} (hyp : SelfAdjointHyp T p 0) (hp : ∀ t ∈ T, 0 < p t)
    (a b : ℝ) : IsDisconjugateOn T p 0 a b := by
  rintro v hv ⟨t₁, t₂, h12, g1, g2⟩
  exact disconjugate_of_pos_aux hyp hp (fundamental_integral_inv hyp T.nonempty'.some_mem).1 v hv
    h12 g1 g2 (c₀ := min a (min (T.ρ t₁) (T.ρ t₂))) (min_le_left _ _)
    (fun _ ↦ (min_le_right _ _).trans (min_le_left _ _))
    (fun _ ↦ (min_le_right _ _).trans (min_le_right _ _)) (fun _ _ _ _ ↦ one_pos)

end TimeScale.SelfAdjoint
