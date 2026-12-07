/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.System.Transition

/-!
# Forward variation of constants without global regressivity

`TimeScales` proves the variation-of-constants formula for `y^Δ = λ y + g` with globally
regressive `λ`. Here `λ ∈ ℂ` is arbitrary: on a segment `[a, t]` where `1 + μ λ ≠ 0` we prove
`y(t) = e_λ(t, a) y(a) + ∫_a^t e_λ(t, σ(s)) g(s) Δs`, and at a point `r` with `1 + μ(r) λ = 0` the
solution restarts from `y(σ(r)) = μ(r) g(r)`. Such points are at least `-1/λ` apart.

## Main statements

* `TimeScale.Systems.voc_segment`: variation of constants on a regressive segment.
* `TimeScale.Systems.transition_scalarOp_of_segment`: `Φ_λ(t, s) = e_λ(t, s)` when `λ` is regressive on `[s, t)`.
* `TimeScale.Systems.exists_regressive_segment`: the last non-regressive point before `t`.
* `TimeScale.Systems.voc_bound`: if `x^Δ = λ x` is uniformly exponentially stable and the graininess is
  bounded, `e^{α(t-τ)} |y(t)| ≤ K |y(τ)| + K e^{αM} ∫_τ^t e^{α(s-τ)} |g(s)| Δs`.
* `TimeScale.Systems.decay_forced_scalar`: exponentially decaying forcing gives exponential decay.
-/

@[expose] public section
open Set Filter Topology

namespace TimeScale.Systems

open TimeScale

/-- The Δ-integral over `[a, b)` only depends on the integrand on `T ∩ [a, b)`. -/
theorem deltaIntegral_congr_Ico {T : TimeScale} {f g : ℝ → ℂ} (hf : T.IsRdContinuous f)
    (hg : T.IsRdContinuous g) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (h : ∀ s ∈ T, a ≤ s → s < b → f s = g s) :
    T.deltaIntegral f a b = T.deltaIntegral g a b := by
  have := deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico (F := fun s ↦ T.deltaIntegral g a s) hf
    (fun s hs ↦ (T.hasDeltaDerivAt_deltaIntegral hg ha hs).continuousWithinAt hs) ha hb hab
    (fun s hs has hsb ↦ by rw [h s hs has hsb]; exact T.hasDeltaDerivAt_deltaIntegral hg ha hs)
  simpa using this

/-- **Variation of constants on a regressive segment.** If `y` solves
`y(r) = y(a') + ∫_{a'}^r (λ y + g)` for `r ≥ a'` and `1 + μ λ ≠ 0` on `[a, t)` (`a' ≤ a ≤ t`), then
`y(t) = e_λ(t, a) y(a) + ∫_a^t e_λ(t, σ(s)) g(s) Δs`. -/
theorem voc_segment {T : TimeScale} {c : ℂ} {Y g : ℝ → ℂ} {a' a t : ℝ} (ha' : a' ∈ T)
    (ha : a ∈ T) (ht : t ∈ T) (ha'a : a' ≤ a) (hat : a ≤ t)
    (hY : ContinuousOn Y (T : Set ℝ)) (hg : ContinuousOn g (T : Set ℝ))
    (hint : ∀ r ∈ T, a' ≤ r → Y r = Y a' + T.deltaIntegral (fun s ↦ c * Y s + g s) a' r)
    (hreg : ∀ s ∈ T, a ≤ s → s < t → 1 + (T.μ s : ℂ) * c ≠ 0) :
    Y t = T.deltaExp (fun _ ↦ c) t a * Y a +
      T.deltaIntegral (fun s ↦ T.deltaExp (fun _ ↦ c) t (T.σ s) * g s) a t := by
  -- extend the integrand to the left of `a'` so that the solution is Δ-differentiable everywhere
  let m : ℝ → ℝ := fun r ↦ max r a'
  have hm : MapsTo m (T : Set ℝ) (T : Set ℝ) := fun r hr ↦ by
    rcases le_total r a' with h | h
    · simp only [m, max_eq_right h]; exact ha'
    · simp only [m, max_eq_left h]; exact hr
  have hmc : ContinuousOn m (T : Set ℝ) := (continuous_id.max continuous_const).continuousOn
  let G : ℝ → ℂ := fun s ↦ c * Y (m s) + g (m s)
  have hG : T.IsRdContinuous G := .of_continuousOn
    ((continuousOn_const.mul (hY.comp hmc hm)).add (hg.comp hmc hm))
  have hYg : T.IsRdContinuous (fun s ↦ c * Y s + g s) := .of_continuousOn
    ((continuousOn_const.mul hY).add hg)
  let Yt : ℝ → ℂ := fun r ↦ Y a' + T.deltaIntegral G a' r
  have hYt : ∀ r ∈ T, a' ≤ r → Yt r = Y r := fun r hr har ↦ by
    rw [hint r hr har]
    simp only [Yt]
    congr 1
    refine deltaIntegral_congr_Ico hG hYg ha' hr har fun s _ has _ ↦ ?_
    simp [G, m, max_eq_left has]
  have hdYt : ∀ s ∈ T, T.HasDeltaDerivAt Yt (G s) s := fun s hs ↦ by
    simpa only [zero_add] using
      (T.hasDeltaDerivAt_const (Y a') s).add (T.hasDeltaDerivAt_deltaIntegral hG ha' hs)
  have hcr : T.IsRdContinuous (fun _ : ℝ ↦ c) := isRdContinuous_const T c
  let E : ℝ → ℂ := fun r ↦ T.deltaExp (fun _ ↦ c) r a
  have hEc : ContinuousOn E (T : Set ℝ) := continuousOn_deltaExp' hcr ha
  have hE0 : ∀ r, E r ≠ 0 := fun r ↦ T.deltaExp_ne_zero _ r a
  let F : ℝ → ℂ := fun r ↦ (E r)⁻¹ * Yt r
  let f : ℝ → ℂ := fun s ↦ (E (T.σ s))⁻¹ * g s
  have hf : T.IsRdContinuous f :=
    (IsRdContinuous.of_continuousOn (hEc.inv₀ fun r _ ↦ hE0 r)).sigmaComp.mul
      (.of_continuousOn hg)
  have hFc : ContinuousOn F (T : Set ℝ) :=
    (hEc.inv₀ fun r _ ↦ hE0 r).mul fun r hr ↦ (hdYt r hr).continuousWithinAt hr
  have hdF : ∀ s ∈ T, a ≤ s → s < t → T.HasDeltaDerivAt F (f s) s := by
    intro s hs has hst
    have hdE : T.HasDeltaDerivAt E (c * E s) s :=
      hasDeltaDerivAt_deltaExp_of_ne hcr ha hs (hreg s hs has hst)
    have h := (hdE.inv hs (hE0 s) (hE0 _)).mul (hdYt s hs) hs
    convert h using 1
    have hGs : G s = c * Yt s + g s := by
      simp only [G, m, max_eq_left (ha'a.trans has), hYt s hs (ha'a.trans has)]
    simp only [f, hGs]
    field_simp [hE0 s, hE0 (T.σ s)]
    ring
  have hFTC := deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico hf hFc ha ht hat hdF
  have hEa : E a = 1 := T.deltaExp_self _ a
  have hFa : F a = Y a := by
    show (E a)⁻¹ * Yt a = Y a
    rw [hEa, inv_one, one_mul, hYt a ha ha'a]
  have hFt : Y t = E t * F t := by
    show Y t = E t * ((E t)⁻¹ * Yt t)
    rw [← mul_assoc, mul_inv_cancel₀ (hE0 t), one_mul, hYt t ht (ha'a.trans hat)]
  have hI : E t * T.deltaIntegral f a t =
      T.deltaIntegral (fun s ↦ T.deltaExp (fun _ ↦ c) t (T.σ s) * g s) a t := by
    rw [← T.deltaIntegral_const_mul]
    refine T.deltaIntegral_congr_on (fun s hs ↦ ?_) a t
    show E t * ((E (T.σ s))⁻¹ * g s) = _
    rw [← mul_assoc]
    congr 1
    show T.deltaExp (fun _ ↦ c) t a * (T.deltaExp (fun _ ↦ c) (T.σ s) a)⁻¹ = _
    rw [T.deltaExp_inv, T.deltaExp_mul_deltaExp hcr ht ha (T.sigma_mem hs)]
  have hFt' : F t = F a + T.deltaIntegral f a t := eq_add_of_sub_eq' hFTC.symm
  rw [hFt, hFt', hFa, mul_add, hI]

/-- On a segment `[s, t)` where `λ` is regressive, the scalar transition operator is `e_λ(t, s)`
(no regressivity is needed elsewhere). -/
theorem transition_scalarOp_of_segment {T : TimeScale} {c : ℂ} {s t : ℝ} (hs : s ∈ T)
    (ht : t ∈ T) (hst : s ≤ t) (hreg : ∀ r ∈ T, s ≤ r → r < t → 1 + (T.μ r : ℂ) * c ≠ 0)
    (z : ℂ) :
    transition T (fun _ ↦ scalarOp c) t s z = T.deltaExp (fun _ ↦ c) t s * z := by
  have hA : T.IsRdContinuous (fun _ : ℝ ↦ scalarOp c) := isRdContinuous_const T _
  have hsol := intSol_transition hA hs (1 : ℂ)
  have h := voc_segment (c := c) (g := fun _ ↦ 0) hs hs ht le_rfl hst hsol.1 continuousOn_const
    (fun r hr hsr ↦ hsol.2 r hr hsr) hreg
  rw [transition_scalarOp_eq_mul hs ht hst, h, transition_self hA hs]
  simp [TimeScale.deltaIntegral]

/-- The points where `1 + μ λ = 0` are spaced at least `μ = -1/λ` apart, so in `[τ, t)` there is
a last one, `r`; after `σ(r)` (or from `τ` if there is none) `λ` is regressive up to `t`. -/
theorem exists_regressive_segment {T : TimeScale} (c : ℂ) {τ t : ℝ} (hτ : τ ∈ T) (ht : t ∈ T)
    (hτt : τ ≤ t) :
    ∃ a ∈ T, τ ≤ a ∧ a ≤ t ∧ (∀ r ∈ T, a ≤ r → r < t → 1 + (T.μ r : ℂ) * c ≠ 0) ∧
      (a = τ ∨ ∃ r ∈ T, τ ≤ r ∧ r < t ∧ 1 + (T.μ r : ℂ) * c = 0 ∧ a = T.σ r) := by
  classical
  let S : Set ℝ := {r | r ∈ T ∧ τ ≤ r ∧ r < t ∧ 1 + (T.μ r : ℂ) * c = 0}
  have hmu : ∀ r ∈ S, ∀ r' ∈ S, T.μ r = T.μ r' := by
    rintro r ⟨-, -, -, hr⟩ r' ⟨-, -, -, hr'⟩
    have hc : c ≠ 0 := by rintro rfl; simp at hr
    have : (T.μ r : ℂ) * c = T.μ r' * c := by linear_combination hr - hr'
    exact_mod_cast mul_right_cancel₀ hc this
  have hpos : ∀ r ∈ S, 0 < T.μ r := by
    rintro r ⟨-, -, -, hr⟩
    refine lt_of_le_of_ne (T.mu_nonneg r) (fun h ↦ ?_)
    rw [← h] at hr; simp at hr
  have hσ : ∀ r, T.σ r = r + T.μ r := fun r ↦ by simp [TimeScale.μ]
  have hfin : S.Finite := by
    rcases S.eq_empty_or_nonempty with h | ⟨r₀, hr₀⟩
    · rw [h]; exact Set.finite_empty
    have hh₀ := hpos r₀ hr₀
    have key : ∀ x ∈ S, ∀ y ∈ S, x < y → T.μ r₀ ≤ y - x := by
      intro x hx y hy hxy
      have h1 := T.sigma_le_of_lt hy.1 hxy
      have h2 := hmu x hx r₀ hr₀
      rw [hσ x] at h1
      linarith
    refine Set.Finite.of_finite_image (f := fun r ↦ ⌊(r - τ) / T.μ r₀⌋) ?_ ?_
    · refine (Set.finite_Icc (0 : ℤ) ⌊(t - τ) / T.μ r₀⌋).subset ?_
      rintro _ ⟨r, ⟨-, hτr, hrt, -⟩, rfl⟩
      exact ⟨Int.floor_nonneg.mpr (div_nonneg (by linarith) hh₀.le),
        Int.floor_le_floor (by gcongr)⟩
    · intro r₁ h₁ r₂ h₂ heq
      by_contra hne
      have habs := Int.abs_sub_lt_one_of_floor_eq_floor heq
      rw [← sub_div, show r₁ - τ - (r₂ - τ) = r₁ - r₂ by ring, abs_div, abs_of_pos hh₀,
        div_lt_one hh₀] at habs
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := key r₁ h₁ r₂ h₂ hlt
        rw [abs_sub_comm, abs_of_pos (by linarith)] at habs
        linarith
      · have := key r₂ h₂ r₁ h₁ hlt
        rw [abs_of_pos (by linarith)] at habs
        linarith
  let S' : Set ℝ := insert τ (T.σ '' S)
  obtain ⟨a, haS', hamax⟩ :=
    Set.exists_max_image S' id ((hfin.image _).insert τ) ⟨τ, Set.mem_insert _ _⟩
  have hτa : τ ≤ a := hamax τ (Set.mem_insert _ _)
  have hcases : a = τ ∨ ∃ r ∈ S, a = T.σ r := by
    rcases haS' with h | ⟨r, hr, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨r, hr, h.symm⟩
  refine ⟨a, ?_, hτa, ?_, ?_, ?_⟩
  · rcases hcases with h | ⟨r, hr, h⟩
    · exact h ▸ hτ
    · exact h ▸ T.sigma_mem hr.1
  · rcases hcases with h | ⟨r, hr, h⟩
    · exact h ▸ hτt
    · exact h ▸ T.sigma_le_of_lt ht hr.2.2.1
  · intro r hr har hrt h0
    have hrS : r ∈ S := ⟨hr, hτa.trans har, hrt, h0⟩
    have h1 : T.σ r ≤ a := hamax (T.σ r) (Set.mem_insert_of_mem _ ⟨r, hrS, rfl⟩)
    have h2 := hpos r hrS
    rw [hσ r] at h1
    linarith
  · rcases hcases with h | ⟨r, hr, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨r, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, h⟩

/-- **The estimate behind Lemma 6.1.** Let `x^Δ = λ x` be uniformly exponentially stable,
`‖Φ_λ(t, s)‖ ≤ K e^{-α(t - s)}`, let the graininess be bounded by `M`, and let `y` solve
`y^Δ = λ y + g` from `τ` with `|g(s)| ≤ L e^{-β(s - τ)}`, `0 < β ≤ α`. Then `y` decays at rate
`β / 2`, with an explicit constant. No regressivity is assumed: at a point with `1 + μ λ = 0` the
solution restarts from `y(σ(r)) = μ(r) g(r)`. -/
theorem decay_forced_scalar {T : TimeScale} {c : ℂ} {α β K M L X₀ τ : ℝ} (hβ : 0 < β)
    (hβα : β ≤ α) (hK : 0 ≤ K) (hM : ∀ t ∈ T, T.μ t ≤ M) (hτ : τ ∈ T)
    (hΦ : ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
      ‖transition T (fun _ ↦ scalarOp c) t s 1‖ ≤ K * Real.exp (-α * (t - s)))
    {Y g : ℝ → ℂ} (hY : ContinuousOn Y (T : Set ℝ)) (hg : ContinuousOn g (T : Set ℝ))
    (hint : ∀ r ∈ T, τ ≤ r → Y r = Y τ + T.deltaIntegral (fun s ↦ c * Y s + g s) τ r)
    (hY₀ : ‖Y τ‖ ≤ X₀) (hgb : ∀ s ∈ T, τ ≤ s → ‖g s‖ ≤ L * Real.exp (-β * (s - τ)))
    {t : ℝ} (ht : t ∈ T) (hτt : τ ≤ t) :
    ‖Y t‖ ≤ (K * (X₀ + M * L * Real.exp (β * M)) + K * Real.exp (α * M) * L * (2 / β)) *
      Real.exp (-(β / 2) * (t - τ)) := by
  have hM0 : 0 ≤ M := (T.mu_nonneg τ).trans (hM τ hτ)
  have hL0 : 0 ≤ L := by simpa using (norm_nonneg _).trans (hgb τ hτ le_rfl)
  have hX0 : 0 ≤ X₀ := (norm_nonneg _).trans hY₀
  have hα0 : 0 ≤ α := hβ.le.trans hβα
  have hσ : ∀ r, T.σ r = r + T.μ r := fun r ↦ by simp [TimeScale.μ]
  obtain ⟨a, ha, hτa, hat, hreg, hcase⟩ := exists_regressive_segment c hτ ht hτt
  have hexp : ∀ s ∈ T, a ≤ s → s ≤ t →
      ‖T.deltaExp (fun _ ↦ c) t s‖ ≤ K * Real.exp (-α * (t - s)) := by
    intro s hs has hst
    have := hΦ s hs t ht hst
    rwa [transition_scalarOp_of_segment hs ht hst
      (fun r hr hsr hrt ↦ hreg r hr (has.trans hsr) hrt), mul_one] at this
  have hvoc := voc_segment hτ ha ht hτa hat hY hg hint hreg
  have hgc : T.IsRdContinuous (fun s ↦ c * Y s + g s) :=
    .of_continuousOn ((continuousOn_const.mul hY).add hg)
  -- the contribution of `y(a)`
  have hYa : ‖Y a‖ * Real.exp (-α * (t - a)) ≤
      (X₀ + M * L * Real.exp (β * M)) * Real.exp (-β * (t - τ)) := by
    rcases hcase with rfl | ⟨r, hr, hτr, hrt, hr0, rfl⟩
    · have : M * L * Real.exp (β * M) ≥ 0 := by positivity
      gcongr
      · linarith
    · have hadj := T.deltaIntegral_add_adjacent hgc hτ hr (T.sigma_mem hr)
      have hstep : Y (T.σ r) = Y r + T.μ r * (c * Y r + g r) := by
        have e1 := hint _ (T.sigma_mem hr) (hτr.trans (T.le_sigma r))
        have e2 := hint r hr hτr
        have e3 : T.deltaIntegral (fun s ↦ c * Y s + g s) τ (T.σ r) =
            T.deltaIntegral (fun s ↦ c * Y s + g s) τ r + T.μ r * (c * Y r + g r) := by
          rw [← hadj, T.deltaIntegral_sigma _ hr, Complex.real_smul]
        linear_combination e1 - e2 + e3
      have hYσ : Y (T.σ r) = T.μ r * g r := by
        rw [hstep]; linear_combination (Y r) * hr0
      have hσt : T.σ r ≤ t := T.sigma_le_of_lt ht hrt
      calc ‖Y (T.σ r)‖ * Real.exp (-α * (t - T.σ r))
          ≤ (M * (L * Real.exp (-β * (r - τ)))) * Real.exp (-β * (t - T.σ r)) := by
            rw [hYσ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (T.mu_nonneg r)]
            gcongr
            · exact hM r hr
            · exact hgb r hr hτr
        _ = M * L * Real.exp (β * T.μ r) * Real.exp (-β * (t - τ)) := by
            rw [show M * (L * Real.exp (-β * (r - τ))) * Real.exp (-β * (t - T.σ r)) =
              M * L * (Real.exp (-β * (r - τ)) * Real.exp (-β * (t - T.σ r))) by ring,
              ← Real.exp_add, mul_assoc (M * L), ← Real.exp_add, hσ r]
            ring_nf
        _ ≤ M * L * Real.exp (β * M) * Real.exp (-β * (t - τ)) := by
            gcongr; exact hM r hr
        _ ≤ (X₀ + M * L * Real.exp (β * M)) * Real.exp (-β * (t - τ)) := by
            gcongr; linarith
  -- the forcing term
  have hI : ‖T.deltaIntegral (fun s ↦ T.deltaExp (fun _ ↦ c) t (T.σ s) * g s) a t‖ ≤
      K * Real.exp (α * M) * L * Real.exp (-β * (t - τ)) * (t - a) := by
    refine T.norm_deltaIntegral_le_of_norm_le ha ht hat fun s ⟨hs, has, hst⟩ ↦ ?_
    have hσs : T.σ s ≤ t := T.sigma_le_of_lt ht hst
    have h1 := hexp (T.σ s) (T.sigma_mem hs) (has.trans (T.le_sigma s)) hσs
    have h2 := hgb s hs (hτa.trans has)
    have h3 : Real.exp (-α * (t - T.σ s)) ≤ Real.exp (α * M) * Real.exp (-β * (t - s)) := by
      rw [← Real.exp_add]
      gcongr
      rw [hσ s]
      have := hM s hs
      nlinarith
    rw [norm_mul]
    calc ‖T.deltaExp (fun _ ↦ c) t (T.σ s)‖ * ‖g s‖
        ≤ (K * (Real.exp (α * M) * Real.exp (-β * (t - s)))) *
            (L * Real.exp (-β * (s - τ))) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = K * Real.exp (α * M) * L * (Real.exp (-β * (t - s)) * Real.exp (-β * (s - τ))) := by
          ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hs : 0 ≤ t - τ := sub_nonneg.mpr hτt
  have hpe := pow_mul_exp_neg_le hβ hs 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at hpe
  have he : Real.exp (-β * (t - τ)) ≤ Real.exp (-(β / 2) * (t - τ)) := by
    gcongr; nlinarith
  rw [hvoc]
  calc ‖T.deltaExp (fun _ ↦ c) t a * Y a +
        T.deltaIntegral (fun s ↦ T.deltaExp (fun _ ↦ c) t (T.σ s) * g s) a t‖
      ≤ K * (‖Y a‖ * Real.exp (-α * (t - a))) +
          K * Real.exp (α * M) * L * ((t - τ) * Real.exp (-β * (t - τ))) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (hI.trans ?_))
        · rw [norm_mul]
          calc ‖T.deltaExp (fun _ ↦ c) t a‖ * ‖Y a‖
              ≤ K * Real.exp (-α * (t - a)) * ‖Y a‖ := by
                gcongr; exact hexp a ha le_rfl hat
            _ = _ := by ring
        · have : t - a ≤ t - τ := by linarith
          have : 0 ≤ K * Real.exp (α * M) * L * Real.exp (-β * (t - τ)) := by positivity
          nlinarith
    _ ≤ K * ((X₀ + M * L * Real.exp (β * M)) * Real.exp (-(β / 2) * (t - τ))) +
          K * Real.exp (α * M) * L * (2 / β * Real.exp (-(β / 2) * (t - τ))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hYa.trans
          (mul_le_mul_of_nonneg_left he (by positivity))) hK)
          (mul_le_mul_of_nonneg_left hpe (by positivity))
    _ = _ := by ring

/-- **Forward variation-of-constants estimate.** If `‖Φ_λ(t, s)‖ ≤ K e^{-α(t - s)}`, the graininess is
bounded by `M` and `y` solves `y^Δ = λ y + g` from `τ`, then
`e^{α(t - τ)} |y(t)| ≤ K |y(τ)| + K e^{α M} ∫_τ^t e^{α(s - τ)} |g(s)| Δs` (no regressivity needed). -/
theorem voc_bound {T : TimeScale} {c : ℂ} {α K M τ : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hM : ∀ t ∈ T, T.μ t ≤ M) (hτ : τ ∈ T)
    (hΦ : ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
      ‖transition T (fun _ ↦ scalarOp c) t s 1‖ ≤ K * Real.exp (-α * (t - s)))
    {Y g : ℝ → ℂ} (hY : ContinuousOn Y (T : Set ℝ)) (hg : ContinuousOn g (T : Set ℝ))
    (hint : ∀ r ∈ T, τ ≤ r → Y r = Y τ + T.deltaIntegral (fun s ↦ c * Y s + g s) τ r)
    {t : ℝ} (ht : t ∈ T) (hτt : τ ≤ t) :
    Real.exp (α * (t - τ)) * ‖Y t‖ ≤ K * ‖Y τ‖ + K * Real.exp (α * M) *
      T.deltaIntegral (fun s ↦ Real.exp (α * (s - τ)) * ‖g s‖) τ t := by
  have hσ : ∀ r, T.σ r = r + T.μ r := fun r ↦ by simp [TimeScale.μ]
  have hcr : T.IsRdContinuous (fun _ : ℝ ↦ c) := isRdContinuous_const T c
  set w : ℝ → ℝ := fun s ↦ Real.exp (α * (s - τ)) * ‖g s‖
  have hw : T.IsRdContinuous w := .of_continuousOn
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).continuousOn.mul hg.norm)
  have hw0 : ∀ s, 0 ≤ w s := fun s ↦ by positivity
  have hI0 : ∀ x ∈ T, ∀ y ∈ T, x ≤ y → 0 ≤ T.deltaIntegral w x y := fun x hx y hy hxy ↦ by
    have := T.deltaIntegral_mono (isRdContinuous_const T 0) hw hx hy hxy fun s _ ↦ hw0 s
    simpa [T.deltaIntegral_const hx hy] using this
  obtain ⟨a, ha, hτa, hat, hreg, hcase⟩ := exists_regressive_segment c hτ ht hτt
  have hexp : ∀ s ∈ T, a ≤ s → s ≤ t →
      ‖T.deltaExp (fun _ ↦ c) t s‖ ≤ K * Real.exp (-α * (t - s)) := by
    intro s hs has hst
    have := hΦ s hs t ht hst
    rwa [transition_scalarOp_of_segment hs ht hst
      (fun r hr hsr hrt ↦ hreg r hr (has.trans hsr) hrt), mul_one] at this
  have hvoc := voc_segment hτ ha ht hτa hat hY hg hint hreg
  -- the integral term
  have hF : T.IsRdContinuous (fun s ↦ T.deltaExp (fun _ ↦ c) t (T.σ s) * g s) := by
    have hE : T.IsRdContinuous (fun s ↦ T.deltaExp (fun _ ↦ c) t a *
        ((T.deltaExp (fun _ ↦ c) (T.σ s) a)⁻¹ * g s)) :=
      (isRdContinuous_const T _).mul ((IsRdContinuous.of_continuousOn
        ((continuousOn_deltaExp' hcr ha).inv₀ fun r _ ↦ T.deltaExp_ne_zero _ r a)).sigmaComp.mul
        (.of_continuousOn hg))
    refine hE.congr fun s hs ↦ ?_
    rw [← mul_assoc]
    congr 1
    rw [T.deltaExp_inv, T.deltaExp_mul_deltaExp hcr ht ha (T.sigma_mem hs)]
  have hint_bd : Real.exp (α * (t - τ)) *
      ‖T.deltaIntegral (fun s ↦ T.deltaExp (fun _ ↦ c) t (T.σ s) * g s) a t‖ ≤
      K * Real.exp (α * M) * T.deltaIntegral w a t := by
    have h1 := T.norm_deltaIntegral_le_deltaIntegral_norm
      (f := fun s ↦ T.deltaExp (fun _ ↦ c) t (T.σ s) * g s) hat
    have h2 := T.deltaIntegral_mono hF.norm
      ((isRdContinuous_const T (K * Real.exp (α * M) * Real.exp (-α * (t - τ)))).mul hw)
      ha ht hat fun s ⟨hs, has, hst⟩ ↦ by
        have hσs : T.σ s ≤ t := T.sigma_le_of_lt ht hst
        have e1 := hexp (T.σ s) (T.sigma_mem hs) (has.trans (T.le_sigma s)) hσs
        have e2 : Real.exp (-α * (t - T.σ s)) ≤
            Real.exp (α * M) * Real.exp (-α * (t - τ)) * Real.exp (α * (s - τ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          gcongr
          rw [hσ s]
          have := hM s hs
          nlinarith
        simp only [w, norm_mul]
        calc ‖T.deltaExp (fun _ ↦ c) t (T.σ s)‖ * ‖g s‖
            ≤ K * (Real.exp (α * M) * Real.exp (-α * (t - τ)) * Real.exp (α * (s - τ))) *
              ‖g s‖ := by gcongr; exact e1.trans (by gcongr)
          _ = _ := by ring
    have h3 : T.deltaIntegral (fun s ↦ K * Real.exp (α * M) * Real.exp (-α * (t - τ)) * w s) a t
        = K * Real.exp (α * M) * Real.exp (-α * (t - τ)) * T.deltaIntegral w a t :=
      T.deltaIntegral_const_mul (𝕂 := ℝ) _ w a t
    have h4 : Real.exp (α * (t - τ)) * Real.exp (-α * (t - τ)) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (α * (t - τ)) *
          ‖T.deltaIntegral (fun s ↦ T.deltaExp (fun _ ↦ c) t (T.σ s) * g s) a t‖
        ≤ Real.exp (α * (t - τ)) *
          (K * Real.exp (α * M) * Real.exp (-α * (t - τ)) * T.deltaIntegral w a t) := by
          gcongr; rw [← h3]; exact h1.trans h2
      _ = K * Real.exp (α * M) * T.deltaIntegral w a t := by
          rw [show Real.exp (α * (t - τ)) * (K * Real.exp (α * M) * Real.exp (-α * (t - τ)) *
            T.deltaIntegral w a t) = (Real.exp (α * (t - τ)) * Real.exp (-α * (t - τ))) *
            (K * Real.exp (α * M) * T.deltaIntegral w a t) by ring, h4, one_mul]
  -- the initial term
  have hYa : Real.exp (α * (t - τ)) * (‖T.deltaExp (fun _ ↦ c) t a‖ * ‖Y a‖) ≤
      K * ‖Y τ‖ + K * Real.exp (α * M) * T.deltaIntegral w τ a := by
    have e0 : Real.exp (α * (t - τ)) * (‖T.deltaExp (fun _ ↦ c) t a‖ * ‖Y a‖) ≤
        K * Real.exp (α * (a - τ)) * ‖Y a‖ := by
      have := hexp a ha le_rfl hat
      calc _ ≤ Real.exp (α * (t - τ)) * (K * Real.exp (-α * (t - a)) * ‖Y a‖) := by gcongr
        _ = K * (Real.exp (α * (t - τ)) * Real.exp (-α * (t - a))) * ‖Y a‖ := by ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
    rcases hcase with rfl | ⟨r, hr, hτr, hrt, hr0, rfl⟩
    · simp only [sub_self, mul_zero, Real.exp_zero, mul_one, deltaIntegral_self] at e0 ⊢
      linarith
    · have hgc : T.IsRdContinuous (fun s ↦ c * Y s + g s) :=
        .of_continuousOn ((continuousOn_const.mul hY).add hg)
      have hadj := T.deltaIntegral_add_adjacent hgc hτ hr (T.sigma_mem hr)
      have hstep : Y (T.σ r) = Y r + T.μ r * (c * Y r + g r) := by
        have e1 := hint _ (T.sigma_mem hr) (hτr.trans (T.le_sigma r))
        have e2 := hint r hr hτr
        have e3 : T.deltaIntegral (fun s ↦ c * Y s + g s) τ (T.σ r) =
            T.deltaIntegral (fun s ↦ c * Y s + g s) τ r + T.μ r * (c * Y r + g r) := by
          rw [← hadj, T.deltaIntegral_sigma _ hr, Complex.real_smul]
        linear_combination e1 - e2 + e3
      have hYσ : Y (T.σ r) = T.μ r * g r := by
        rw [hstep]; linear_combination (Y r) * hr0
      have hwr : T.deltaIntegral w r (T.σ r) = T.μ r * w r := by
        rw [T.deltaIntegral_sigma _ hr, smul_eq_mul]
      have hsplit := T.deltaIntegral_add_adjacent hw hτ hr (T.sigma_mem hr)
      have hnn := hI0 τ hτ r hr hτr
      have hμ0 := T.mu_nonneg r
      have e5 : K * Real.exp (α * (T.σ r - τ)) * ‖Y (T.σ r)‖ ≤
          K * Real.exp (α * M) * (T.μ r * w r) := by
        rw [hYσ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ0]
        simp only [w]
        have : Real.exp (α * (T.σ r - τ)) ≤ Real.exp (α * M) * Real.exp (α * (r - τ)) := by
          rw [← Real.exp_add]; gcongr; rw [hσ r]; have := hM r hr; nlinarith
        calc K * Real.exp (α * (T.σ r - τ)) * (T.μ r * ‖g r‖)
            ≤ K * (Real.exp (α * M) * Real.exp (α * (r - τ))) * (T.μ r * ‖g r‖) := by gcongr
          _ = _ := by ring
      have : 0 ≤ K * ‖Y τ‖ := by positivity
      have : 0 ≤ K * Real.exp (α * M) := by positivity
      nlinarith
  rw [hvoc]
  have hsplit := T.deltaIntegral_add_adjacent hw hτ ha ht
  calc Real.exp (α * (t - τ)) * ‖T.deltaExp (fun _ ↦ c) t a * Y a +
        T.deltaIntegral (fun s ↦ T.deltaExp (fun _ ↦ c) t (T.σ s) * g s) a t‖
      ≤ Real.exp (α * (t - τ)) * (‖T.deltaExp (fun _ ↦ c) t a‖ * ‖Y a‖) +
        Real.exp (α * (t - τ)) *
          ‖T.deltaIntegral (fun s ↦ T.deltaExp (fun _ ↦ c) t (T.σ s) * g s) a t‖ := by
        rw [← mul_add, ← norm_mul]
        gcongr
        exact norm_add_le _ _
    _ ≤ (K * ‖Y τ‖ + K * Real.exp (α * M) * T.deltaIntegral w τ a) +
        K * Real.exp (α * M) * T.deltaIntegral w a t := add_le_add hYa hint_bd
    _ = _ := by rw [← hsplit]; ring

end TimeScale.Systems
