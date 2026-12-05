/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.Existence

/-!
# Wronskians, the Lagrange identity and Abel's formula (Bohner & Peterson, §4.1)

## Main definitions

* `TimeScale.SelfAdjoint.wronskian T x y`: `W(x, y) = x y^Δ - x^Δ y` (Definition 4.27).
* `TimeScale.SelfAdjoint.lagrangeBracket T p x y`: `{x; y} = p W(x, y)` (Definition 4.29).

## Main statements

* `TimeScale.SelfAdjoint.wronskian_eq_sigma` (Lemma 4.28).
* `TimeScale.SelfAdjoint.lagrange_identity` (Theorem 4.30).
* `TimeScale.SelfAdjoint.abel` (Corollary 4.31),
  `TimeScale.SelfAdjoint.wronskian_eq_zero_or_ne_zero` (Corollary 4.32).
* `TimeScale.SelfAdjoint.green_identity` (Theorem 4.94, Green's theorem, for general `p`; §4.5 uses
  `p = 1`).

## Implementation notes

The Wronskian is a real-valued function of `t`; it is evaluated on `T^κ`, where `x^Δ`, `y^Δ`
are defined. This is a separate definition from `TimeScale.SecondOrder.wronskian`, which is
complex-valued.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

variable (T : TimeScale)

/-- **Definition 4.27.** The Wronskian `W(x, y)(t) = x(t) y^Δ(t) - x^Δ(t) y(t)`. -/
noncomputable def wronskian (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t * T.deltaDeriv y t - T.deltaDeriv x t * y t

/-- **Definition 4.29.** The Lagrange bracket `{x; y}(t) = p(t) W(x, y)(t)`. -/
noncomputable def lagrangeBracket (p x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  p t * wronskian T x y t

variable {T}

/-- **Lemma 4.28.** `W(x, y) = x^σ y^Δ - x^Δ y^σ` on `T^κ`. -/
theorem wronskian_eq_sigma {x y : ℝ → ℝ} {t : ℝ} (ht : t ∈ T.kappa)
    (hx : T.DeltaDifferentiableAt x t) (hy : T.DeltaDifferentiableAt y t) :
    wronskian T x y t = x (T.σ t) * T.deltaDeriv y t - T.deltaDeriv x t * y (T.σ t) := by
  have ex := hx.hasDeltaDerivAt.apply_sigma (T.kappa_subset ht)
  have ey := hy.hasDeltaDerivAt.apply_sigma (T.kappa_subset ht)
  rw [smul_eq_mul] at ex ey
  rw [wronskian, ex, ey]
  ring

/-- The Lagrange bracket in terms of quasi-derivatives: `{x; y} = x (p y^Δ) - (p x^Δ) y`. -/
theorem lagrangeBracket_eq (p x y : ℝ → ℝ) (t : ℝ) :
    lagrangeBracket T p x y t = x t * quasiDeriv T p y t - quasiDeriv T p x t * y t := by
  simp only [lagrangeBracket, wronskian, quasiDeriv]
  ring

/-- **Theorem 4.30** (Lagrange identity). For `x, y ∈ 𝔻`,
`x^σ Ly - y^σ Lx = {x; y}^Δ` on `T^{κ²}`. -/
theorem lagrange_identity {p q x y : ℝ → ℝ} (hx : IsInD T p x) (hy : IsInD T p y) {t : ℝ}
    (ht : t ∈ kappa2 T) :
    T.HasDeltaDerivAt (lagrangeBracket T p x y)
      (x (T.σ t) * L T p q y t - y (T.σ t) * L T p q x t) t := by
  have htT : t ∈ T := T.kappa_subset ht.1
  have e : lagrangeBracket T p x y =
      fun s ↦ x s * quasiDeriv T p y s - quasiDeriv T p x s * y s :=
    funext fun s ↦ lagrangeBracket_eq p x y s
  rw [e]
  have h1 := (hx.1 t ht.1).hasDeltaDerivAt.mul (hy.3 t ht).hasDeltaDerivAt htT
  have h2 := (hx.3 t ht).hasDeltaDerivAt.mul' (hy.1 t ht.1).hasDeltaDerivAt htT
  convert h1.sub h2 using 1
  simp only [L, quasiDeriv]
  ring

/-- The Lagrange bracket is continuous within `T` at points of `T^κ`. -/
theorem continuousWithinAt_lagrangeBracket {p x y : ℝ → ℝ} (hx : IsInD T p x)
    (hy : IsInD T p y) {t : ℝ} (ht : t ∈ T.kappa) :
    ContinuousWithinAt (lagrangeBracket T p x y) (T : Set ℝ) t := by
  have e : lagrangeBracket T p x y =
      fun s ↦ x s * quasiDeriv T p y s - quasiDeriv T p x s * y s :=
    funext fun s ↦ lagrangeBracket_eq p x y s
  rw [e]
  have htT := T.kappa_subset ht
  exact (((hx.1 t ht).hasDeltaDerivAt.continuousWithinAt htT).mul
    (continuousWithinAt_quasiDeriv hy ht)).sub
    ((continuousWithinAt_quasiDeriv hx ht).mul
      ((hy.1 t ht).hasDeltaDerivAt.continuousWithinAt htT))

/-- A function with `Δ`-derivative `0` on `[s, t)` and continuous at `t` takes the same value
at `s` and `t`. -/
theorem eq_of_hasDeltaDerivAt_zero_Ico {F : ℝ → ℝ} {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T)
    (hst : s ≤ t) (hF : ∀ r ∈ T, s ≤ r → r < t → T.HasDeltaDerivAt F 0 r)
    (hc : ContinuousWithinAt F (T : Set ℝ) t) : F t = F s := by
  have h := T.norm_sub_le_of_hasDeltaDerivAt (f := F) (M := 0) hs ht hst
    (fun r hr hsr hrt ↦ ⟨0, hF r hr hsr hrt, by simp⟩) (fun _ ↦ hc)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-- **Corollary 4.31**, bracket form: `{x; y}(t) = {x; y}(s)` for `s, t ∈ T^κ`. -/
theorem lagrangeBracket_const {p q x y : ℝ → ℝ} (_hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q 0 x) (hy : IsSolution T p q 0 y) {s t : ℝ} (hs : s ∈ T.kappa)
    (ht : t ∈ T.kappa) : lagrangeBracket T p x y t = lagrangeBracket T p x y s := by
  have key : ∀ s t : ℝ, s ∈ T.kappa → t ∈ T.kappa → s ≤ t →
      lagrangeBracket T p x y t = lagrangeBracket T p x y s := by
    intro s t hs ht hst
    refine eq_of_hasDeltaDerivAt_zero_Ico (T.kappa_subset hs) (T.kappa_subset ht) hst
      (fun r hr _ hrt ↦ ?_) (continuousWithinAt_lagrangeBracket hx.1 hy.1 ht)
    have hr2 := mem_kappa2_of_lt hr ht hrt
    have h := lagrange_identity (q := q) hx.1 hy.1 hr2
    rw [hx.2 r hr2, hy.2 r hr2] at h
    simpa using h
  rcases le_total s t with h | h
  · exact key s t hs ht h
  · exact (key t s ht hs h).symm

/-- **Corollary 4.31** (Abel's formula). If `x` and `y` solve (4.1), then `p W(x, y)` is
constant on `T^κ`, i.e. `W(x, y)(t) = C / p(t)`. -/
theorem abel {p q x y : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hx : IsSolution T p q 0 x)
    (hy : IsSolution T p q 0 y) :
    ∃ C : ℝ, ∀ t ∈ T.kappa, wronskian T x y t = C / p t := by
  by_cases hT : T.kappa.Nonempty
  · obtain ⟨s, hs⟩ := hT
    refine ⟨lagrangeBracket T p x y s, fun t ht ↦ ?_⟩
    have hp := hyp.ne_zero t (T.kappa_subset ht)
    rw [← lagrangeBracket_const hyp hx hy hs ht, lagrangeBracket]
    field_simp
  · exact ⟨0, fun t ht ↦ absurd ⟨t, ht⟩ hT⟩

/-- **Corollary 4.32.** If `x` and `y` solve (4.1), then either `W(x, y) = 0` on all of `T^κ`
or `W(x, y) ≠ 0` on all of `T^κ`. -/
theorem wronskian_eq_zero_or_ne_zero {p q x y : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q 0 x) (hy : IsSolution T p q 0 y) :
    (∀ t ∈ T.kappa, wronskian T x y t = 0) ∨ (∀ t ∈ T.kappa, wronskian T x y t ≠ 0) := by
  obtain ⟨C, hC⟩ := abel hyp hx hy
  by_cases h0 : C = 0
  · left; intro t ht; rw [hC t ht, h0, zero_div]
  · right; intro t ht
    rw [hC t ht]
    exact div_ne_zero h0 (hyp.ne_zero t (T.kappa_subset ht))

/-- If `x` and `y` solve (4.1) and `W(x, y) ≠ 0` on `T^κ`, every solution is a linear
combination of `x` and `y`. -/
theorem IsSolution.eq_linear_comb {p q x y z : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q 0 x) (hy : IsSolution T p q 0 y)
    (hW : ∀ t ∈ T.kappa, wronskian T x y t ≠ 0) (hz : IsSolution T p q 0 z)
    (hT : T.kappa.Nonempty) :
    ∃ c₁ c₂ : ℝ, ∀ t ∈ T, z t = c₁ * x t + c₂ * y t := by
  obtain ⟨t₀, ht₀⟩ := hT
  have hW0 := hW t₀ ht₀
  simp only [wronskian] at hW0
  set W := x t₀ * T.deltaDeriv y t₀ - T.deltaDeriv x t₀ * y t₀
  refine ⟨(z t₀ * T.deltaDeriv y t₀ - T.deltaDeriv z t₀ * y t₀) / W,
    (x t₀ * T.deltaDeriv z t₀ - T.deltaDeriv x t₀ * z t₀) / W, fun t ht ↦ ?_⟩
  refine hz.eq_of_initial hyp (hx.linear_comb hy _ _) ht₀ ?_ ?_ t ht
  · field_simp
    ring
  · rw [(hasDeltaDerivAt_linear_comb (hx.1.1 t₀ ht₀) (hy.1.1 t₀ ht₀) _ _).deltaDeriv_eq ht₀]
    field_simp
    ring

/-- Two functions agreeing on `T ∩ [a, b)` have the same integral over `[a, b)`. -/
theorem deltaIntegral_congr_Ico {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ T, a ≤ t → t < b → f t = g t) :
    T.deltaIntegral f a b = T.deltaIntegral g a b := by
  rw [T.deltaIntegral_of_le f hab, T.deltaIntegral_of_le g hab]
  refine MeasureTheory.setIntegral_congr_ae measurableSet_Ico ?_
  filter_upwards [T.ae_mem_deltaMeasure] with t ht htI
  exact h t ht htI.1 htI.2

/-- Fundamental theorem of calculus on `[a, b]`: if `F^Δ = h` on `[a, b)` with `h ∈ C_rd`, and
`F` is continuous at `b`, then `∫_a^b h Δt = F(b) - F(a)`. -/
theorem deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico {F h : ℝ → ℝ} (hh : T.IsRdContinuous h)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hF : ∀ r ∈ T, a ≤ r → r < b → T.HasDeltaDerivAt F (h r) r)
    (hc : ContinuousWithinAt F (T : Set ℝ) b) :
    T.deltaIntegral h a b = F b - F a := by
  have hG := eq_of_hasDeltaDerivAt_zero_Ico (F := fun r ↦ F r - T.deltaIntegral h a r) ha hb hab
    (fun r hr har hrb ↦ by
      simpa using (hF r hr har hrb).sub (T.hasDeltaDerivAt_deltaIntegral hh ha hr))
    (hc.sub ((T.hasDeltaDerivAt_deltaIntegral hh ha hb).continuousWithinAt hb))
  simp only [T.deltaIntegral_self, sub_zero] at hG
  linarith

/-- **Theorem 4.94** (Green's theorem). For `x, y ∈ 𝔻` and `a ≤ b` in `T` with
`[a, b) ⊆ T^{κ²}`, `∫_a^b (x^σ Ly - y^σ Lx) Δt = {x; y}(b) - {x; y}(a)`. -/
theorem green_identity {p q x y : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hx : IsInD T p x)
    (hy : IsInD T p y) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T.kappa) (hab : a ≤ b)
    (hsub : ∀ t ∈ T, a ≤ t → t < b → t ∈ kappa2 T) :
    T.deltaIntegral (fun t ↦ x (T.σ t) * L T p q y t - y (T.σ t) * L T p q x t) a b =
      lagrangeBracket T p x y b - lagrangeBracket T p x y a := by
  obtain ⟨gx, hgx, hgx'⟩ := hx.4
  obtain ⟨gy, hgy, hgy'⟩ := hy.4
  have hcx : ContinuousOn x (T : Set ℝ) :=
    T.continuousOn_of_hasDeltaDerivAt (fun t ht ↦ (hx.1 t ht).hasDeltaDerivAt)
  have hcy : ContinuousOn y (T : Set ℝ) :=
    T.continuousOn_of_hasDeltaDerivAt (fun t ht ↦ (hy.1 t ht).hasDeltaDerivAt)
  have hxσ : T.IsRdContinuous (fun t ↦ x (T.σ t)) :=
    (IsRdContinuous.of_continuousOn hcx).sigmaComp
  have hyσ : T.IsRdContinuous (fun t ↦ y (T.σ t)) :=
    (IsRdContinuous.of_continuousOn hcy).sigmaComp
  set h := fun t ↦ x (T.σ t) * (gy t + q t * y (T.σ t)) - y (T.σ t) * (gx t + q t * x (T.σ t))
  have hh : T.IsRdContinuous h :=
    (hxσ.mul (hgy.add (hyp.rdContinuous_q.mul hyσ))).sub
      (hyσ.mul (hgx.add (hyp.rdContinuous_q.mul hxσ)))
  have hbT := T.kappa_subset hb
  rw [deltaIntegral_congr_Ico hab (g := h) fun t ht hat htb ↦ by
    have := hsub t ht hat htb
    simp only [h, L, hgx' t this, hgy' t this]]
  refine deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico hh ha hbT hab (fun r hr har hrb ↦ ?_)
    (continuousWithinAt_lagrangeBracket hx hy hb)
  have hr2 := hsub r hr har hrb
  convert lagrange_identity (q := q) hx hy hr2 using 1
  simp only [h, L, hgx' r hr2, hgy' r hr2]

end TimeScale.SelfAdjoint
