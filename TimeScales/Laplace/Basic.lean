/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.TaylorMonomials
public import TimeScales.SecondOrder.Annihilator

/-!
# The Laplace transform (Bohner & Peterson, §3.10, first part)

`T₀` is a time scale with `min T₀ = 0` and `sup T₀ = ∞`. For a regressive constant `z`,
`ℒ{x}(z) = ∫₀^∞ x(t) e_{⊖z}(σ(t), 0) Δt` (Definition 3.82), the improper integral being the
limit of `∫₀^b` as `b → ∞`.

## Main definitions

* `TimeScale.Laplace.IsT0 T`, `TimeScale.Laplace.HasLaplace T x z X` (`ℒ{x}(z) = X`),
  `TimeScale.Laplace.laplace T x z`.

## Main statements

* `TimeScale.Laplace.HasLaplace.linear` (Theorem 3.84),
  `TimeScale.Laplace.deltaExp_circleMinus_sigma` (Lemma 3.85),
  `TimeScale.Laplace.hasLaplace_one` (Example 3.86), `TimeScale.Laplace.HasLaplace.deltaDeriv`
  (Theorem 3.87),
  `TimeScale.Laplace.HasLaplace.deltaDeriv_two` (Exercise 3.88),
  `TimeScale.Laplace.HasLaplace.deltaIntegral`
  (Theorem 3.89), `TimeScale.Laplace.hasLaplace_taylorMono` (Theorem 3.90),
  `TimeScale.Laplace.hasLaplace_deltaExp`
  (Example 3.91), `TimeScale.Laplace.shifting` (Theorem 3.99, Exercise 3.100).

## Implementation notes

The book takes `x` regulated; we assume `x` rd-continuous, which is what TimeScales'
integration theory currently supports. The "suitable assumptions" of the book (limits such as
(3.52), (3.54), (3.55)) are explicit hypotheses.
Improper integrals and limits at infinity are taken along `t ∈ T` (`TimeScale.Laplace.atTopT`).
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.Laplace

open TimeScale TimeScale.SecondOrder

variable (T : TimeScale)

/-- `T` is a `T₀`: `0 ∈ T`, `T ⊆ [0, ∞)` and `T` is unbounded above. -/
structure IsT0 : Prop where
  zero_mem : (0 : ℝ) ∈ T
  nonneg : ∀ t ∈ T, 0 ≤ t
  not_bddAbove : ¬BddAbove (T : Set ℝ)

/-- The filter `b → ∞` along `b ∈ T`, used for improper integrals and limits at infinity. -/
def atTopT : Filter ℝ := atTop ⊓ 𝓟 (T : Set ℝ)

/-- The Laplace kernel `e_{⊖z}(σ(t), 0)`. -/
noncomputable def laplaceKernel (z : ℂ) (t : ℝ) : ℂ :=
  T.deltaExp (T.circleMinus (fun _ ↦ z)) (T.σ t) 0

/-- `ℒ{x}(z) = X`: `z` is regressive and `∫₀^b x(t) e_{⊖z}(σ(t), 0) Δt → X` as `b → ∞`
(Definition 3.82). -/
def HasLaplace (x : ℝ → ℂ) (z X : ℂ) : Prop :=
  T.IsRegressive (fun _ ↦ z) ∧
    Tendsto (fun b ↦ T.deltaIntegral (fun t ↦ x t * laplaceKernel T z t) 0 b) (atTopT T) (𝓝 X)

/-- **Definition 3.82.** The Laplace transform `ℒ{x}(z)` (a junk value outside `𝒟{x}`). -/
noncomputable def laplace (x : ℝ → ℂ) (z : ℂ) : ℂ :=
  limUnder (atTopT T) (fun b ↦ T.deltaIntegral (fun t ↦ x t * laplaceKernel T z t) 0 b)

variable {T}

/-! ### Auxiliary lemmas -/

theorem eventually_mem_atTopT : ∀ᶠ b in atTopT T, b ∈ T :=
  mem_inf_of_right (mem_principal_self _)

theorem IsT0.neBot (hT : IsT0 T) : (atTopT T).NeBot := by
  rw [atTopT, inf_principal_neBot_iff]
  intro U hU
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp hU
  obtain ⟨t, ht, hat⟩ := not_bddAbove_iff.mp hT.not_bddAbove a
  exact ⟨t, ha t hat.le, ht⟩

/-- On a `T₀` there is no maximum, so `T^κ = T`. -/
theorem IsT0.mem_kappa (hT : IsT0 T) {t : ℝ} (ht : t ∈ T) : t ∈ T.kappa :=
  ⟨ht, fun h ↦ hT.not_bddAbove ⟨t, h.1.2⟩⟩

theorem isRdContinuous_deltaExp {p : ℝ → ℂ} (hp : T.IsRegressive p) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    T.IsRdContinuous (fun t ↦ T.deltaExp p t t₀) :=
  IsRdContinuous.of_continuousOn (T.continuousOn_deltaExp hp ht₀)

theorem isRdContinuous_laplaceKernel (h0 : (0 : ℝ) ∈ T) {z : ℂ}
    (hz : T.IsRegressive (fun _ ↦ z)) : T.IsRdContinuous (laplaceKernel T z) :=
  (isRdContinuous_deltaExp hz.circleMinus h0).sigmaComp

theorem one_add_mu_mul_ne_zero_of_isRegressive {z : ℂ} (hz : T.IsRegressive (fun _ ↦ z))
    {t : ℝ} (ht : t ∈ T) : (1 : ℂ) + (T.μ t : ℂ) * z ≠ 0 := by
  have h := hz.one_add_mu_smul_ne_zero ht
  rwa [Complex.real_smul] at h

/-- The transform only depends on values on `T`. -/
theorem HasLaplace.congr {x y : ℝ → ℂ} {z X : ℂ} (h : HasLaplace T x z X)
    (hxy : ∀ t ∈ T, x t = y t) : HasLaplace T y z X :=
  ⟨h.1, Tendsto.congr (fun b ↦ T.deltaIntegral_congr_on (fun t ht ↦ by rw [hxy t ht]) 0 b) h.2⟩

/-- **Theorem 3.84 (Linearity).** -/
theorem HasLaplace.linear (hT : IsT0 T) {x y : ℝ → ℂ} {z X Y : ℂ} (hx : T.IsRdContinuous x)
    (hy : T.IsRdContinuous y) (hX : HasLaplace T x z X) (hY : HasLaplace T y z Y) (a b : ℂ) :
    HasLaplace T (fun t ↦ a * x t + b * y t) z (a * X + b * Y) := by
  refine ⟨hX.1, ?_⟩
  have hK := isRdContinuous_laplaceKernel hT.zero_mem hX.1
  refine ((hX.2.const_mul a).add (hY.2.const_mul b)).congr' ?_
  filter_upwards [eventually_mem_atTopT] with c hc
  rw [T.deltaIntegral_congr_on (f := fun t ↦ (a * x t + b * y t) * laplaceKernel T z t)
      (g := fun t ↦ a * (x t * laplaceKernel T z t) +
      b * (y t * laplaceKernel T z t)) (fun t _ ↦ by ring) 0 c,
    T.deltaIntegral_add ((hx.mul hK).const_mul a) ((hy.mul hK).const_mul b) hT.zero_mem hc,
    T.deltaIntegral_const_mul, T.deltaIntegral_const_mul]

/-- **Lemma 3.85.** For regressive `z`, `e_{⊖z}(σ(t), 0) = e_{⊖z}(t, 0) / (1 + μ(t) z)`, which
equals `-((⊖z)(t) / z) e_{⊖z}(t, 0)` when `z ≠ 0`. -/
theorem deltaExp_circleMinus_sigma {z : ℂ} (hz : T.IsRegressive (fun _ ↦ z)) (h0 : (0 : ℝ) ∈ T)
    {t : ℝ} (ht : t ∈ T) :
    laplaceKernel T z t = T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0 / (1 + (T.μ t : ℂ) * z) ∧
      (z ≠ 0 → laplaceKernel T z t =
        -(T.circleMinus (fun _ ↦ z) t / z) * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) := by
  have hne := one_add_mu_mul_ne_zero_of_isRegressive hz ht
  have hK : laplaceKernel T z t =
      T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0 / (1 + (T.μ t : ℂ) * z) := by
    have h1 := T.deltaExp_sigma hz.circleMinus ht h0
    have h2 := T.one_add_mu_smul_circleMinus (fun _ ↦ z) (hz.one_add_mu_smul_ne_zero ht)
    simp only [Complex.real_smul] at h1 h2
    rw [laplaceKernel, h1, h2, div_eq_inv_mul]
  refine ⟨hK, fun hz0 ↦ ?_⟩
  rw [hK]
  simp only [circleMinus, Complex.real_smul]
  field_simp

/-- The integration by parts identity behind Theorem 3.87:
`∫₀^b x^Δ e_{⊖z}(σ(t), 0) Δt = x(b) e_{⊖z}(b, 0) - x(0) + z ∫₀^b x e_{⊖z}(σ(t), 0) Δt`. -/
theorem deltaIntegral_deriv_mul_laplaceKernel (hT : IsT0 T) {x x' : ℝ → ℂ} {z : ℂ}
    (hz : T.IsRegressive (fun _ ↦ z)) (hx : ∀ t ∈ T, T.HasDeltaDerivAt x (x' t) t)
    (hx' : T.IsRdContinuous x') {b : ℝ} (hb : b ∈ T) :
    T.deltaIntegral (fun t ↦ x' t * laplaceKernel T z t) 0 b =
      x b * T.deltaExp (T.circleMinus (fun _ ↦ z)) b 0 - x 0 +
        z * T.deltaIntegral (fun t ↦ x t * laplaceKernel T z t) 0 b := by
  have hde : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (fun s ↦ T.deltaExp (T.circleMinus (fun _ ↦ z)) s 0)
      (T.circleMinus (fun _ ↦ z) t * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) t :=
    fun t ht ↦ T.hasDeltaDerivAt_deltaExp hz.circleMinus hT.zero_mem ht.1
  have hm : T.IsRdContinuous (fun t ↦ T.circleMinus (fun _ ↦ z) t *
      T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) :=
    hz.circleMinus.rdContinuous.mul (isRdContinuous_deltaExp hz.circleMinus hT.zero_mem)
  have hp := T.deltaIntegral_mul_deriv_sigma hm hx' hde (fun t ht ↦ hx t ht.1) hT.zero_mem hb
  have c1 : T.deltaIntegral (fun t ↦ x' t * laplaceKernel T z t) 0 b =
      T.deltaIntegral (fun t ↦ T.deltaExp (T.circleMinus (fun _ ↦ z)) (T.σ t) 0 * x' t) 0 b :=
    T.deltaIntegral_congr_on (fun t _ ↦ by rw [laplaceKernel]; ring) 0 b
  have c2 : T.deltaIntegral (fun t ↦ T.circleMinus (fun _ ↦ z) t *
      T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0 * x t) 0 b =
      -z * T.deltaIntegral (fun t ↦ x t * laplaceKernel T z t) 0 b := by
    rw [← T.deltaIntegral_const_mul]
    refine T.deltaIntegral_congr_on (fun t ht ↦ ?_) 0 b
    have hne := one_add_mu_mul_ne_zero_of_isRegressive hz ht
    rw [(deltaExp_circleMinus_sigma hz hT.zero_mem ht).1]
    simp only [circleMinus, Complex.real_smul]
    field_simp
  rw [c1, hp, c2, T.deltaExp_self]
  ring

/-- `(e_{α⊖z}(·, 0)/(α - z))^Δ = e_α(·, 0) e_{⊖z}(σ(·), 0)` (used in Example 3.91). -/
theorem hasDeltaDerivAt_deltaExp_circleSub (h0 : (0 : ℝ) ∈ T) {α z : ℂ}
    (hα : T.IsRegressive (fun _ ↦ α)) (hz : T.IsRegressive (fun _ ↦ z)) (hαz : α - z ≠ 0)
    {t : ℝ} (ht : t ∈ T) :
    T.HasDeltaDerivAt
      (fun s ↦ 1 / (α - z) * T.deltaExp (T.circleSub (fun _ ↦ α) (fun _ ↦ z)) s 0)
      (T.deltaExp (fun _ ↦ α) t 0 * laplaceKernel T z t) t := by
  convert (T.hasDeltaDerivAt_deltaExp (hα.circleSub hz) h0 ht).const_mul (1 / (α - z)) using 1
  have hne' := hz.one_add_mu_smul_ne_zero ht
  have hne'' := one_add_mu_mul_ne_zero_of_isRegressive hz ht
  have h1 := T.circleSub_apply (fun _ ↦ α) (fun _ ↦ z) hne'
  have h3 : T.deltaExp (T.circleSub (fun _ ↦ α) (fun _ ↦ z)) t 0 =
      T.deltaExp (fun _ ↦ α) t 0 * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0 :=
    T.deltaExp_circlePlus hα hz.circleMinus ht h0
  simp only [Complex.real_smul] at h1
  rw [h1, h3, (deltaExp_circleMinus_sigma hz h0 ht).1]
  field_simp

/-- **Example 3.86.** `ℒ{1}(z) = 1/z` for regressive `z ≠ 0` with
`e_{⊖z}(t, 0) → 0` as `t → ∞`. -/
theorem hasLaplace_one (hT : IsT0 T) {z : ℂ} (hz : T.IsRegressive (fun _ ↦ z)) (h0 : z ≠ 0)
    (hlim : Tendsto (fun t ↦ T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) (atTopT T) (𝓝 0)) :
    HasLaplace T (fun _ ↦ 1) z (1 / z) := by
  refine ⟨hz, ?_⟩
  have hF : ∀ t ∈ T.kappa, T.HasDeltaDerivAt
      (fun s ↦ -(1 / z) * T.deltaExp (T.circleMinus (fun _ ↦ z)) s 0)
      (1 * laplaceKernel T z t) t := fun t ht ↦ by
    convert (T.hasDeltaDerivAt_deltaExp hz.circleMinus hT.zero_mem ht.1).const_mul (-(1 / z))
      using 1
    rw [(deltaExp_circleMinus_sigma hz hT.zero_mem ht.1).2 h0]
    field_simp
  have hrd : T.IsRdContinuous (fun t ↦ 1 * laplaceKernel T z t) :=
    (isRdContinuous_const T 1).mul (isRdContinuous_laplaceKernel hT.zero_mem hz)
  have hl := (hlim.const_mul (-(1 / z))).sub_const
    (-(1 / z) * T.deltaExp (T.circleMinus (fun _ ↦ z)) 0 0)
  rw [T.deltaExp_self, mul_zero, mul_one, zero_sub, neg_neg] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_mem_atTopT] with b hb
  rw [T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrd hF hT.zero_mem hb]
  simp only [T.deltaExp_self, mul_one]

/-- **Theorem 3.87.** If `x^Δ` is rd-continuous and (3.52) `x(t) e_{⊖z}(t, 0) → 0` holds, then
`ℒ{x^Δ}(z) = z ℒ{x}(z) - x(0)`. -/
theorem HasLaplace.deltaDeriv (hT : IsT0 T) {x x' : ℝ → ℂ} {z X : ℂ}
    (hx : ∀ t ∈ T, T.HasDeltaDerivAt x (x' t) t) (hx' : T.IsRdContinuous x')
    (hX : HasLaplace T x z X)
    (hlim : Tendsto (fun t ↦ x t * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) (atTopT T) (𝓝 0)) :
    HasLaplace T x' z (z * X - x 0) := by
  have hz := hX.1
  have key := fun b (hb : b ∈ T) ↦ deltaIntegral_deriv_mul_laplaceKernel hT hz hx hx' hb
  refine ⟨hz, ?_⟩
  have hl := (hlim.sub_const (x 0)).add (hX.2.const_mul z)
  rw [zero_sub, neg_add_eq_sub] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_mem_atTopT] with b hb
  rw [key b hb]

/-- **Exercise 3.88.** Under suitable assumptions,
`ℒ{x^ΔΔ}(z) = z² ℒ{x}(z) - z x(0) - x^Δ(0)`. -/
theorem HasLaplace.deltaDeriv_two (hT : IsT0 T) {x x' x'' : ℝ → ℂ} {z X : ℂ}
    (hx : ∀ t ∈ T, T.HasDeltaDerivAt x (x' t) t) (hx' : ∀ t ∈ T, T.HasDeltaDerivAt x' (x'' t) t)
    (hx'' : T.IsRdContinuous x'') (hX : HasLaplace T x z X)
    (hlim : Tendsto (fun t ↦ x t * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) (atTopT T) (𝓝 0))
    (hlim' : Tendsto (fun t ↦ x' t * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) (atTopT T) (𝓝 0)) :
    HasLaplace T x'' z (z ^ 2 * X - z * x 0 - x' 0) := by
  have hx'c : T.IsRdContinuous x' :=
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt fun t ht ↦ hx' t ht.1)
  have h := (hX.deltaDeriv hT hx hx'c hlim).deltaDeriv hT hx' hx'' hlim'
  convert h using 1
  ring

/-- **Theorem 3.89.** If `X(t) = ∫₀^t x(τ) Δτ` and (3.54) holds, then
`ℒ{X}(z) = ℒ{x}(z) / z` for regressive `z ≠ 0`. -/
theorem HasLaplace.deltaIntegral (hT : IsT0 T) {x : ℝ → ℂ} {z Lx : ℂ}
    (hx : T.IsRdContinuous x) (h0 : z ≠ 0) (hX : HasLaplace T x z Lx)
    (hlim : Tendsto (fun t ↦ T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0 *
      T.deltaIntegral x 0 t) (atTopT T) (𝓝 0)) :
    HasLaplace T (fun t ↦ T.deltaIntegral x 0 t) z (Lx / z) := by
  have hz := hX.1
  have hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt
      (fun s ↦ -(1 / z) * T.deltaExp (T.circleMinus (fun _ ↦ z)) s 0) (laplaceKernel T z t) t :=
    fun t ht ↦ by
      convert (T.hasDeltaDerivAt_deltaExp hz.circleMinus hT.zero_mem ht.1).const_mul (-(1 / z))
        using 1
      rw [(deltaExp_circleMinus_sigma hz hT.zero_mem ht.1).2 h0]
      field_simp
  have hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (fun s ↦ T.deltaIntegral x 0 s) (x t) t :=
    fun t ht ↦ T.hasDeltaDerivAt_deltaIntegral hx hT.zero_mem ht.1
  have key : ∀ b ∈ T,
      T.deltaIntegral (fun t ↦ T.deltaIntegral x 0 t * laplaceKernel T z t) 0 b =
        -(1 / z) * (T.deltaExp (T.circleMinus (fun _ ↦ z)) b 0 * T.deltaIntegral x 0 b) +
          1 / z * T.deltaIntegral (fun t ↦ x t * laplaceKernel T z t) 0 b := by
    intro b hb
    have hp := T.deltaIntegral_mul_deriv hx (isRdContinuous_laplaceKernel hT.zero_mem hz) hdf hdg
      hT.zero_mem hb
    have c : T.deltaIntegral (fun t ↦ x t *
        (-(1 / z) * T.deltaExp (T.circleMinus (fun _ ↦ z)) (T.σ t) 0)) 0 b =
        -(1 / z) * T.deltaIntegral (fun t ↦ x t * laplaceKernel T z t) 0 b := by
      rw [← T.deltaIntegral_const_mul]
      exact T.deltaIntegral_congr_on (fun t _ ↦ by rw [laplaceKernel]; ring) 0 b
    rw [hp, c, T.deltaIntegral_self]
    ring
  refine ⟨hz, ?_⟩
  have hl := (hlim.const_mul (-(1 / z))).add (hX.2.const_mul (1 / z))
  rw [mul_zero, zero_add, one_div_mul_eq_div] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_mem_atTopT] with b hb
  rw [key b hb]

/-- **Theorem 3.90.** `ℒ{h_k(·, 0)}(z) = 1 / z^{k+1}`, for regressive `z ≠ 0` with
`h_i(t, 0) e_{⊖z}(t, 0) → 0` for `i ≤ k` (this is what the proof uses from (3.55)). -/
theorem hasLaplace_taylorMono (hT : IsT0 T) (k : ℕ) {z : ℂ} (hz : T.IsRegressive (fun _ ↦ z))
    (h0 : z ≠ 0) (hlim : ∀ i ≤ k, Tendsto (fun t ↦
      taylorMono T i t 0 * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) (atTopT T) (𝓝 0)) :
    HasLaplace T (fun t ↦ taylorMono T k t 0) z (1 / z ^ (k + 1)) := by
  induction k with
  | zero =>
    have h := hasLaplace_one hT hz h0 ((hlim 0 le_rfl).congr fun t ↦ one_mul _)
    convert h using 1
    · funext t
      rfl
    · simp
  | succ k ih =>
    have h := (ih fun i hi ↦ hlim i (hi.trans k.le_succ)).deltaIntegral hT
      (isRdContinuous_taylorMono k hT.zero_mem) h0
      ((hlim (k + 1) le_rfl).congr fun t ↦ mul_comm _ _)
    convert h using 1
    · funext t
      rfl
    · rw [pow_succ, div_div]

/-- **Example 3.91.** `ℒ{e_α(·, 0)}(z) = 1 / (z - α)` provided `e_{α⊖z}(t, 0) → 0`. -/
theorem hasLaplace_deltaExp (hT : IsT0 T) {α z : ℂ} (hα : T.IsRegressive (fun _ ↦ α))
    (hz : T.IsRegressive (fun _ ↦ z)) (hne : z ≠ α)
    (hlim : Tendsto (fun t ↦ T.deltaExp (T.circleSub (fun _ ↦ α) (fun _ ↦ z)) t 0) (atTopT T)
      (𝓝 0)) :
    HasLaplace T (fun t ↦ T.deltaExp (fun _ ↦ α) t 0) z (1 / (z - α)) := by
  have hs : T.IsRegressive (T.circleSub (fun _ ↦ α) (fun _ ↦ z)) := hα.circleSub hz
  have hαz : α - z ≠ 0 := sub_ne_zero.mpr hne.symm
  have hzα : z - α ≠ 0 := sub_ne_zero.mpr hne
  have hF : ∀ t ∈ T.kappa, T.HasDeltaDerivAt
      (fun s ↦ 1 / (α - z) * T.deltaExp (T.circleSub (fun _ ↦ α) (fun _ ↦ z)) s 0)
      (T.deltaExp (fun _ ↦ α) t 0 * laplaceKernel T z t) t := fun t ht ↦
    hasDeltaDerivAt_deltaExp_circleSub hT.zero_mem hα hz hαz ht.1
  refine ⟨hz, ?_⟩
  have hrd : T.IsRdContinuous (fun t ↦ T.deltaExp (fun _ ↦ α) t 0 * laplaceKernel T z t) :=
    (isRdContinuous_deltaExp hα hT.zero_mem).mul (isRdContinuous_laplaceKernel hT.zero_mem hz)
  have hl := (hlim.const_mul (1 / (α - z))).sub_const
    (1 / (α - z) * T.deltaExp (T.circleSub (fun _ ↦ α) (fun _ ↦ z)) 0 0)
  have e : 1 / (α - z) * 0 - 1 / (α - z) * 1 = 1 / (z - α) := by
    field_simp
    ring
  rw [T.deltaExp_self, e] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_mem_atTopT] with b hb
  rw [T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrd hF hT.zero_mem hb, T.deltaExp_self]

/-- The boundary hypotheses used for the shifting theorem: `ℒ{x}(z)` exists and
`x e_{⊖z}(·, 0)`, `x^Δ e_{⊖z}(·, 0)` tend to `0`. -/
def ShiftHyp (T : TimeScale) (x : ℝ → ℂ) (z : ℂ) : Prop :=
  (∃ X, HasLaplace T x z X) ∧
    Tendsto (fun t ↦ x t * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) (atTopT T) (𝓝 0) ∧
    Tendsto (fun t ↦ T.deltaDeriv x t * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) (atTopT T) (𝓝 0)

/-- The transform of `c₁ e_{λ₁}(·, 0) + c₂ e_{λ₂}(·, 0)` obtained, as in the book's proof of
Theorem 3.99, from the second order equation `x^ΔΔ - (λ₁ + λ₂) x^Δ + λ₁λ₂ x = 0` and
Exercise 3.88. -/
theorem hasLaplace_deltaExp_comb (hT : IsT0 T) {l₁ l₂ c₁ c₂ z s P a d : ℂ}
    (hl₁ : T.IsRegressive (fun _ ↦ l₁)) (hl₂ : T.IsRegressive (fun _ ↦ l₂))
    (hs : l₁ + l₂ = s) (hP : l₁ * l₂ = P) (ha : c₁ + c₂ = a) (hd : c₁ * l₁ + c₂ * l₂ = d)
    {x : ℝ → ℂ}
    (hx : ∀ t ∈ T, x t = c₁ * T.deltaExp (fun _ ↦ l₁) t 0 + c₂ * T.deltaExp (fun _ ↦ l₂) t 0)
    (hS : ShiftHyp T x z) (hD : z ^ 2 - s * z + P ≠ 0) :
    HasLaplace T x z (((z - s) * a + d) / (z ^ 2 - s * z + P)) := by
  subst hs hP ha hd
  obtain ⟨⟨X, hX⟩, hlim, hlim'⟩ := hS
  have h0 := hT.zero_mem
  have d₁ := fun t (ht : t ∈ T) ↦ T.hasDeltaDerivAt_deltaExp hl₁ h0 ht
  have d₂ := fun t (ht : t ∈ T) ↦ T.hasDeltaDerivAt_deltaExp hl₂ h0 ht
  have hx' : ∀ t ∈ T, T.HasDeltaDerivAt x (c₁ * l₁ * T.deltaExp (fun _ ↦ l₁) t 0 +
      c₂ * l₂ * T.deltaExp (fun _ ↦ l₂) t 0) t := fun t ht ↦ by
    have h := (((d₁ t ht).const_mul c₁).add ((d₂ t ht).const_mul c₂)).congr ht
      fun u hu ↦ (hx u hu).symm
    convert h using 1
    ring
  have hx'' : ∀ t ∈ T, T.HasDeltaDerivAt (fun u ↦ c₁ * l₁ * T.deltaExp (fun _ ↦ l₁) u 0 +
      c₂ * l₂ * T.deltaExp (fun _ ↦ l₂) u 0) (c₁ * l₁ ^ 2 * T.deltaExp (fun _ ↦ l₁) t 0 +
      c₂ * l₂ ^ 2 * T.deltaExp (fun _ ↦ l₂) t 0) t := fun t ht ↦ by
    convert ((d₁ t ht).const_mul (c₁ * l₁)).add ((d₂ t ht).const_mul (c₂ * l₂)) using 1
    ring
  have r₁ := isRdContinuous_deltaExp hl₁ h0
  have r₂ := isRdContinuous_deltaExp hl₂ h0
  have hrd : T.IsRdContinuous x :=
    ((r₁.const_mul c₁).add (r₂.const_mul c₂)).congr fun t ht ↦ (hx t ht).symm
  have hlim2 : Tendsto (fun t ↦ (c₁ * l₁ * T.deltaExp (fun _ ↦ l₁) t 0 +
      c₂ * l₂ * T.deltaExp (fun _ ↦ l₂) t 0) * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0)
      (atTopT T) (𝓝 0) := by
    refine hlim'.congr' ?_
    filter_upwards [eventually_mem_atTopT] with t ht
    rw [(hx' t ht).deltaDeriv_eq (hT.mem_kappa ht)]
  have L1 := hX.deltaDeriv hT hx' ((r₁.const_mul _).add (r₂.const_mul _)) hlim
  have L2 := L1.deltaDeriv hT hx'' ((r₁.const_mul _).add (r₂.const_mul _)) hlim2
  have L3 := (L1.linear hT ((r₁.const_mul _).add (r₂.const_mul _)) hrd hX (l₁ + l₂)
    (-(l₁ * l₂))).congr (y := fun u ↦ c₁ * l₁ ^ 2 * T.deltaExp (fun _ ↦ l₁) u 0 +
      c₂ * l₂ ^ 2 * T.deltaExp (fun _ ↦ l₂) u 0) fun t ht ↦ by
    rw [hx t ht]
    ring
  have := hT.neBot
  have huniq := tendsto_nhds_unique L2.2 L3.2
  rw [hx 0 h0] at huniq
  simp only [T.deltaExp_self] at huniq
  convert hX using 1
  rw [div_eq_iff hD]
  linear_combination -huniq

/-- **Theorem 3.99 (Shifting Theorem)** (Exercise 3.100 for (ii)–(iv)). For constants
`α, β` with `α, β ∈ ℛ` and `r = β/(1 + μα)`:
(i) `ℒ{e_α sin_r}(z) = β / ((z - α)² + β²)`, (ii) `ℒ{e_α cos_r}(z) = (z - α) / ((z - α)² + β²)`,
(iii) `ℒ{e_α sinh_r}(z) = β / ((z - α)² - β²)`, (iv) `ℒ{e_α cosh_r}(z) = (z - α) / ((z - α)² - β²)`,
under the boundary hypotheses `ShiftHyp`. -/
theorem shifting (hT : IsT0 T) {α β z : ℝ} (hα : T.IsRegressive (fun _ ↦ (α : ℂ)))
    (_hβ : T.IsRegressive (fun _ ↦ (β : ℂ))) (_hz : T.IsRegressive (fun _ ↦ (z : ℂ)))
    (hαβ : T.IsRegressive (fun _ ↦ (α : ℂ) + β)) (hαβ' : T.IsRegressive (fun _ ↦ (α : ℂ) - β)) :
    let r : ℝ → ℂ := fun t ↦ β / (1 + (T.μ t : ℂ) * α)
    let E : ℝ → ℂ := fun t ↦ T.deltaExp (fun _ ↦ (α : ℂ)) t 0
    (ShiftHyp T (fun t ↦ E t * sinΔ T r t 0) z → (z - α) ^ 2 + β ^ 2 ≠ 0 →
      HasLaplace T (fun t ↦ E t * sinΔ T r t 0) z (β / ((z - α) ^ 2 + β ^ 2))) ∧
    (ShiftHyp T (fun t ↦ E t * cosΔ T r t 0) z → (z - α) ^ 2 + β ^ 2 ≠ 0 →
      HasLaplace T (fun t ↦ E t * cosΔ T r t 0) z ((z - α) / ((z - α) ^ 2 + β ^ 2))) ∧
    (ShiftHyp T (fun t ↦ E t * sinhΔ T r t 0) z → (z - α) ^ 2 - β ^ 2 ≠ 0 →
      HasLaplace T (fun t ↦ E t * sinhΔ T r t 0) z (β / ((z - α) ^ 2 - β ^ 2))) ∧
    (ShiftHyp T (fun t ↦ E t * coshΔ T r t 0) z → (z - α) ^ 2 - β ^ 2 ≠ 0 →
      HasLaplace T (fun t ↦ E t * coshΔ T r t 0) z ((z - α) / ((z - α) ^ 2 - β ^ 2))) := by
  intro r E
  have h0 := hT.zero_mem
  have hrd : T.IsRdContinuous r :=
    isRdContinuous_div_one_add_mu (isRdContinuous_const T _) (isRdContinuous_const T _)
  have hr : ∀ u ∈ T, r u * (1 + (T.μ u : ℂ) * α) = β := fun u hu ↦
    div_mul_cancel₀ _ (one_add_mu_mul_ne_zero_of_isRegressive hα hu)
  have mul_e : ∀ {ρ : ℝ → ℂ} {k : ℂ}, T.IsRdContinuous ρ → T.IsRegressive (fun _ ↦ (α : ℂ) + k) →
      (∀ u ∈ T, ρ u * (1 + (T.μ u : ℂ) * α) = k) → ∀ t ∈ T,
        T.deltaExp ρ t 0 * E t = T.deltaExp (fun _ ↦ (α : ℂ) + k) t 0 :=
    fun hρ hk h t ht ↦ deltaExp_mul_deltaExp_const hρ hα hk h ht h0
  have hreg_im : ∀ w : ℂ, w.re = 0 → T.IsRegressive (fun _ ↦ (α : ℂ) + w) := fun w hw ↦
    ⟨isRdContinuous_const T _, fun t ht h ↦ hα.regressive t ht (by
      have h2 := congrArg Complex.re h
      simp only [Complex.real_smul, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, hw, Complex.zero_re] at h2
      rw [Complex.real_smul]
      apply Complex.ext <;> simp
      linarith)⟩
  have hI₁ := hreg_im (Complex.I * β) (by simp)
  have hI₂ := hreg_im (-Complex.I * β) (by simp)
  have hm : T.IsRegressive (fun _ ↦ (α : ℂ) + -β) := hαβ'.congr fun _ _ ↦ sub_eq_add_neg _ _
  have mI₁ := mul_e (hrd.const_mul Complex.I) hI₁ fun u hu ↦ by rw [mul_assoc, hr u hu]
  have mI₂ := mul_e (hrd.const_mul (-Complex.I)) hI₂ fun u hu ↦ by rw [mul_assoc, hr u hu]
  have mH₁ := mul_e hrd hαβ hr
  have mH₂ := mul_e (ρ := -r) hrd.neg hm fun u hu ↦ by rw [Pi.neg_apply, neg_mul, hr u hu]
  have hsI : (α + Complex.I * β) + (α + -Complex.I * β) = 2 * (α : ℂ) := by ring
  have hPI : (α + Complex.I * β) * (α + -Complex.I * β) = (α : ℂ) ^ 2 + β ^ 2 := by
    linear_combination (-(β : ℂ) ^ 2) * Complex.I_sq
  have hsH : ((α : ℂ) + β) + (α + -β) = 2 * (α : ℂ) := by ring
  have hPH : ((α : ℂ) + β) * (α + -β) = (α : ℂ) ^ 2 - β ^ 2 := by ring
  have hI0 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  refine ⟨fun hS hD ↦ ?_, fun hS hD ↦ ?_, fun hS hD ↦ ?_, fun hS hD ↦ ?_⟩
  · have hDc : ((z : ℂ) - α) ^ 2 + (β : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hD
    convert hasLaplace_deltaExp_comb hT hI₁ hI₂ hsI hPI (c₁ := 1 / (2 * Complex.I))
      (c₂ := -(1 / (2 * Complex.I))) (a := 0) (d := β) (by ring) (by field_simp; ring)
      (fun t ht ↦ by
        rw [sinΔ]
        linear_combination (1 / (2 * Complex.I)) * mI₁ t ht -
          (1 / (2 * Complex.I)) * mI₂ t ht) hS
      (fun h ↦ hDc (by linear_combination h)) using 1
    congr 1 <;> ring
  · have hDc : ((z : ℂ) - α) ^ 2 + (β : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hD
    convert hasLaplace_deltaExp_comb hT hI₁ hI₂ hsI hPI (c₁ := 1 / 2) (c₂ := 1 / 2) (a := 1)
      (d := α) (by ring) (by ring)
      (fun t ht ↦ by
        rw [cosΔ]
        linear_combination (1 / 2 : ℂ) * mI₁ t ht + (1 / 2 : ℂ) * mI₂ t ht) hS
      (fun h ↦ hDc (by linear_combination h)) using 1
    congr 1 <;> ring
  · have hDc : ((z : ℂ) - α) ^ 2 - (β : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hD
    convert hasLaplace_deltaExp_comb hT hαβ hm hsH hPH (c₁ := 1 / 2) (c₂ := -(1 / 2)) (a := 0)
      (d := β) (by ring) (by ring)
      (fun t ht ↦ by
        rw [sinhΔ]
        linear_combination (1 / 2 : ℂ) * mH₁ t ht - (1 / 2 : ℂ) * mH₂ t ht) hS
      (fun h ↦ hDc (by linear_combination h)) using 1
    congr 1 <;> ring
  · have hDc : ((z : ℂ) - α) ^ 2 - (β : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hD
    convert hasLaplace_deltaExp_comb hT hαβ hm hsH hPH (c₁ := 1 / 2) (c₂ := 1 / 2) (a := 1)
      (d := α) (by ring) (by ring)
      (fun t ht ↦ by
        rw [coshΔ]
        linear_combination (1 / 2 : ℂ) * mH₁ t ht + (1 / 2 : ℂ) * mH₂ t ht) hS
      (fun h ↦ hDc (by linear_combination h)) using 1
    congr 1 <;> ring

end TimeScale.Laplace
