/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.Lagrange

/-!
# The Cauchy function and the variation of constants formula (Bohner & Peterson, §4.1)

## Main definitions

* `TimeScale.SelfAdjoint.IsCauchyFunction T p q K` (Definition 4.21).
* `TimeScale.SelfAdjoint.cauchyFormula T p u v` : the right-hand side of (4.15).

## Main statements

* `TimeScale.SelfAdjoint.isCauchyFunction_integral_inv` (Example 4.22, Exercise 4.23),
  `TimeScale.SelfAdjoint.isCauchyFunction_sub_sigma` (Example 4.22, `p = 1`).
* `TimeScale.SelfAdjoint.variationOfConstants` (Theorem 4.24).
* `TimeScale.SelfAdjoint.comparison_ivp` (Theorem 4.26).
* `TimeScale.SelfAdjoint.isCauchyFunction_cauchyFormula`,
  `TimeScale.SelfAdjoint.IsCauchyFunction.eq_cauchyFormula`
  (Theorem 4.33).
* `TimeScale.SelfAdjoint.exists_isCauchyFunction`, `TimeScale.SelfAdjoint.IsCauchyFunction.unique`.
* `TimeScale.SelfAdjoint.fundamental_integral_inv` (Exercise 4.34).

## Implementation notes

The book defines `x(t, s)` for `s ∈ T^{κ²}`. In the variation of constants formula
`x(t) = ∫_a^t x(t, s) f(s) Δs` the parameter `s` runs over `[a, t)`, which for `t = max T`
(left-scattered) contains `s = ρ(t) ∉ T^{κ²}`, and `x(t, ρ(t)) f(ρ(t))` contributes to `x(t)`.
We therefore define `x(·, s)` for every `s ∈ T^κ`: it solves (4.1) and `x(σ(s), s) = 0`, and
`x^Δ(σ(s), s) = 1 / p(σ(s))` is required when `σ(s) ∈ T^κ` (that is, `s ∈ T^{κ²}`).

The book proves Theorem 4.24 with the Leibniz rule (Theorem 1.117). We prove it from
Theorem 4.33, `x(t, s) = (u(σ(s)) v(t) - v(σ(s)) u(t)) / C` with `C = p W(u, v)` constant,
which reduces it to the product rule; this avoids regularity questions for `x(t, s)` in `s`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

variable (T : TimeScale)

/-- **Definition 4.21.** `K` is the Cauchy function of (4.1): for each `s ∈ T^κ`, `K(·, s)`
solves `Lx = 0` with `K(σ(s), s) = 0` and, if `σ(s) ∈ T^κ`, `K^Δ(σ(s), s) = 1 / p(σ(s))`. -/
def IsCauchyFunction (p q : ℝ → ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ s ∈ T.kappa, IsSolution T p q 0 (fun t ↦ K t s) ∧ K (T.σ s) s = 0 ∧
    (T.σ s ∈ T.kappa → T.deltaDeriv (fun t ↦ K t s) (T.σ s) = 1 / p (T.σ s))

/-- The right-hand side of (4.15),
`x(t, s) = (u(σ(s)) v(t) - v(σ(s)) u(t)) / (p(s) [u(s) v^Δ(s) - u^Δ(s) v(s)])`. -/
noncomputable def cauchyFormula (p u v : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (u (T.σ s) * v t - v (T.σ s) * u t) / (p s * wronskian T u v s)

variable {T}

/-- Changing a solution off `T` gives a solution with the same `Δ`-derivative on `T^κ`. -/
theorem IsSolution.congr {p q f x y : ℝ → ℝ} (hx : IsSolution T p q f x)
    (h : ∀ t ∈ T, x t = y t) :
    IsSolution T p q f y ∧ ∀ t ∈ T.kappa, T.deltaDeriv y t = T.deltaDeriv x t := by
  have hd : ∀ t ∈ T.kappa, T.HasDeltaDerivAt y (T.deltaDeriv x t) t := fun t ht ↦
    (hx.1.1 t ht).hasDeltaDerivAt.congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin] with s hs using h s hs)
      (h _ (T.sigma_mem (T.kappa_subset ht)))
  have hD : ∀ t ∈ T.kappa, T.deltaDeriv y t = T.deltaDeriv x t := fun t ht ↦
    (hd t ht).deltaDeriv_eq ht
  have hq : ∀ t ∈ T.kappa, quasiDeriv T p x t = quasiDeriv T p y t := fun t ht ↦ by
    simp only [quasiDeriv, hD t ht]
  have hq' : ∀ t ∈ kappa2 T,
      T.HasDeltaDerivAt (quasiDeriv T p y) (T.deltaDeriv (quasiDeriv T p x) t) t :=
    fun t ht ↦ (hx.1.3 t ht).hasDeltaDerivAt.congr_kappa_real ht hq
  obtain ⟨g, hg, hg'⟩ := hx.1.4
  refine ⟨⟨⟨fun t ht ↦ (hd t ht).deltaDifferentiableAt,
    hx.1.2.congr (fun t ht ↦ (hq t ht).symm), fun t ht ↦ (hq' t ht).deltaDifferentiableAt,
    ⟨g, hg, fun t ht ↦ by rw [(hq' t ht).deltaDeriv_eq ht.1, hg' t ht]⟩⟩, fun t ht ↦ ?_⟩, hD⟩
  rw [← hx.2 t ht]
  simp only [L]
  rw [(hq' t ht).deltaDeriv_eq ht.1, h _ (T.sigma_mem (T.kappa_subset ht.1))]

/-- A function whose quasi-derivative is constant on `T^κ` solves `(p x^Δ)^Δ = 0`. -/
theorem isSolution_of_quasiDeriv_eq_const {p x : ℝ → ℝ} (c : ℝ)
    (hx : ∀ t ∈ T.kappa, T.DeltaDifferentiableAt x t)
    (hc : ∀ t ∈ T.kappa, quasiDeriv T p x t = c) : IsSolution T p 0 0 x := by
  have hq : ∀ t ∈ kappa2 T, T.HasDeltaDerivAt (quasiDeriv T p x) 0 t := fun t ht ↦
    (hasDeltaDerivAt_const T c t).congr_kappa_real ht (fun s hs ↦ (hc s hs).symm)
  refine ⟨⟨hx, continuousOn_const.congr hc, fun t ht ↦ (hq t ht).deltaDifferentiableAt,
    ⟨fun _ ↦ 0, isRdContinuous_const T (0 : ℝ), fun t ht ↦ (hq t ht).deltaDeriv_eq ht.1⟩⟩,
    fun t ht ↦ ?_⟩
  simp [L, (hq t ht).deltaDeriv_eq ht.1]

/-- A fundamental system normalized at `a ∈ T^κ`: `u(a) = 1`, `u^Δ(a) = 0`, `v(a) = 0`,
`v^Δ(a) = 1`, with `p W(u, v) = p(a)` on `T^κ`. -/
theorem exists_fundamental {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) {a : ℝ}
    (ha : a ∈ T.kappa) :
    ∃ u v : ℝ → ℝ, IsSolution T p q 0 u ∧ IsSolution T p q 0 v ∧ u a = 1 ∧
      T.deltaDeriv u a = 0 ∧ v a = 0 ∧ T.deltaDeriv v a = 1 ∧
      ∀ s ∈ T.kappa, p s * wronskian T u v s = p a := by
  have h0 : T.IsRdContinuous (0 : ℝ → ℝ) := isRdContinuous_const T (0 : ℝ)
  obtain ⟨u, hu, hu0, hu1⟩ := exists_isSolution hyp h0 ha 1 0
  obtain ⟨v, hv, hv0, hv1⟩ := exists_isSolution hyp h0 ha 0 1
  refine ⟨u, v, hu, hv, hu0, hu1, hv0, hv1, fun s hs ↦ ?_⟩
  have h := lagrangeBracket_const hyp hu hv ha hs
  simp only [lagrangeBracket, wronskian, hu0, hu1, hv0, hv1] at h ⊢
  rw [h]
  ring

/-- **Theorem 4.33.** If `u` and `v` are linearly independent solutions of (4.1), then (4.15)
is the Cauchy function of (4.1). -/
theorem isCauchyFunction_cauchyFormula {p q u v : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hu : IsSolution T p q 0 u) (hv : IsSolution T p q 0 v)
    (hW : ∀ t ∈ T.kappa, wronskian T u v t ≠ 0) :
    IsCauchyFunction T p q (cauchyFormula T p u v) := by
  intro s hs
  have hσT := T.sigma_mem (T.kappa_subset hs)
  have e : (fun t ↦ cauchyFormula T p u v t s) = fun t ↦
      (u (T.σ s) / (p s * wronskian T u v s)) * v t +
        (-v (T.σ s) / (p s * wronskian T u v s)) * u t := by
    funext t
    simp only [cauchyFormula]
    ring
  refine ⟨by rw [e]; exact hv.linear_comb hu _ _, by simp only [cauchyFormula]; ring,
    fun h ↦ ?_⟩
  rw [e, (hasDeltaDerivAt_linear_comb (hv.1.1 _ h) (hu.1.1 _ h) _ _).deltaDeriv_eq h]
  have hb := lagrangeBracket_const hyp hu hv hs h
  simp only [lagrangeBracket] at hb
  have hW1 := hW _ h
  have hp1 := hyp.ne_zero _ hσT
  rw [← hb]
  simp only [wronskian] at hW1 ⊢
  field_simp
  ring

/-- Uniqueness of the Cauchy function (by Theorem 4.5), where it is determined: for
`s ∈ T^{κ²}` on all of `T`, and for any `s ∈ T^κ` at `t ≥ σ(s)`. -/
theorem IsCauchyFunction.unique {p q : ℝ → ℝ} {K K' : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hK : IsCauchyFunction T p q K) (hK' : IsCauchyFunction T p q K') {s : ℝ} (hs : s ∈ T.kappa)
    {t : ℝ} (ht : t ∈ T) (hst : s ∈ kappa2 T ∨ T.σ s ≤ t) : K t s = K' t s := by
  obtain ⟨h1, h2, h3⟩ := hK s hs
  obtain ⟨h1', h2', h3'⟩ := hK' s hs
  by_cases hσ : T.σ s ∈ T.kappa
  · exact h1.eq_of_initial hyp h1' hσ (h2.trans h2'.symm) ((h3 hσ).trans (h3' hσ).symm) t ht
  · have hst' : T.σ s ≤ t := hst.resolve_left (fun h ↦ hσ h.2)
    have e : t = T.σ s := by
      by_contra hne
      exact hσ (T.mem_kappa_of_lt (T.sigma_mem (T.kappa_subset hs)) ht
        (lt_of_le_of_ne hst' (Ne.symm hne)))
    rw [e, h2, h2']

/-- **Theorem 4.33** (uniqueness form). Every Cauchy function is given by (4.15). -/
theorem IsCauchyFunction.eq_cauchyFormula {p q u v : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hyp : SelfAdjointHyp T p q) (hK : IsCauchyFunction T p q K)
    (hu : IsSolution T p q 0 u) (hv : IsSolution T p q 0 v)
    (hW : ∀ t ∈ T.kappa, wronskian T u v t ≠ 0) {s : ℝ} (hs : s ∈ T.kappa) {t : ℝ} (ht : t ∈ T)
    (hst : s ∈ kappa2 T ∨ T.σ s ≤ t) :
    K t s = cauchyFormula T p u v t s :=
  hK.unique hyp (isCauchyFunction_cauchyFormula hyp hu hv hW) hs ht hst

/-- The Cauchy function exists (by Theorem 4.5 and Theorem 4.33). -/
theorem exists_isCauchyFunction {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) :
    ∃ K, IsCauchyFunction T p q K := by
  by_cases hT : T.kappa.Nonempty
  · obtain ⟨a, ha⟩ := hT
    obtain ⟨u, v, hu, hv, -, -, -, -, hC⟩ := exists_fundamental hyp ha
    refine ⟨_, isCauchyFunction_cauchyFormula hyp hu hv fun t ht h0 ↦ ?_⟩
    have := hC t ht
    rw [h0, mul_zero] at this
    exact hyp.ne_zero a (T.kappa_subset ha) this.symm
  · exact ⟨0, fun s hs ↦ absurd ⟨s, hs⟩ hT⟩

/-- **Exercise 4.34.** For `a ∈ T`, `u = 1` and `v(t) = ∫_a^t Δτ / p(τ)` are linearly
independent solutions of `(p x^Δ)^Δ = 0`. -/
theorem fundamental_integral_inv {p : ℝ → ℝ} (hyp : SelfAdjointHyp T p 0) {a : ℝ} (ha : a ∈ T) :
    IsSolution T p 0 0 (fun _ ↦ 1) ∧
      IsSolution T p 0 0 (fun t ↦ T.deltaIntegral (fun τ ↦ 1 / p τ) a t) ∧
      ∀ t ∈ T.kappa,
        wronskian T (fun _ ↦ 1) (fun t ↦ T.deltaIntegral (fun τ ↦ 1 / p τ) a t) t ≠ 0 := by
  have hrd : T.IsRdContinuous (fun τ ↦ 1 / p τ) := by
    simpa only [one_div] using hyp.rdContinuous_inv_p
  have hv : ∀ t ∈ T, T.HasDeltaDerivAt (fun t ↦ T.deltaIntegral (fun τ ↦ 1 / p τ) a t)
      (1 / p t) t := fun t ht ↦ T.hasDeltaDerivAt_deltaIntegral hrd ha ht
  have h1 : ∀ t ∈ T.kappa, T.deltaDeriv (fun _ : ℝ ↦ (1 : ℝ)) t = 0 := fun t ht ↦
    (hasDeltaDerivAt_const T (1 : ℝ) t).deltaDeriv_eq ht
  refine ⟨isSolution_of_quasiDeriv_eq_const 0
      (fun t _ ↦ (hasDeltaDerivAt_const T (1 : ℝ) t).deltaDifferentiableAt)
      (fun t ht ↦ by simp [quasiDeriv, h1 t ht]),
    isSolution_of_quasiDeriv_eq_const 1
      (fun t ht ↦ (hv t (T.kappa_subset ht)).deltaDifferentiableAt) (fun t ht ↦ ?_),
    fun t ht ↦ ?_⟩
  · have := hyp.ne_zero t (T.kappa_subset ht)
    rw [quasiDeriv, (hv t (T.kappa_subset ht)).deltaDeriv_eq ht]
    field_simp
  · have := hyp.ne_zero t (T.kappa_subset ht)
    rw [wronskian, h1 t ht, (hv t (T.kappa_subset ht)).deltaDeriv_eq ht]
    simpa using this

/-- **Example 4.22** (Exercise 4.23). If `q = 0`, the Cauchy function of `(p x^Δ)^Δ = 0` is
`x(t, s) = ∫_{σ(s)}^t Δτ / p(τ)`. -/
theorem isCauchyFunction_integral_inv {p : ℝ → ℝ} (hyp : SelfAdjointHyp T p 0) :
    IsCauchyFunction T p 0 (fun t s ↦ T.deltaIntegral (fun τ ↦ 1 / p τ) (T.σ s) t) := by
  intro s hs
  have hσ := T.sigma_mem (T.kappa_subset hs)
  have hrd : T.IsRdContinuous (fun τ ↦ 1 / p τ) := by
    simpa only [one_div] using hyp.rdContinuous_inv_p
  obtain ⟨-, hv, -⟩ := fundamental_integral_inv hyp hσ
  exact ⟨hv, T.deltaIntegral_self _ _, fun h ↦
    (T.hasDeltaDerivAt_deltaIntegral hrd hσ hσ).deltaDeriv_eq h⟩

/-- **Example 4.22.** `x(t, s) = t - σ(s)` is the Cauchy function of `x^ΔΔ = 0`. -/
theorem isCauchyFunction_sub_sigma : IsCauchyFunction T 1 0 (fun t s ↦ t - T.σ s) := by
  intro s _
  have hd : ∀ t, T.HasDeltaDerivAt (fun t ↦ t - T.σ s) 1 t := fun t ↦ by
    simpa using (hasDeltaDerivAt_id T t).sub (hasDeltaDerivAt_const T (T.σ s) t)
  refine ⟨isSolution_of_quasiDeriv_eq_const 1 (fun t _ ↦ (hd t).deltaDifferentiableAt)
    (fun t ht ↦ ?_), sub_self _, fun h ↦ ?_⟩
  · simp [quasiDeriv, (hd t).deltaDeriv_eq ht]
  · simp [(hd _).deltaDeriv_eq h]

/-- In `∫_a^t K(t, s) f(s) Δs` only values of `K(t, s)` where it is determined (Theorem 4.33)
enter. -/
theorem deltaIntegral_cauchy_congr {K G : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a t : ℝ} (ha : a ∈ T.kappa)
    (ht : t ∈ T) (h : ∀ s ∈ T.kappa, (s ∈ kappa2 T ∨ T.σ s ≤ t) → K t s * f s = G t s) :
    T.deltaIntegral (fun s ↦ K t s * f s) a t = T.deltaIntegral (G t) a t := by
  rcases le_or_gt a t with hat | hta
  · exact deltaIntegral_congr_Ico hat fun s hs _ hst ↦
      h s (T.mem_kappa_of_lt hs ht hst) (Or.inr (T.sigma_le_of_lt ht hst))
  · rw [T.deltaIntegral_symm _ t a, T.deltaIntegral_symm _ t a,
      deltaIntegral_congr_Ico hta.le fun s hs _ hsa ↦
        h s (mem_kappa2_of_lt hs ha hsa).1 (Or.inl (mem_kappa2_of_lt hs ha hsa))]

/-- The Cauchy function in terms of the fundamental system normalized at `a`. -/
theorem exists_cauchy_integrand {p q f : ℝ → ℝ} {K : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hK : IsCauchyFunction T p q K) {a : ℝ} (ha : a ∈ T.kappa) :
    ∃ u v : ℝ → ℝ, IsSolution T p q 0 u ∧ IsSolution T p q 0 v ∧ u a = 1 ∧
      T.deltaDeriv u a = 0 ∧ v a = 0 ∧ T.deltaDeriv v a = 1 ∧
      (∀ s ∈ T.kappa, p s * wronskian T u v s = p a) ∧
      ∀ s ∈ T.kappa, ∀ t ∈ T, (s ∈ kappa2 T ∨ T.σ s ≤ t) →
        K t s * f s = v t * (u (T.σ s) * f s * (p a)⁻¹) - u t * (v (T.σ s) * f s * (p a)⁻¹) := by
  obtain ⟨u, v, hu, hv, hu0, hu1, hv0, hv1, hC⟩ := exists_fundamental hyp ha
  have hp := hyp.ne_zero a (T.kappa_subset ha)
  have hW : ∀ t ∈ T.kappa, wronskian T u v t ≠ 0 := fun t ht h0 ↦ by
    have := hC t ht
    rw [h0, mul_zero] at this
    exact hp this.symm
  refine ⟨u, v, hu, hv, hu0, hu1, hv0, hv1, hC, fun s hs t ht hst ↦ ?_⟩
  rw [hK.eq_cauchyFormula hyp hu hv hW hs ht hst, cauchyFormula, hC s hs]
  ring

/-- The variation of constants solution in terms of solutions `u`, `v` of (4.1) with
`p W(u, v) = p(a)`: `X = v ∫_a^t u^σ f / p(a) - u ∫_a^t v^σ f / p(a)` solves `Lx = f`, and
`X^Δ = v^Δ ∫_a^t u^σ f / p(a) - u^Δ ∫_a^t v^σ f / p(a)` on `T^κ`. -/
theorem isSolution_voc {p q f u v : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hf : T.IsRdContinuous f) {a : ℝ} (ha : a ∈ T.kappa) (hu : IsSolution T p q 0 u)
    (hv : IsSolution T p q 0 v) (hC : ∀ s ∈ T.kappa, p s * wronskian T u v s = p a) :
    IsSolution T p q f (fun t ↦ v t * T.deltaIntegral (fun s ↦ u (T.σ s) * f s * (p a)⁻¹) a t -
        u t * T.deltaIntegral (fun s ↦ v (T.σ s) * f s * (p a)⁻¹) a t) ∧
      ∀ t ∈ T.kappa, T.HasDeltaDerivAt
        (fun t ↦ v t * T.deltaIntegral (fun s ↦ u (T.σ s) * f s * (p a)⁻¹) a t -
          u t * T.deltaIntegral (fun s ↦ v (T.σ s) * f s * (p a)⁻¹) a t)
        (T.deltaDeriv v t * T.deltaIntegral (fun s ↦ u (T.σ s) * f s * (p a)⁻¹) a t -
          T.deltaDeriv u t * T.deltaIntegral (fun s ↦ v (T.σ s) * f s * (p a)⁻¹) a t) t := by
  have haT := T.kappa_subset ha
  have hp := hyp.ne_zero a haT
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun s ↦ u (T.σ s) * f s * (p a)⁻¹ := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun s ↦ v (T.σ s) * f s * (p a)⁻¹ := ⟨_, rfl⟩
  have hφr : T.IsRdContinuous φ := by
    rw [hφ]
    exact ((IsRdContinuous.of_continuousOn hu.1.continuousOn).sigmaComp.mul hf).mul
      (isRdContinuous_const T _)
  have hψr : T.IsRdContinuous ψ := by
    rw [hψ]
    exact ((IsRdContinuous.of_continuousOn hv.1.continuousOn).sigmaComp.mul hf).mul
      (isRdContinuous_const T _)
  have hA : ∀ t ∈ T, T.HasDeltaDerivAt (fun t ↦ T.deltaIntegral φ a t) (φ t) t := fun t ht ↦
    T.hasDeltaDerivAt_deltaIntegral hφr haT ht
  have hB : ∀ t ∈ T, T.HasDeltaDerivAt (fun t ↦ T.deltaIntegral ψ a t) (ψ t) t := fun t ht ↦
    T.hasDeltaDerivAt_deltaIntegral hψr haT ht
  have hcA : ContinuousOn (fun t ↦ T.deltaIntegral φ a t) (T : Set ℝ) := fun t ht ↦
    (hA t ht).continuousWithinAt ht
  have hcB : ContinuousOn (fun t ↦ T.deltaIntegral ψ a t) (T : Set ℝ) := fun t ht ↦
    (hB t ht).continuousWithinAt ht
  -- `X = v A - u B`
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ,
      X = fun t ↦ v t * T.deltaIntegral φ a t - u t * T.deltaIntegral ψ a t := ⟨_, rfl⟩
  have hφψ : ∀ t, v (T.σ t) * φ t - u (T.σ t) * ψ t = 0 := fun t ↦ by
    rw [hφ, hψ]
    ring
  have hX1 : ∀ t ∈ T.kappa, T.HasDeltaDerivAt X
      (T.deltaDeriv v t * T.deltaIntegral φ a t - T.deltaDeriv u t * T.deltaIntegral ψ a t) t := by
    intro t ht
    have htT := T.kappa_subset ht
    rw [hX]
    convert ((hv.1.1 t ht).hasDeltaDerivAt.mul (hA t htT) htT).sub
      ((hu.1.1 t ht).hasDeltaDerivAt.mul (hB t htT) htT) using 1
    linear_combination -hφψ t
  have hqX : ∀ t ∈ T.kappa, quasiDeriv T p X t =
      quasiDeriv T p v t * T.deltaIntegral φ a t - quasiDeriv T p u t * T.deltaIntegral ψ a t :=
    fun t ht ↦ by
      simp only [quasiDeriv]
      rw [(hX1 t ht).deltaDeriv_eq ht]
      ring
  have hQ : ∀ t ∈ kappa2 T, T.HasDeltaDerivAt (quasiDeriv T p X)
      ((T.deltaDeriv (quasiDeriv T p v) t * T.deltaIntegral φ a t +
          quasiDeriv T p v (T.σ t) * φ t) -
        (T.deltaDeriv (quasiDeriv T p u) t * T.deltaIntegral ψ a t +
          quasiDeriv T p u (T.σ t) * ψ t)) t := by
    intro t ht
    have htT := T.kappa_subset ht.1
    exact (((hv.1.3 t ht).hasDeltaDerivAt.mul (hA t htT) htT).sub
      ((hu.1.3 t ht).hasDeltaDerivAt.mul (hB t htT) htT)).congr_kappa_real ht
      (fun s hs ↦ (hqX s hs).symm)
  have hLX : ∀ t ∈ kappa2 T, T.deltaDeriv (quasiDeriv T p X) t + q t * X (T.σ t) = f t := by
    intro t ht
    have htT := T.kappa_subset ht.1
    rw [(hQ t ht).deltaDeriv_eq ht.1]
    have hLv : T.deltaDeriv (quasiDeriv T p v) t + q t * v (T.σ t) = 0 := hv.2 t ht
    have hLu : T.deltaDeriv (quasiDeriv T p u) t + q t * u (T.σ t) = 0 := hu.2 t ht
    have hAσ := (hA t htT).apply_sigma htT
    have hBσ := (hB t htT).apply_sigma htT
    have hbr := hC _ ht.2
    rw [← lagrangeBracket, lagrangeBracket_eq] at hbr
    have hφt : φ t = u (T.σ t) * f t * (p a)⁻¹ := by rw [hφ]
    have hψt : ψ t = v (T.σ t) * f t * (p a)⁻¹ := by rw [hψ]
    have hpa : p a * (p a)⁻¹ = 1 := mul_inv_cancel₀ hp
    simp only [smul_eq_mul] at hAσ hBσ
    rw [hX]
    simp only
    rw [hAσ, hBσ, hφt, hψt]
    linear_combination T.deltaIntegral φ a t * hLv - T.deltaIntegral ψ a t * hLu +
      f t * (p a)⁻¹ * hbr + f t * hpa
  have hcX : ContinuousOn X (T : Set ℝ) := by
    rw [hX]
    exact (hv.1.continuousOn.mul hcA).sub (hu.1.continuousOn.mul hcB)
  have hXsol : IsSolution T p q f X := by
    refine ⟨⟨fun t ht ↦ (hX1 t ht).deltaDifferentiableAt, ?_,
      fun t ht ↦ (hQ t ht).deltaDifferentiableAt,
      ⟨fun t ↦ f t - q t * X (T.σ t),
        hf.sub (hyp.rdContinuous_q.mul (IsRdContinuous.of_continuousOn hcX).sigmaComp),
        fun t ht ↦ by linarith [hLX t ht]⟩⟩, hLX⟩
    refine (ContinuousOn.sub ((hv.1.2).mul (hcA.mono T.kappa_subset))
      ((hu.1.2).mul (hcB.mono T.kappa_subset))).congr fun t ht ↦ hqX t ht
  subst hX hφ hψ
  exact ⟨hXsol, hX1⟩

/-- **Theorem 4.24** (variation of constants formula). Let `f ∈ C_rd`, `a ∈ T^κ` and let `K` be
the Cauchy function of (4.1). Then `x(t) = ∫_a^t K(t, s) f(s) Δs` solves the initial value
problem `Lx = f`, `x(a) = 0`, `x^Δ(a) = 0`. -/
theorem variationOfConstants {p q f : ℝ → ℝ} {K : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hK : IsCauchyFunction T p q K) (hf : T.IsRdContinuous f) {a : ℝ} (ha : a ∈ T.kappa) :
    IsSolution T p q f (fun t ↦ T.deltaIntegral (fun s ↦ K t s * f s) a t) ∧
      T.deltaIntegral (fun s ↦ K a s * f s) a a = 0 ∧
      T.deltaDeriv (fun t ↦ T.deltaIntegral (fun s ↦ K t s * f s) a t) a = 0 := by
  have haT := T.kappa_subset ha
  obtain ⟨u, v, hu, hv, hu0, hu1, hv0, hv1, hC, hKe⟩ := exists_cauchy_integrand (f := f) hyp hK ha
  obtain ⟨hXsol, hX1⟩ := isSolution_voc hyp hf ha hu hv hC
  have hφr : T.IsRdContinuous (fun s ↦ u (T.σ s) * f s * (p a)⁻¹) :=
    ((IsRdContinuous.of_continuousOn hu.1.continuousOn).sigmaComp.mul hf).mul
      (isRdContinuous_const T _)
  have hψr : T.IsRdContinuous (fun s ↦ v (T.σ s) * f s * (p a)⁻¹) :=
    ((IsRdContinuous.of_continuousOn hv.1.continuousOn).sigmaComp.mul hf).mul
      (isRdContinuous_const T _)
  have hxX : ∀ t ∈ T, (fun t ↦ v t * T.deltaIntegral (fun s ↦ u (T.σ s) * f s * (p a)⁻¹) a t -
      u t * T.deltaIntegral (fun s ↦ v (T.σ s) * f s * (p a)⁻¹) a t) t =
      T.deltaIntegral (fun s ↦ K t s * f s) a t := by
    intro t ht
    rw [deltaIntegral_cauchy_congr (G := fun t s ↦ v t * (u (T.σ s) * f s * (p a)⁻¹) -
        u t * (v (T.σ s) * f s * (p a)⁻¹)) ha ht (fun s hs hst ↦ hKe s hs t ht hst),
      T.deltaIntegral_sub (hφr.const_mul _) (hψr.const_mul _) haT ht,
      T.deltaIntegral_const_mul, T.deltaIntegral_const_mul]
  obtain ⟨hxsol, hxd⟩ := hXsol.congr hxX
  refine ⟨hxsol, T.deltaIntegral_self _ _, ?_⟩
  rw [hxd a ha, (hX1 a ha).deltaDeriv_eq ha, hu1, hv1, T.deltaIntegral_self]
  ring

/-- **Theorem 4.26** (comparison theorem for initial value problems). Assume the Cauchy function
satisfies `K(t, s) ≥ 0` for `t ≥ σ(s)`. Let `a ∈ T^κ`, `b ∈ T^{κ²}` with `a ≤ b`. If
`u, v ∈ 𝔻` satisfy `Lu ≥ Lv` on `[a, b]`, `u(a) = v(a)` and `u^Δ(a) = v^Δ(a)`, then
`u ≥ v` on `[a, σ²(b)]`. -/
theorem comparison_ivp {p q u v : ℝ → ℝ} {K : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hK : IsCauchyFunction T p q K)
    (hKnn : ∀ s ∈ T.kappa, ∀ t ∈ T, T.σ s ≤ t → 0 ≤ K t s)
    (hu : IsInD T p u) (hv : IsInD T p v) {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T)
    (_hab : a ≤ b) (hL : ∀ t ∈ T, a ≤ t → t ≤ b → L T p q v t ≤ L T p q u t)
    (h0 : u a = v a) (h1 : T.deltaDeriv u a = T.deltaDeriv v a) :
    ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → v t ≤ u t := by
  have haT := T.kappa_subset ha
  obtain ⟨gu, hgu, hgu'⟩ := hu.4
  obtain ⟨gv, hgv, hgv'⟩ := hv.4
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ,
      h = fun t ↦ (gu t + q t * u (T.σ t)) - (gv t + q t * v (T.σ t)) := ⟨_, rfl⟩
  have hhr : T.IsRdContinuous h := by
    rw [hh]
    exact (hgu.add (hyp.rdContinuous_q.mul
        (IsRdContinuous.of_continuousOn hu.continuousOn).sigmaComp)).sub
      (hgv.add (hyp.rdContinuous_q.mul
        (IsRdContinuous.of_continuousOn hv.continuousOn).sigmaComp))
  have hLh : ∀ t ∈ kappa2 T, L T p q u t - L T p q v t = h t := fun t ht ↦ by
    simp only [L, hh, hgu' t ht, hgv' t ht]
  have e : (fun s ↦ 1 * u s + -1 * v s) = fun s ↦ u s - v s := by
    funext s
    ring
  have hw : IsSolution T p q h (fun s ↦ u s - v s) := by
    refine ⟨e ▸ hu.linear_comb hv 1 (-1), fun t ht ↦ ?_⟩
    have := L_linear_comb (q := q) hu hv 1 (-1) ht
    rw [e] at this
    rw [this, ← hLh t ht]
    ring
  obtain ⟨hY, hY0, hY1⟩ := variationOfConstants hyp hK hhr ha
  have hwY := hw.eq_of_initial hyp hY ha (by rw [hY0, h0, sub_self])
    (by rw [hY1, ((hu.1 a ha).hasDeltaDerivAt.sub (hv.1 a ha).hasDeltaDerivAt).deltaDeriv_eq ha,
      h1, sub_self])
  obtain ⟨u₀, v₀, hu₀, hv₀, -, -, -, -, -, hKe⟩ := exists_cauchy_integrand (f := h) hyp hK ha
  intro t ht hat htb
  have hrd : T.IsRdContinuous (fun s ↦ v₀ t * (u₀ (T.σ s) * h s * (p a)⁻¹) -
      u₀ t * (v₀ (T.σ s) * h s * (p a)⁻¹)) := by
    have hc := fun (w : ℝ → ℝ) (hw : IsInD T p w) ↦
      (((IsRdContinuous.of_continuousOn hw.continuousOn).sigmaComp.mul hhr).mul
        (isRdContinuous_const T (p a)⁻¹)).const_mul
    exact (hc u₀ hu₀.1 (v₀ t)).sub (hc v₀ hv₀.1 (u₀ t))
  have key := hwY t ht
  rw [deltaIntegral_cauchy_congr (G := fun t s ↦ v₀ t * (u₀ (T.σ s) * h s * (p a)⁻¹) -
      u₀ t * (v₀ (T.σ s) * h s * (p a)⁻¹)) ha ht (fun s hs hst ↦ hKe s hs t ht hst)] at key
  have hnn := T.deltaIntegral_mono (isRdContinuous_const T (0 : ℝ)) hrd haT ht hat
    (fun s ⟨hsT, hs1, hs2⟩ ↦ ?_)
  · rw [T.deltaIntegral_const haT ht] at hnn
    simp only [smul_zero] at hnn
    linarith
  have hsκ := T.mem_kappa_of_lt hsT ht hs2
  have hσst := T.sigma_le_of_lt ht hs2
  rw [← hKe s hsκ t ht (Or.inr hσst)]
  by_cases hsb : s ≤ b
  · have hs2' := mem_kappa2_of_le hsT hb hsb
    refine mul_nonneg (hKnn s hsκ t ht hσst) ?_
    rw [← hLh s hs2']
    linarith [hL s hsT hs1 hsb]
  · rw [not_le] at hsb
    have h1 : T.σ b ≤ s := T.sigma_le_of_lt hsT hsb
    have h2 : s ≤ T.σ b := by
      by_contra hc
      rw [not_le] at hc
      linarith [T.sigma_le_of_lt hsT hc]
    have e1 : s = T.σ b := le_antisymm h2 h1
    have e2 : t = T.σ s := le_antisymm (e1 ▸ htb) hσst
    rw [e2, (hK s hsκ).2.1, zero_mul]

end TimeScale.SelfAdjoint
