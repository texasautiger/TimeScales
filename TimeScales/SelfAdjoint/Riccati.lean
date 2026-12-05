/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.Lagrange

/-!
# Generalized zeros and the Riccati equation (Bohner & Peterson, §4.2, first part)

## Main definitions

* `TimeScale.SelfAdjoint.HasGenZeroAt T p x t`: `x` has a generalized zero at `t` (Definition 4.35).
* `TimeScale.SelfAdjoint.IsGenZeroIn T p x a b t`: `t` is a generalized zero of `x` lying in
  `[a, b]`.
* `TimeScale.SelfAdjoint.IsDisconjugateOn T p q a b` (Definition 4.35).
* `TimeScale.SelfAdjoint.riccati T p q z`: the Riccati operator `Rz = z^Δ + q + z² / (p + μz)` of
  (4.18).
* `TimeScale.SelfAdjoint.IsRiccatiSolution T p q z`: `z` solves `Rz = 0` (4.18).

## Main statements

* `TimeScale.SelfAdjoint.principal_solution_pos` (the remark after Definition 4.35).
* `TimeScale.SelfAdjoint.riccati_of_no_genZero` (Theorem 4.36),
  `TimeScale.SelfAdjoint.p_add_mu_mul_pos_of_no_genZero` ((4.19)).
* `TimeScale.SelfAdjoint.exists_pos_solution_iff_riccati` (Theorem 4.42).
* `TimeScale.SelfAdjoint.L_eq_sigma_mul_riccati` (Theorem 4.43).

## Implementation notes

* A generalized zero at a left-scattered `t` lies in `(ρ(t), t)`. We say it lies in `[a, b]` if
  `t ∈ [a, b]` and either `x(t) = 0`, or `t > a` and the sign change is between `ρ(t) ≥ a` and
  `t`.
* (4.17) reads `p + μz = p x^σ / x`. At a right-dense `t` this is `p(t)`, so the inequality
  (4.19) `p + μz > 0` of Theorems 4.36 and 4.43 needs `p > 0` there (on `T = ℝ` with
  `p = -1`, `q = 0`, `x = 1` it fails). We state (4.19) under `p > 0`, the standing assumption
  of the rest of the chapter; the Riccati equation itself holds for any `p ≠ 0`.
* The Riccati substitution `z = p x^Δ / x` is defined on `T^κ`, and `z^Δ` exists on `T^{κ²}`;
  the Riccati equation is required on `T^{κ²}` and (4.19) on `T^κ`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

variable (T : TimeScale)

/-- **Definition 4.35.** `x` has a *generalized zero* at `t` if `x(t) = 0`, or `t` is
left-scattered and `p(ρ(t)) x(ρ(t)) x(t) < 0`. -/
def HasGenZeroAt (p x : ℝ → ℝ) (t : ℝ) : Prop :=
  x t = 0 ∨ (T.IsLeftScattered t ∧ p (T.ρ t) * x (T.ρ t) * x t < 0)

/-- `t` is a generalized zero of `x` contained in `[a, b]`: `t ∈ T ∩ [a, b]` and either
`x(t) = 0`, or `a < t`, `t` is left-scattered and `p(ρ(t)) x(ρ(t)) x(t) < 0`. -/
def IsGenZeroIn (p x : ℝ → ℝ) (a b t : ℝ) : Prop :=
  t ∈ T ∧ a ≤ t ∧ t ≤ b ∧
    (x t = 0 ∨ (a < t ∧ T.IsLeftScattered t ∧ p (T.ρ t) * x (T.ρ t) * x t < 0))

/-- **Definition 4.35.** (4.1) is *disconjugate* on `[a, b]` if no nontrivial solution has two
(or more) generalized zeros in `[a, b]`. -/
def IsDisconjugateOn (p q : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x, IsSolution T p q 0 x →
    (∃ t₁ t₂, t₁ < t₂ ∧ IsGenZeroIn T p x a b t₁ ∧ IsGenZeroIn T p x a b t₂) →
      ∀ t ∈ T, x t = 0

/-- The Riccati operator `Rz(t) = z^Δ(t) + q(t) + z²(t) / (p(t) + μ(t) z(t))` of (4.18). -/
noncomputable def riccati (p q z : ℝ → ℝ) (t : ℝ) : ℝ :=
  T.deltaDeriv z t + q t + z t ^ 2 / (p t + T.μ t * z t)

/-- `z` is a solution of the Riccati equation (4.18) on `T^κ`: `z` is continuous on `T^κ` and
`z^Δ = -q - z² / (p + μz)` on `T^{κ²}`. -/
def IsRiccatiSolution (p q z : ℝ → ℝ) : Prop :=
  ContinuousOn z T.kappa ∧
    ∀ t ∈ kappa2 T, T.HasDeltaDerivAt z (-q t - z t ^ 2 / (p t + T.μ t * z t)) t

/-- The Riccati substitution (4.16), `z = p x^Δ / x`. -/
noncomputable def riccatiSubst (p x : ℝ → ℝ) (t : ℝ) : ℝ :=
  quasiDeriv T p x t / x t

variable {T}

/-- The remark after Definition 4.35: if `p > 0` and (4.1) is disconjugate on `[a, b]`, the
principal solution at `a` (`x(a) = 0`, `x^Δ(a) = 1 / p(a)`) satisfies `p(t) x(t) x(σ(t)) > 0`
for `t ∈ (a, b]^κ`, i.e. for `t ∈ T` with `a < t` and `σ(t) ≤ b`. -/
theorem principal_solution_pos {p q x : ℝ → ℝ} (_hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ}
    (ha : a ∈ T.kappa) (hdis : IsDisconjugateOn T p q a b) (hx : IsSolution T p q 0 x)
    (hx0 : x a = 0) (hx1 : T.deltaDeriv x a = 1 / p a) {t : ℝ} (ht : t ∈ T) (hat : a < t)
    (htb : T.σ t ≤ b) : 0 < p t * x t * x (T.σ t) := by
  by_contra hneg
  rw [not_lt] at hneg
  have haT := T.kappa_subset ha
  have hσT := T.sigma_mem ht
  have htσ := T.le_sigma t
  have hza : IsGenZeroIn T p x a b a := ⟨haT, le_rfl, hat.le.trans (htσ.trans htb), Or.inl hx0⟩
  have h2 : ∃ t₂, a < t₂ ∧ IsGenZeroIn T p x a b t₂ := by
    by_cases hxt : x t = 0
    · exact ⟨t, hat, ht, hat.le, htσ.trans htb, Or.inl hxt⟩
    by_cases hxσ : x (T.σ t) = 0
    · exact ⟨T.σ t, hat.trans_le htσ, hσT, (hat.trans_le htσ).le, htb, Or.inl hxσ⟩
    rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
    · exfalso
      rw [hσ] at hneg
      have := mul_pos (hp t ht) (mul_self_pos.mpr hxt)
      linarith [mul_assoc (p t) (x t) (x t)]
    · refine ⟨T.σ t, hat.trans hrs.2, hσT, (hat.trans hrs.2).le, htb,
        Or.inr ⟨hat.trans hrs.2, T.isLeftScattered_sigma_of_isRightScattered hrs, ?_⟩⟩
      rw [T.rho_sigma_of_isRightScattered hrs]
      exact lt_of_le_of_ne hneg
        (mul_ne_zero (mul_ne_zero (hp t ht).ne' hxt) hxσ)
  obtain ⟨t₂, hat₂, h₂⟩ := h2
  have hzero := hdis x hx ⟨a, t₂, hat₂, hza, h₂⟩
  have hd : T.deltaDeriv x a = 0 :=
    ((hasDeltaDerivAt_const T (0 : ℝ) a).congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin] with s hs using (hzero s hs).symm)
      (hzero _ (T.sigma_mem haT)).symm).deltaDeriv_eq ha
  rw [hx1, one_div] at hd
  exact (hp a haT).ne' (inv_eq_zero.mp hd)

/-- (4.17): `p + μz = p x^σ / x` where `x ≠ 0`. -/
theorem p_add_mu_mul_riccatiSubst {p x : ℝ → ℝ} {t : ℝ} (ht : t ∈ T)
    (hx : T.DeltaDifferentiableAt x t) (hx0 : x t ≠ 0) :
    p t + T.μ t * riccatiSubst T p x t = p t * x (T.σ t) / x t := by
  have e := hx.hasDeltaDerivAt.apply_sigma ht
  rw [smul_eq_mul] at e
  rw [riccatiSubst, quasiDeriv, e]
  field_simp

/-- Without generalized zeros, `x` does not vanish on `T`. -/
theorem ne_zero_of_no_genZero {p x : ℝ → ℝ} (hz : ∀ t ∈ T, ¬HasGenZeroAt T p x t) {t : ℝ}
    (ht : t ∈ T) : x t ≠ 0 :=
  fun h ↦ hz t ht (Or.inl h)

/-- The quotient rule for the Riccati substitution. -/
theorem hasDeltaDerivAt_riccatiSubst {p x : ℝ → ℝ} (hx : IsInD T p x) {t : ℝ}
    (ht : t ∈ kappa2 T) (hx0 : x t ≠ 0) (hxσ : x (T.σ t) ≠ 0) :
    T.HasDeltaDerivAt (riccatiSubst T p x)
      ((T.deltaDeriv (quasiDeriv T p x) t * x t - quasiDeriv T p x t * T.deltaDeriv x t) /
        (x t * x (T.σ t))) t := by
  exact (hx.3 t ht).hasDeltaDerivAt.div (hx.1 t ht.1).hasDeltaDerivAt (T.kappa_subset ht.1) hx0
    hxσ

/-- **Theorem 4.43.** If `x ∈ 𝔻` has no generalized zeros in `T` and `z = p x^Δ / x`, then
`Lx = x^σ Rz` on `T^{κ²}`. -/
theorem L_eq_sigma_mul_riccati {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hx : IsInD T p x)
    (hz : ∀ t ∈ T, ¬HasGenZeroAt T p x t) {t : ℝ} (ht : t ∈ kappa2 T) :
    L T p q x t = x (T.σ t) * riccati T p q (riccatiSubst T p x) t := by
  have htT := T.kappa_subset ht.1
  have hx0 := ne_zero_of_no_genZero hz htT
  have hxσ := ne_zero_of_no_genZero hz (T.sigma_mem htT)
  have hp := hyp.ne_zero t htT
  rw [riccati, (hasDeltaDerivAt_riccatiSubst hx ht hx0 hxσ).deltaDeriv_eq ht.1,
    p_add_mu_mul_riccatiSubst htT (hx.1 t ht.1) hx0, L]
  simp only [riccatiSubst, quasiDeriv]
  field_simp
  ring

/-- The Riccati equation at a single point: if `x` solves (4.1) and `x(t), x(σ(t)) ≠ 0`, then
`z = p x^Δ / x` satisfies `z^Δ(t) = -q(t) - z²(t) / (p(t) + μ(t) z(t))`. -/
theorem hasDeltaDerivAt_riccatiSubst_of_isSolution {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q 0 x) {t : ℝ} (ht : t ∈ kappa2 T) (hx0 : x t ≠ 0)
    (hxσ : x (T.σ t) ≠ 0) :
    T.HasDeltaDerivAt (riccatiSubst T p x)
      (-q t - riccatiSubst T p x t ^ 2 / (p t + T.μ t * riccatiSubst T p x t)) t := by
  have htT := T.kappa_subset ht.1
  have hp := hyp.ne_zero t htT
  have hL : T.deltaDeriv (quasiDeriv T p x) t + q t * x (T.σ t) = 0 := hx.2 t ht
  convert hasDeltaDerivAt_riccatiSubst hx.1 ht hx0 hxσ using 1
  rw [p_add_mu_mul_riccatiSubst htT (hx.1.1 t ht.1) hx0]
  have hd : T.deltaDeriv (quasiDeriv T p x) t = -(q t * x (T.σ t)) := by linarith
  rw [hd]
  simp only [riccatiSubst, quasiDeriv]
  field_simp

/-- **Theorem 4.36.** If a solution `x` of (4.1) has no generalized zeros on `T`, then
`z = p x^Δ / x` solves the Riccati equation (4.18). -/
theorem riccati_of_no_genZero {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q 0 x) (hz : ∀ t ∈ T, ¬HasGenZeroAt T p x t) :
    IsRiccatiSolution T p q (riccatiSubst T p x) := by
  have hx0 : ∀ t ∈ T, x t ≠ 0 := fun s hs ↦ ne_zero_of_no_genZero hz hs
  refine ⟨hx.1.2.div (hx.1.continuousOn.mono T.kappa_subset)
    (fun t ht ↦ hx0 t (T.kappa_subset ht)), fun t ht ↦ ?_⟩
  have htT := T.kappa_subset ht.1
  exact hasDeltaDerivAt_riccatiSubst_of_isSolution hyp hx ht (hx0 t htT)
    (hx0 _ (T.sigma_mem htT))

/-- **Theorem 4.36**, (4.19): if moreover `p > 0`, then `p + μz > 0` on `T^κ`. -/
theorem p_add_mu_mul_pos_of_no_genZero {p q x : ℝ → ℝ} (_hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) (hx : IsInD T p x) (hz : ∀ t ∈ T, ¬HasGenZeroAt T p x t) {t : ℝ}
    (ht : t ∈ T.kappa) : 0 < p t + T.μ t * riccatiSubst T p x t := by
  have htT := T.kappa_subset ht
  have hx0 := ne_zero_of_no_genZero hz htT
  have hxσ := ne_zero_of_no_genZero hz (T.sigma_mem htT)
  rw [p_add_mu_mul_riccatiSubst htT (hx.1 t ht) hx0]
  rcases T.sigma_eq_self_or_isRightScattered htT with hσ | hrs
  · rw [hσ, mul_div_assoc, div_self hx0, mul_one]
    exact hp t htT
  · have h := hz _ (T.sigma_mem htT)
    simp only [HasGenZeroAt, not_or, not_and, not_lt] at h
    have h' := h.2 (T.isLeftScattered_sigma_of_isRightScattered hrs)
    rw [T.rho_sigma_of_isRightScattered hrs] at h'
    have hpos : 0 < p t * x t * x (T.σ t) :=
      lt_of_le_of_ne h' (mul_ne_zero (mul_ne_zero (hp t htT).ne' hx0) hxσ).symm
    have e : p t * x (T.σ t) / x t = p t * x t * x (T.σ t) / x t ^ 2 := by
      field_simp
    rw [e]
    exact div_pos hpos (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hx0).symm)

open scoped Classical in
/-- A function continuous on `T^κ`, extended by `0`, is continuous on `T`. -/
theorem continuousOn_extend_kappa {z : ℝ → ℝ} (hz : ContinuousOn z T.kappa) :
    ContinuousOn (fun t ↦ if t ∈ T.kappa then z t else 0) (T : Set ℝ) := by
  intro t ht
  by_cases htk : t ∈ T.kappa
  · refine ((hz t htk).mono_of_mem_nhdsWithin (eventually_mem_kappa htk)).congr_of_eventuallyEq
      ?_ (by simp [htk])
    filter_upwards [eventually_mem_kappa htk] with s hs
    simp [hs]
  · have hm : IsGreatest (T : Set ℝ) t ∧ ¬T.IsLeftDense t := by
      by_contra h
      exact htk ⟨ht, h⟩
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (by simp [htk])
    filter_upwards [T.eventually_ge_of_not_isLeftDense ht hm.2, self_mem_nhdsWithin]
      with s h1 h2
    have : s = t := le_antisymm (hm.1.2 h2) h1
    simp [this, htk]

/-- **Theorem 4.42.** Let `p > 0`. Then (4.1) has a positive solution on `T` if and only if the
Riccati equation (4.18) has a solution `z` with `p + μz > 0` on `T^κ` (4.19). -/
theorem exists_pos_solution_iff_riccati {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) :
    (∃ x, IsSolution T p q 0 x ∧ ∀ t ∈ T, 0 < x t) ↔
      ∃ z, IsRiccatiSolution T p q z ∧ ∀ t ∈ T.kappa, 0 < p t + T.μ t * z t := by
  classical
  constructor
  · rintro ⟨x, hx, hpos⟩
    have hz : ∀ t ∈ T, ¬HasGenZeroAt T p x t := by
      rintro t ht (h | ⟨-, h⟩)
      · exact (hpos t ht).ne' h
      · have hρ := T.rho_mem ht
        exact absurd h (not_lt.mpr (mul_pos (mul_pos (hp _ hρ) (hpos _ hρ)) (hpos t ht)).le)
    exact ⟨_, riccati_of_no_genZero hyp hx hz,
      fun t ht ↦ p_add_mu_mul_pos_of_no_genZero hyp hp hx.1 hz ht⟩
  · rintro ⟨z, hzR, hzpos⟩
    obtain ⟨t₀, ht₀⟩ := T.nonempty'
    obtain ⟨r, hr⟩ : ∃ r : ℝ → ℝ, r = fun t ↦ (if t ∈ T.kappa then z t else 0) * (p t)⁻¹ :=
      ⟨_, rfl⟩
    have hrk : ∀ t ∈ T.kappa, r t = z t / p t := fun t ht ↦ by
      rw [hr]
      simp [ht, div_eq_mul_inv]
    have hreg : T.IsPosRegressive r := by
      refine ⟨by rw [hr]; exact (IsRdContinuous.of_continuousOn
        (continuousOn_extend_kappa hzR.1)).mul hyp.rdContinuous_inv_p, fun t ht ↦ ?_⟩
      have hpt := hp t (T.kappa_subset ht)
      rw [hrk t ht]
      have e : 1 + T.μ t * (z t / p t) = (p t + T.μ t * z t) / p t := by
        field_simp
      rw [e]
      exact div_pos (hzpos t ht) hpt
    obtain ⟨x, hxdef⟩ : ∃ x : ℝ → ℝ, x = fun t ↦ T.deltaExpReal r t t₀ := ⟨_, rfl⟩
    have hxd : ∀ t ∈ T, T.HasDeltaDerivAt x (r t * x t) t := fun t ht ↦ by
      rw [hxdef]
      exact T.hasDeltaDerivAt_deltaExpReal hreg.isRegressive ht₀ ht
    have hxpos : ∀ t ∈ T, 0 < x t := fun t ht ↦ by
      rw [hxdef]
      exact T.deltaExpReal_pos hreg ht ht₀
    have hxc : ContinuousOn x (T : Set ℝ) := by
      rw [hxdef]
      exact T.continuousOn_deltaExpReal hreg.isRegressive ht₀
    have hqd : ∀ t ∈ T.kappa, quasiDeriv T p x t = x t * z t := fun t ht ↦ by
      have hpt := (hp t (T.kappa_subset ht)).ne'
      rw [quasiDeriv, (hxd t (T.kappa_subset ht)).deltaDeriv_eq ht, hrk t ht]
      field_simp
    have hQ : ∀ t ∈ kappa2 T, T.HasDeltaDerivAt (quasiDeriv T p x) (-(q t * x (T.σ t))) t := by
      intro t ht
      have htT := T.kappa_subset ht.1
      have hpt := (hp t htT).ne'
      have hpz := (hzpos t ht.1).ne'
      have e := (hxd t htT).apply_sigma htT
      rw [smul_eq_mul, hrk t ht.1] at e
      convert ((hxd t htT).mul (hzR.2 t ht) htT).congr_kappa_real ht
        (fun s hs ↦ (hqd s hs).symm) using 1
      rw [hrk t ht.1, e]
      field_simp
      ring
    refine ⟨x, ⟨⟨fun t ht ↦ (hxd t (T.kappa_subset ht)).deltaDifferentiableAt,
      (hxc.mono T.kappa_subset |>.mul hzR.1).congr hqd,
      fun t ht ↦ (hQ t ht).deltaDifferentiableAt,
      ⟨fun t ↦ -(q t * x (T.σ t)),
        (hyp.rdContinuous_q.mul (IsRdContinuous.of_continuousOn hxc).sigmaComp).neg,
        fun t ht ↦ (hQ t ht).deltaDeriv_eq ht.1⟩⟩, fun t ht ↦ ?_⟩, hxpos⟩
    simp only [L, (hQ t ht).deltaDeriv_eq ht.1, Pi.zero_apply]
    ring

end TimeScale.SelfAdjoint
