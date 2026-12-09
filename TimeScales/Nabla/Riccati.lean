/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Nabla.ConstantCoeff

/-!
# The nabla Riccati equation (Anderson et al., §9)

For the second order equation `M₂ x = x^∇∇ + p x^{∇ρ} + q x^ρ = 0` (equation (30)) we define
the nabla Riccati operator `R₁ z = z^∇ + q + p z^ρ + z ⊘_ν²` where `z ⊘_ν² = z² / (1 - ν z)`
is the nabla generalized square `TimeScale.nuSq`.

## Main results

* `TimeScale.Nabla.riccati`: the operator `R₁`.
* `TimeScale.Nabla.one_sub_nu_smul_logDeriv`, `TimeScale.Nabla.riccati_factorization`:
  **Theorem 74**: for `x` twice nabla differentiable and nonvanishing on `T`,
  `z = x^∇ / x` satisfies `1 - ν z = x^ρ / x ≠ 0` and `x^ρ R₁ z = M₂ x` on `T_{κ²}`.
* `TimeScale.Nabla.isSolutionRho_iff_riccati`, `TimeScale.Nabla.isSolutionRho_nablaExp_of_riccati`:
  **Corollary 75**.

## Implementation notes

The chapter assumes `x ∈ C²_ld`; only twice nabla differentiability is needed for the
factorization. The second statement of Corollary 75 is proved directly from the
derivative of `ê_z(·, t₀)` (instead of through the first statement), with `t₀ ∈ T`
arbitrary (the printed proof writes `ê_z(·, 0)`).
-/

@[expose] public section

namespace TimeScale

namespace Nabla

variable (T : TimeScale)

/-- The nabla Riccati operator `R₁ z = z^∇ + q + p z^ρ + z ⊘_ν²` (§9). -/
noncomputable def riccati (p q z : ℝ → ℂ) (t : ℝ) : ℂ :=
  T.nablaDeriv z t + q t + p t * z (T.ρ t) + T.nuSq z t

/-- The second order operator `M₂ x = x^∇∇ + p x^{∇ρ} + q x^ρ` of equation (30). -/
noncomputable def M2 (p q x : ℝ → ℂ) (t : ℝ) : ℂ :=
  T.nablaDeriv (T.nablaDeriv x) t + p t * T.nablaDeriv x (T.ρ t) + q t * x (T.ρ t)

variable {T}

theorem isSolutionRho_iff_M2 {p q x : ℝ → ℂ} :
    IsSolutionRho T p q x ↔ IsTwiceNablaDiff T x ∧ ∀ t ∈ kappaNabla2 T, M2 T p q x t = 0 :=
  Iff.rfl

/-- **Theorem 74** (regressivity): if `x ≠ 0` on `T` then `z = x^∇/x` satisfies
`1 - ν z = x^ρ / x ≠ 0` on `T_κ`. -/
theorem one_sub_nu_smul_logDeriv {x : ℝ → ℂ} (hx : ∀ s ∈ T, x s ≠ 0)
    (hd : IsTwiceNablaDiff T x) {t : ℝ} (ht : t ∈ T.kappaNabla) :
    1 - T.ν t • (T.nablaDeriv x t / x t) = x (T.ρ t) / x t ∧
      1 - T.ν t • (T.nablaDeriv x t / x t) ≠ 0 := by
  have htT := T.kappaNabla_subset ht
  have h := (hd.1 t ht).hasNablaDerivAt.apply_rho htT
  have hxt := hx t htT
  have heq : 1 - T.ν t • (T.nablaDeriv x t / x t) = x (T.ρ t) / x t := by
    rw [h, Complex.real_smul, Complex.real_smul]
    field_simp
  exact ⟨heq, heq ▸ div_ne_zero (hx _ (T.rho_mem htT)) hxt⟩

/-- **Theorem 74** (factorization): if `x` is twice nabla differentiable and `x ≠ 0` on `T`,
then `z = x^∇ / x` satisfies `x^ρ R₁ z = M₂ x` on `T_{κ²}`. -/
theorem riccati_factorization (p q : ℝ → ℂ) {x : ℝ → ℂ} (hx : ∀ s ∈ T, x s ≠ 0)
    (hd : IsTwiceNablaDiff T x) {t : ℝ} (ht : t ∈ kappaNabla2 T) :
    x (T.ρ t) * riccati T p q (fun s ↦ T.nablaDeriv x s / x s) t = M2 T p q x t := by
  have htT := T.kappaNabla_subset ht.1
  have hxt := hx t htT
  have hxρ := hx _ (T.rho_mem htT)
  have hz := ((hd.2 t ht).hasNablaDerivAt.div (hd.1 t ht.1).hasNablaDerivAt htT hxt hxρ)
  have h1 := (one_sub_nu_smul_logDeriv hx hd ht.1).1
  unfold riccati M2
  rw [hz.nablaDeriv_eq ht.1, nuSq_apply, h1]
  field_simp
  ring

/-- **Corollary 75** (first statement): `x` solves `M₂ x = 0` iff `z = x^∇/x` solves
`R₁ z = 0` on `T_{κ²}`. -/
theorem isSolutionRho_iff_riccati (p q : ℝ → ℂ) {x : ℝ → ℂ} (hx : ∀ s ∈ T, x s ≠ 0)
    (hd : IsTwiceNablaDiff T x) :
    IsSolutionRho T p q x ↔
      ∀ t ∈ kappaNabla2 T, riccati T p q (fun s ↦ T.nablaDeriv x s / x s) t = 0 := by
  rw [isSolutionRho_iff_M2]
  refine ⟨fun h t ht ↦ ?_, fun h ↦ ⟨hd, fun t ht ↦ ?_⟩⟩
  · have := riccati_factorization p q hx hd ht
    rw [h.2 t ht] at this
    exact (mul_eq_zero.mp this).resolve_left (hx _ (T.rho_mem (T.kappaNabla_subset ht.1)))
  · rw [← riccati_factorization p q hx hd ht, h t ht, mul_zero]

/-- A criterion for solutions of `M₂ x = 0` from explicit nabla derivatives. -/
theorem isSolutionRho_of_hasNablaDerivAt {p q y y' y'' : ℝ → ℂ}
    (hy : ∀ t ∈ T.kappaNabla, T.HasNablaDerivAt y (y' t) t)
    (hy' : ∀ t ∈ T.kappaNabla, T.HasNablaDerivAt y' (y'' t) t)
    (hL : ∀ t ∈ kappaNabla2 T, y'' t + p t * y' (T.ρ t) + q t * y (T.ρ t) = 0) :
    IsSolutionRho T p q y := by
  have hd : ∀ s ∈ T.kappaNabla, y' s = T.nablaDeriv y s := fun s hs ↦
    ((hy s hs).nablaDeriv_eq hs).symm
  have hdd : ∀ t ∈ kappaNabla2 T, T.HasNablaDerivAt (T.nablaDeriv y) (y'' t) t := fun t ht ↦
    (hy' t ht.1).congr_kappaNabla (neg_mem_kappa2_dual_iff.mpr ht) hd
  refine ⟨⟨fun t ht ↦ (hy t ht).nablaDifferentiableAt,
    fun t ht ↦ (hdd t ht).nablaDifferentiableAt⟩, fun t ht ↦ ?_⟩
  rw [(hdd t ht).nablaDeriv_eq ht.1, ← hd _ ht.2]
  exact hL t ht

/-- **Corollary 75** (second statement): if `z ∈ ℛ_ν` is nabla differentiable and solves
`R₁ z = 0` on `T_{κ²}`, then `x = ê_z(·, t₀)` solves `M₂ x = 0`. -/
theorem isSolutionRho_nablaExp_of_riccati {p q z z' : ℝ → ℂ} (hz : T.IsNuRegressive z)
    (hz' : ∀ t ∈ T.kappaNabla, T.HasNablaDerivAt z (z' t) t)
    (hR : ∀ t ∈ kappaNabla2 T, z' t + q t + p t * z (T.ρ t) + T.nuSq z t = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsSolutionRho T p q (fun s ↦ T.nablaExp z s t₀) := by
  refine isSolutionRho_of_hasNablaDerivAt (y' := fun s ↦ z s * T.nablaExp z s t₀)
    (y'' := fun s ↦ z' s * T.nablaExp z s t₀ + z (T.ρ s) * (z s * T.nablaExp z s t₀))
    (fun t ht ↦ T.hasNablaDerivAt_nablaExp hz ht₀ (T.kappaNabla_subset ht))
    (fun t ht ↦ (hz' t ht).mul (T.hasNablaDerivAt_nablaExp hz ht₀ (T.kappaNabla_subset ht))
      (T.kappaNabla_subset ht)) fun t ht ↦ ?_
  have htT := T.kappaNabla_subset ht.1
  have hne := hz.one_sub_nu_smul_ne_zero htT
  have hρ := (hz' t ht.1).apply_rho htT
  have hR := hR t ht
  rw [nuSq_apply] at hR
  simp only [T.nablaExp_rho hz htT ht₀]
  rw [hρ] at hR ⊢
  simp only [Complex.real_smul] at hne hR ⊢
  have hne' : 1 - z t * (T.ν t : ℂ) ≠ 0 := by rwa [mul_comm] at hne
  field_simp at hR
  linear_combination T.nablaExp z t t₀ * hR

end Nabla

end TimeScale
