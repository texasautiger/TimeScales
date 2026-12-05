/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.Existence
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Prüfer transformation (Bohner & Peterson, §4.1)

For a nontrivial solution `x` of (4.1) we have `x² + (p x^Δ)² ≠ 0` on `T^κ`, so we can write
`x = ϱ sin φ` (4.9) and `p x^Δ = ϱ cos φ` (4.10) with `ϱ > 0` and `0 ≤ φ < 2π`.

## Main statements

* `TimeScale.SelfAdjoint.sq_add_quasiDeriv_sq_pos`: `x² + (p x^Δ)² > 0` on `T^κ` for a nontrivial
  solution.
* `TimeScale.SelfAdjoint.exists_prufer` ((4.9), (4.10)).
* `TimeScale.SelfAdjoint.prufer` (Theorem 4.19): the equations (4.11) and (4.12).

## Implementation notes

The angle `φ` need not be continuous (it jumps by `2π`), but `sin φ = x / ϱ` and
`cos φ = p x^Δ / ϱ` are `Δ`-differentiable. Theorem 4.19 is therefore stated for
`ϱ = √(x² + (p x^Δ)²)`, `S = x / ϱ`, `C = p x^Δ / ϱ` in place of `ϱ`, `sin φ`, `cos φ`; it asserts
that these are `Δ`-differentiable on `T^{κ²}` (implicit in the book) and that (4.11), (4.12)
hold, where (4.11) and (4.12) were rebuilt from (4.13), (4.14) of the proof:
* (4.11) `ϱ^Δ = ϱ { (1/p) C S^σ - q S C^σ - (μq/p) C C^σ - S^Δ S^σ - C^Δ C^σ }`,
* (4.12) `S^Δ C^σ - C^Δ S^σ = (1/p) C C^σ + q S S^σ + (μq/p) C S^σ`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

variable {T : TimeScale}

/-- A solution of (4.1) with `x(t) = 0` and `(p x^Δ)(t) = 0` at some `t ∈ T^κ` vanishes on
`T`; hence `x² + (p x^Δ)² > 0` on `T^κ` for a nontrivial solution. -/
theorem sq_add_quasiDeriv_sq_pos {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hx : IsSolution T p q 0 x) (hne : ∃ t ∈ T, x t ≠ 0) {t : ℝ} (ht : t ∈ T.kappa) :
    0 < x t ^ 2 + quasiDeriv T p x t ^ 2 := by
  by_contra hle
  push Not at hle
  have h0 : x t = 0 ∧ quasiDeriv T p x t = 0 := by
    constructor <;> nlinarith [sq_nonneg (x t), sq_nonneg (quasiDeriv T p x t)]
  have hp := hyp.ne_zero t (T.kappa_subset ht)
  have hd : T.deltaDeriv x t = 0 := by
    have := h0.2
    simp only [quasiDeriv, mul_eq_zero] at this
    exact this.resolve_left hp
  have hz := hx.linear_comb hx 0 0
  have hzd := (hasDeltaDerivAt_linear_comb (hx.1.1 t ht) (hx.1.1 t ht) 0 0).deltaDeriv_eq ht
  have heq := hx.eq_of_initial hyp hz ht (by simp [h0.1]) (by rw [hzd, hd]; ring)
  obtain ⟨s, hs, hxs⟩ := hne
  exact hxs (by simpa using heq s hs)

/-- (4.9), (4.10): `x = ϱ sin φ`, `p x^Δ = ϱ cos φ` with `ϱ > 0`, `0 ≤ φ < 2π` on `T^κ`. -/
theorem exists_prufer {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hx : IsSolution T p q 0 x)
    (hne : ∃ t ∈ T, x t ≠ 0) :
    ∃ ϱ φ : ℝ → ℝ, ∀ t ∈ T.kappa, 0 < ϱ t ∧ 0 ≤ φ t ∧ φ t < 2 * Real.pi ∧
      x t = ϱ t * Real.sin (φ t) ∧ quasiDeriv T p x t = ϱ t * Real.cos (φ t) := by
  set z : ℝ → ℂ := fun s ↦ ⟨quasiDeriv T p x s, x s⟩
  refine ⟨fun s ↦ ‖z s‖, fun s ↦ if (z s).arg < 0 then (z s).arg + 2 * Real.pi else (z s).arg,
    fun t ht ↦ ?_⟩
  have hpos := sq_add_quasiDeriv_sq_pos hyp hx hne ht
  have hz0 : z t ≠ 0 := by
    intro h
    have h1 : (z t).re = 0 := by rw [h]; rfl
    have h2 : (z t).im = 0 := by rw [h]; rfl
    simp only [z] at h1 h2
    rw [h1, h2] at hpos
    norm_num at hpos
  have hs := Complex.norm_mul_sin_arg (z t)
  have hc := Complex.norm_mul_cos_arg (z t)
  have h1 := Complex.neg_pi_lt_arg (z t)
  have h2 := Complex.arg_le_pi (z t)
  have hpi := Real.pi_pos
  refine ⟨norm_pos_iff.mpr hz0, ?_, ?_, ?_, ?_⟩
  · dsimp only; split_ifs with h <;> linarith
  · dsimp only; split_ifs with h <;> linarith
  · dsimp only; split_ifs with h
    · rw [Real.sin_add_two_pi, hs]
    · rw [hs]
  · dsimp only; split_ifs with h
    · rw [Real.cos_add_two_pi, hc]
    · rw [hc]

/-- The square root of a positive `Δ`-differentiable function is `Δ`-differentiable. -/
theorem exists_hasDeltaDerivAt_sqrt {g : ℝ → ℝ} {g' t : ℝ} (hg : T.HasDeltaDerivAt g g' t)
    (ht : t ∈ T) (hpos : 0 < g t) : ∃ r', T.HasDeltaDerivAt (fun s ↦ √(g s)) r' t := by
  rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
  · refine ⟨g' / (2 * √(g t)), ?_⟩
    rw [T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ] at hg ⊢
    exact HasDerivWithinAt.sqrt hg hpos.ne'
  · exact ⟨_, (T.hasDeltaDerivAt_iff_of_isRightScattered hrs).mpr
      ⟨(hg.continuousWithinAt ht).sqrt, rfl⟩⟩

/-- The algebra behind (4.11). -/
theorem prufer_alg₁ {p q μ x X dx dX xσ ϱ ϱσ S Sσ C Cσ ϱ' S' C' : ℝ}
    (hx' : dx = X * p⁻¹) (h1 : dx = ϱ' * S + ϱσ * S') (hX' : dX = -q * xσ)
    (h2 : dX = ϱ' * C + ϱσ * C') (hxσ : xσ = x + μ * dx) (hxS : x = ϱ * S) (hXC : X = ϱ * C)
    (hϱσ : ϱσ = ϱ + μ * ϱ') (hSσ : Sσ = S + μ * S') (hCσ : Cσ = C + μ * C')
    (hn : Sσ ^ 2 + Cσ ^ 2 = 1) :
    ϱ' = ϱ * (1 / p * C * Sσ - q * S * Cσ - μ * q / p * C * Cσ - S' * Sσ - C' * Cσ) := by
  have E : ϱ' * (S * Sσ + C * Cσ) + ϱσ * (S' * Sσ + C' * Cσ) =
      ϱ * (1 / p * C * Sσ - q * S * Cσ - μ * q / p * C * Cσ) := by
    rw [← sub_eq_zero]
    have : Sσ * (ϱ' * S + ϱσ * S' - dx) + Cσ * (ϱ' * C + ϱσ * C' - dX) = 0 := by
      rw [← h1, ← h2]; ring
    rw [← this, hx', hX', hxσ, hx', hxS, hXC]; ring
  linear_combination E - ϱ' * hn + ϱ' * Sσ * hSσ + ϱ' * Cσ * hCσ - (S' * Sσ + C' * Cσ) * hϱσ

/-- The algebra behind (4.12). -/
theorem prufer_alg₂ {p q μ x X dx dX xσ ϱ ϱσ S Sσ C Cσ ϱ' S' C' : ℝ} (hϱ : ϱ ≠ 0)
    (hx' : dx = X * p⁻¹) (h1 : dx = ϱ' * S + ϱσ * S') (hX' : dX = -q * xσ)
    (h2 : dX = ϱ' * C + ϱσ * C') (hxσ : xσ = x + μ * dx) (hxS : x = ϱ * S) (hXC : X = ϱ * C)
    (hϱσ : ϱσ = ϱ + μ * ϱ') (hSσ : Sσ = S + μ * S') (hCσ : Cσ = C + μ * C') :
    S' * Cσ - C' * Sσ = 1 / p * C * Cσ + q * S * Sσ + μ * q / p * C * Sσ := by
  have E : ϱ' * (S * Cσ - C * Sσ) + ϱσ * (S' * Cσ - C' * Sσ) =
      ϱ * (1 / p * C * Cσ + q * S * Sσ + μ * q / p * C * Sσ) := by
    rw [← sub_eq_zero]
    have : Cσ * (ϱ' * S + ϱσ * S' - dx) - Sσ * (ϱ' * C + ϱσ * C' - dX) = 0 := by
      rw [← h1, ← h2]; ring
    rw [← this, hx', hX', hxσ, hx', hxS, hXC]; ring
  have E2 : ϱ * (S' * Cσ - C' * Sσ) =
      ϱ * (1 / p * C * Cσ + q * S * Sσ + μ * q / p * C * Sσ) := by
    linear_combination E - (S' * Cσ - C' * Sσ) * hϱσ - ϱ' * Sσ * hCσ + ϱ' * Cσ * hSσ
  exact mul_left_cancel₀ hϱ E2

/-- **Theorem 4.19** (Prüfer transformation). Let `x` be a nontrivial solution of (4.1) and put
`ϱ = √(x² + (p x^Δ)²)`, `S = x / ϱ = sin φ`, `C = p x^Δ / ϱ = cos φ`. Then at every
`t ∈ T^{κ²}`, `ϱ`, `S` and `C` are `Δ`-differentiable and (4.11), (4.12) hold. -/
theorem prufer {p q x : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hx : IsSolution T p q 0 x)
    (hne : ∃ t ∈ T, x t ≠ 0) {t : ℝ} (ht : t ∈ kappa2 T) :
    let ϱ : ℝ → ℝ := fun s ↦ Real.sqrt (x s ^ 2 + quasiDeriv T p x s ^ 2)
    let S : ℝ → ℝ := fun s ↦ x s / ϱ s
    let C : ℝ → ℝ := fun s ↦ quasiDeriv T p x s / ϱ s
    ∃ ϱ' S' C' : ℝ, T.HasDeltaDerivAt ϱ ϱ' t ∧ T.HasDeltaDerivAt S S' t ∧
      T.HasDeltaDerivAt C C' t ∧
      ϱ' = ϱ t * (1 / p t * C t * S (T.σ t) - q t * S t * C (T.σ t)
        - T.μ t * q t / p t * C t * C (T.σ t) - S' * S (T.σ t) - C' * C (T.σ t)) ∧
      S' * C (T.σ t) - C' * S (T.σ t) = 1 / p t * C t * C (T.σ t) + q t * S t * S (T.σ t)
        + T.μ t * q t / p t * C t * S (T.σ t) := by
  intro ϱ S C
  have htT : t ∈ T := T.kappa_subset ht.1
  have hσT : T.σ t ∈ T := T.sigma_mem htT
  have hp := hyp.ne_zero t htT
  have hpos : ∀ s ∈ T.kappa, 0 < x s ^ 2 + quasiDeriv T p x s ^ 2 :=
    fun s hs ↦ sq_add_quasiDeriv_sq_pos hyp hx hne hs
  have hϱpos : ∀ s ∈ T.kappa, 0 < ϱ s := fun s hs ↦ Real.sqrt_pos.mpr (hpos s hs)
  have hϱsq : ∀ s ∈ T.kappa, ϱ s ^ 2 = x s ^ 2 + quasiDeriv T p x s ^ 2 :=
    fun s hs ↦ Real.sq_sqrt (hpos s hs).le
  have dx := (hx.1.1 t ht.1).hasDeltaDerivAt
  have dX := (hx.1.3 t ht).hasDeltaDerivAt
  obtain ⟨ϱ', hϱd⟩ := exists_hasDeltaDerivAt_sqrt ((dx.mul dx htT).add (dX.mul dX htT)) htT
    (by have := hpos t ht.1; nlinarith)
  have hϱfun : (fun s ↦ √(x s * x s + quasiDeriv T p x s * quasiDeriv T p x s)) = ϱ := by
    funext s; simp only [ϱ, sq]
  rw [hϱfun] at hϱd
  have hϱt := (hϱpos t ht.1).ne'
  have hϱσ := (hϱpos _ ht.2).ne'
  have hSd := dx.div hϱd htT hϱt hϱσ
  have hCd := dX.div hϱd htT hϱt hϱσ
  refine ⟨ϱ', _, _, hϱd, hSd, hCd, ?_⟩
  set S' := (T.deltaDeriv x t * ϱ t - x t * ϱ') / (ϱ t * ϱ (T.σ t))
  set C' := (T.deltaDeriv (quasiDeriv T p x) t * ϱ t - quasiDeriv T p x t * ϱ') /
    (ϱ t * ϱ (T.σ t))
  -- product rules for `x = ϱ S` and `p x^Δ = ϱ C`
  have h1 : T.deltaDeriv x t = ϱ' * S t + ϱ (T.σ t) * S' :=
    ((hϱd.mul hSd htT).congr_kappa_real ht fun s hs ↦ by
      have := (hϱpos s hs).ne'; change ϱ s * (x s / ϱ s) = x s; field_simp).deltaDeriv_eq ht.1
  have h2 : T.deltaDeriv (quasiDeriv T p x) t = ϱ' * C t + ϱ (T.σ t) * C' :=
    ((hϱd.mul hCd htT).congr_kappa_real ht fun s hs ↦ by
      have := (hϱpos s hs).ne'
      change ϱ s * (quasiDeriv T p x s / ϱ s) = quasiDeriv T p x s; field_simp).deltaDeriv_eq ht.1
  have hx' : T.deltaDeriv x t = quasiDeriv T p x t * (p t)⁻¹ := by
    simp only [quasiDeriv]; field_simp
  have hX' : T.deltaDeriv (quasiDeriv T p x) t = -q t * x (T.σ t) := by
    have := hx.2 t ht; simp only [L, Pi.zero_apply] at this; linarith
  have hxσ := dx.apply_sigma htT
  have hϱσ' := hϱd.apply_sigma htT
  have hSσ := hSd.apply_sigma htT
  have hCσ := hCd.apply_sigma htT
  rw [smul_eq_mul] at hxσ hϱσ' hSσ hCσ
  have hxS : x t = ϱ t * S t := by change x t = ϱ t * (x t / ϱ t); field_simp
  have hXC : quasiDeriv T p x t = ϱ t * C t := by
    change quasiDeriv T p x t = ϱ t * (quasiDeriv T p x t / ϱ t); field_simp
  have hn : S (T.σ t) ^ 2 + C (T.σ t) ^ 2 = 1 := by
    change (x (T.σ t) / ϱ (T.σ t)) ^ 2 + (quasiDeriv T p x (T.σ t) / ϱ (T.σ t)) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, ← hϱsq _ ht.2, div_self (pow_ne_zero 2 hϱσ)]
  exact ⟨prufer_alg₁ hx' h1 hX' h2 hxσ hxS hXC hϱσ' hSσ hCσ hn,
    prufer_alg₂ hϱt hx' h1 hX' h2 hxσ hxS hXC hϱσ' hSσ hCσ⟩

end TimeScale.SelfAdjoint
