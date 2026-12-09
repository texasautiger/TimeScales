/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Inequalities.Lyapunov

/-!
# Upper and lower solutions (Bohner & Peterson, §6.6, uniqueness part)

We consider the second order equation (6.13), `x^ΔΔ = f(t, x^σ)`, and the boundary value problem
(6.14), `x^ΔΔ = f(t, x^σ)` on `[a, b]`, `x(a) = A`, `x(σ²(b)) = B`.

## Main definitions

* `TimeScale.Inequalities.IsC2rd T x x' x''`: `x ∈ C²_rd` with `x^Δ = x'`, `x^ΔΔ = x''`.
* `TimeScale.Inequalities.IsBVPSolution T f a b A B x x' x''`: `x` solves (6.14).
* `TimeScale.Inequalities.IsLowerSolution`, `TimeScale.Inequalities.IsUpperSolution`
  (Definition 6.53).

## Main statements

* `TimeScale.Inequalities.bvp_unique` (Theorem 6.57, uniqueness): if `f(t, ·)` is nondecreasing
  for each `t ∈ [a, b]`, then (6.14) has at most one solution on `[a, σ²(b)]`.
* `TimeScale.Inequalities.bvp_unique_cubic` (Example 6.58, uniqueness).

## Implementation notes

The existence results of §6.6 (Theorems 6.50, 6.54, 6.57 (existence), 6.59, Corollary 6.52,
Example 6.56) rest on the Schauder–Tychonov fixed point theorem (Theorem 6.49), which is not in
Mathlib; Theorem 6.61 rests on hypotheses about continuous dependence of initial value problems
and on the Cauchy function of Chapter 4. These are not formalized here; see
`FORMALIZATION_NOTES.md`.

The book proves uniqueness in Theorem 6.57 for `f(t, ·)` strictly increasing, by a maximum
principle with four cases. We prove it for `f(t, ·)` nondecreasing by an energy argument:
for the difference `z` of two solutions, `(z z^Δ)^Δ = (z^Δ)² + z^σ z^ΔΔ ≥ (z^Δ)²`, so
`∫_a^{σ(b)} (z^Δ)² ≤ z(σ(b)) z^Δ(σ(b)) ≤ 0`, and Lemma 6.37 gives `z = 0`. In particular
Example 6.58 needs only `c, d ≥ 0` (the book adds `c + d > 0`). Neither proof needs `f` to be
continuous for uniqueness.

Solutions are `C²_rd` on all of `T` (`x^Δ = x'` and `x'^Δ = x''` on `T^κ`, `x''` rd-continuous)
and satisfy the equation on `[a, b] ∩ T`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeScale.Inequalities

open TimeScale

variable {T : TimeScale}

/-- `x ∈ C²_rd` with `x^Δ = x'` and `x^ΔΔ = x''` on `T^κ`. -/
structure IsC2rd (T : TimeScale) (x x' x'' : ℝ → ℝ) : Prop where
  hasDeltaDerivAt : ∀ t ∈ T.kappa, T.HasDeltaDerivAt x (x' t) t
  hasDeltaDerivAt_deriv : ∀ t ∈ T.kappa, T.HasDeltaDerivAt x' (x'' t) t
  rdContinuous : T.IsRdContinuous x''

/-- `x` solves the boundary value problem (6.14):
`x^ΔΔ = f(t, x^σ)` on `[a, b]`, `x(a) = A`, `x(σ²(b)) = B`. -/
structure IsBVPSolution (T : TimeScale) (f : ℝ → ℝ → ℝ) (a b A B : ℝ) (x x' x'' : ℝ → ℝ) :
    Prop extends IsC2rd T x x' x'' where
  eq : ∀ t ∈ (T : Set ℝ) ∩ Icc a b, x'' t = f t (x (T.σ t))
  left : x a = A
  right : x (T.σ (T.σ b)) = B

/-- **Definition 6.53.** `α ∈ C²_rd` is a *lower solution* of (6.13) on `[a, σ²(b)]` if
`α^ΔΔ(t) ≥ f(t, α^σ(t))` for all `t ∈ [a, b]`. -/
def IsLowerSolution (T : TimeScale) (f : ℝ → ℝ → ℝ) (a b : ℝ) (α α' α'' : ℝ → ℝ) : Prop :=
  IsC2rd T α α' α'' ∧ ∀ t ∈ (T : Set ℝ) ∩ Icc a b, f t (α (T.σ t)) ≤ α'' t

/-- **Definition 6.53.** `β ∈ C²_rd` is an *upper solution* of (6.13) on `[a, σ²(b)]` if
`β^ΔΔ(t) ≤ f(t, β^σ(t))` for all `t ∈ [a, b]`. -/
def IsUpperSolution (T : TimeScale) (f : ℝ → ℝ → ℝ) (a b : ℝ) (β β' β'' : ℝ → ℝ) : Prop :=
  IsC2rd T β β' β'' ∧ ∀ t ∈ (T : Set ℝ) ∩ Icc a b, β'' t ≤ f t (β (T.σ t))

/-- A solution of (6.14) is both a lower and an upper solution of (6.13). -/
theorem IsBVPSolution.isLowerSolution {f : ℝ → ℝ → ℝ} {a b A B : ℝ} {x x' x'' : ℝ → ℝ}
    (hx : IsBVPSolution T f a b A B x x' x'') : IsLowerSolution T f a b x x' x'' :=
  ⟨hx.toIsC2rd, fun t ht ↦ (hx.eq t ht).ge⟩

theorem IsBVPSolution.isUpperSolution {f : ℝ → ℝ → ℝ} {a b A B : ℝ} {x x' x'' : ℝ → ℝ}
    (hx : IsBVPSolution T f a b A B x x' x'') : IsUpperSolution T f a b x x' x'' :=
  ⟨hx.toIsC2rd, fun t ht ↦ (hx.eq t ht).le⟩

/-- **Theorem 6.57** (uniqueness). Let `a ≤ b` in `T` and suppose `f(t, ·)` is nondecreasing for
each `t ∈ [a, b] ∩ T`. Then any two solutions of (6.14) agree on `[a, σ²(b)] ∩ T`. -/
theorem bvp_unique {f : ℝ → ℝ → ℝ} {a b A B : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hf : ∀ t ∈ (T : Set ℝ) ∩ Icc a b, Monotone (f t))
    {x x' x'' y y' y'' : ℝ → ℝ} (hx : IsBVPSolution T f a b A B x x' x'')
    (hy : IsBVPSolution T f a b A B y y' y'') :
    ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → x t = y t := by
  -- the difference `z = x - y`
  set z : ℝ → ℝ := fun t ↦ x t - y t
  set z' : ℝ → ℝ := fun t ↦ x' t - y' t
  set z'' : ℝ → ℝ := fun t ↦ x'' t - y'' t
  have hz : ∀ t ∈ T.kappa, T.HasDeltaDerivAt z (z' t) t :=
    fun t ht ↦ (hx.hasDeltaDerivAt t ht).sub (hy.hasDeltaDerivAt t ht)
  have hz' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt z' (z'' t) t :=
    fun t ht ↦ (hx.hasDeltaDerivAt_deriv t ht).sub (hy.hasDeltaDerivAt_deriv t ht)
  have hz''rd : T.IsRdContinuous z'' := hx.rdContinuous.sub hy.rdContinuous
  have hz'rd : T.IsRdContinuous z' :=
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt hz')
  have hzrd : T.IsRdContinuous z :=
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt hz)
  have hza : z a = 0 := by simp [z, hx.left, hy.left]
  have hzB : z (T.σ (T.σ b)) = 0 := by simp [z, hx.right, hy.right]
  set c := T.σ b
  have hcT : c ∈ T := T.sigma_mem hb
  have hac : a ≤ c := hab.trans (T.le_sigma b)
  -- `z^σ z^ΔΔ ≥ 0` on `[a, b] = [a, σ(b)) ∩ T`
  have hsign : ∀ t ∈ (T : Set ℝ) ∩ Ico a c, 0 ≤ z (T.σ t) * z'' t := by
    intro t ⟨htT, hat, htc⟩
    have htb : t ≤ b := by
      by_contra h
      push Not at h
      exact absurd htT (T.not_mem_of_lt_of_lt_sigma h htc)
    have ht : t ∈ (T : Set ℝ) ∩ Icc a b := ⟨htT, hat, htb⟩
    simp only [z, z'', hx.eq t ht, hy.eq t ht]
    rcases le_total (x (T.σ t)) (y (T.σ t)) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hf t ht h])
    · exact mul_nonneg (by linarith) (by linarith [hf t ht h])
  -- energy identity on `[a, σ(b)]`
  let E' : ℝ → ℝ := fun t ↦ z' t * z' t + z (T.σ t) * z'' t
  have hE : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (fun s ↦ z s * z' s) (E' t) t :=
    fun t ht ↦ (hz t ht).mul (hz' t ht) ht.1
  have hE'rd : T.IsRdContinuous E' := (hz'rd.mul hz'rd).add (hzrd.sigmaComp.mul hz''rd)
  have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hE'rd hE ha hcT
  rw [hza, zero_mul, sub_zero] at hftc
  have hsq : T.IsRdContinuous (fun t ↦ z' t ^ 2) := hz'rd.pow 2
  have hle : T.deltaIntegral (fun t ↦ z' t ^ 2) a c ≤ T.deltaIntegral E' a c :=
    T.deltaIntegral_mono hsq hE'rd ha hcT hac fun t ht ↦ by
      have := hsign t ht
      simp only [E']
      nlinarith
  -- `z(σ b) z^Δ(σ b) ≤ 0`
  have hend : z c * z' c ≤ 0 := by
    by_cases hck : c ∈ T.kappa
    · have hσ := (hz c hck).apply_sigma hcT
      rw [smul_eq_mul, hzB] at hσ
      have : z c = -(T.μ c * z' c) := by linarith
      rw [this]
      nlinarith [T.mu_nonneg c, sq_nonneg (z' c)]
    · have hσc : T.σ c = c := by
        rcases T.sigma_eq_self_or_isRightScattered hcT with h | h
        · exact h
        · exact absurd (T.mem_kappa_of_isRightScattered h) hck
      rw [hσc] at hzB
      rw [hzB, zero_mul]
  have hint0 : T.deltaIntegral (fun t ↦ z' t ^ 2) a c ≤ 0 := by linarith
  -- Lemma 6.37 on `[a, t]` for `t ∈ (a, σ(b)]`
  intro t ht hat htB
  suffices h : z t = 0 by simp only [z] at h; linarith
  rcases hat.eq_or_lt with rfl | hat'
  · exact hza
  rcases htB.eq_or_lt with rfl | htB'
  · exact hzB
  have htc : t ≤ c := by
    by_contra h
    push Not at h
    exact absurd ht (T.not_mem_of_lt_of_lt_sigma h htB')
  have h1 := sq_sub_div_le_deltaIntegral hz'rd hz ha ht hat'
  rw [hza, sub_zero] at h1
  have h2 : T.deltaIntegral (fun t ↦ z' t ^ 2) a t ≤ T.deltaIntegral (fun t ↦ z' t ^ 2) a c := by
    rw [← T.deltaIntegral_add_adjacent hsq ha ht hcT]
    have := deltaIntegral_nonneg hsq ht hcT htc (fun s _ ↦ sq_nonneg (z' s))
    linarith
  have h3 : z t ^ 2 / (t - a) ≤ 0 := by linarith
  have h4 : z t ^ 2 ≤ 0 := by
    rwa [div_le_iff₀ (by linarith), zero_mul] at h3
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h4 (sq_nonneg _))

/-- **Example 6.58** (uniqueness). If `c, d ≥ 0` on `[a, b]`, then the boundary value problem
`x^ΔΔ = c(t) x^σ + d(t) (x^σ)³ + e(t)`, `x(a) = A`, `x(σ²(b)) = B` has at most one solution. -/
theorem bvp_unique_cubic {c d e : ℝ → ℝ} {a b A B : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hc : ∀ t ∈ (T : Set ℝ) ∩ Icc a b, 0 ≤ c t) (hd : ∀ t ∈ (T : Set ℝ) ∩ Icc a b, 0 ≤ d t)
    {x x' x'' y y' y'' : ℝ → ℝ}
    (hx : IsBVPSolution T (fun t u ↦ c t * u + d t * u ^ 3 + e t) a b A B x x' x'')
    (hy : IsBVPSolution T (fun t u ↦ c t * u + d t * u ^ 3 + e t) a b A B y y' y'') :
    ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → x t = y t := by
  refine bvp_unique ha hb hab (fun t ht u v huv ↦ ?_) hx hy
  have h3 : u ^ 3 ≤ v ^ 3 := by
    have := Odd.pow_le_pow (n := 3) (by decide) |>.mpr huv
    exact this
  have := mul_le_mul_of_nonneg_left huv (hc t ht)
  have := mul_le_mul_of_nonneg_left h3 (hd t ht)
  linarith

end TimeScale.Inequalities
