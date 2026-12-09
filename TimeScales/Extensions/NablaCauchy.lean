/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Extensions.NablaLeibniz

/-!
# A Mixed Self-Adjoint Equation (Bohner & Peterson, §8.4, Definition 8.51–Example 8.54)

Atıcı and Guseinov study the self-adjoint equation
`[p(t) x^Δ(t)]^∇ + q(t) x(t) = 0` on `T^κ_κ = T^κ ∩ T_κ` (8.11).

## Main definitions

* `TimeScale.kappaStar T`: the set `T^κ_κ = T^κ ∩ T_κ`.
* `TimeScale.Nabla.IsSolution T p q h x`: `x` solves `[p x^Δ]^∇ + q x = h` on `T^κ_κ`.
* `TimeScale.Nabla.IsCauchyFunction T p q k`: `k` is a Cauchy function for (8.11)
  (Definition 8.51).

## Main results

* `TimeScale.Nabla.isCauchyFunction_deltaIntegral_inv` (Example 8.52): the Cauchy function of
  `[p x^Δ]^∇ = 0` is `k(t, s) = ∫_s^t Δτ / p(τ)`; for `p = 1` it is `t - s`
  (`TimeScale.Nabla.isCauchyFunction_sub`).
* `TimeScale.Nabla.variation_of_constants` (Theorem 8.53).
* `TimeScale.Nabla.example_8_54`.

## Implementation notes

Definition 8.51 calls `k(·, s)` *the unique* solution of an initial value problem; no existence
and uniqueness theory for (8.11) is developed in the book, so `IsCauchyFunction` only asks that
`k(·, s)` solve the problem. Theorem 8.53 additionally assumes `k(s, s) = 0` for every `s ∈ T`
(Definition 8.51 gives it for `s ∈ T^κ_κ`; the proof uses it at `σ(t)`, which may be a
left-scattered maximum), and, as in Theorem 8.50, the regularity of the integrands
`k(t, s) h(s)` and `p(t) k^Δ(t, s) h(s)` that the parameter-integral rules need.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

/-- The set `T^κ_κ = T^κ ∩ T_κ`. -/
def kappaStar (T : TimeScale) : Set ℝ := T.kappa ∩ T.kappaSub

/-- Near a point of `T^κ`, all points of `T` lie in `T^κ`. -/
theorem eventually_mem_kappa {T : TimeScale} {t : ℝ} (ht : t ∈ T.kappa) :
    ∀ᶠ s in 𝓝[(T : Set ℝ)] t, s ∈ T.kappa := by
  by_cases hm : ∃ m, IsGreatest (T : Set ℝ) m ∧ ¬T.IsLeftDense m
  · obtain ⟨m, hm, hmld⟩ := hm
    have htm : t ≠ m := fun h ↦ ht.2 (h ▸ ⟨hm, hmld⟩)
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds htm), self_mem_nhdsWithin]
      with s hsm hsT
    refine ⟨hsT, fun ⟨hs, _⟩ ↦ hsm (le_antisymm (hm.2 hsT) (hs.2 hm.1))⟩
  · push Not at hm
    filter_upwards [self_mem_nhdsWithin] with s hsT
    exact ⟨hsT, fun ⟨h1, h2⟩ ↦ h2 (hm s h1)⟩

theorem rho_mem_kappa {T : TimeScale} {t : ℝ} (ht : t ∈ T.kappa) : T.ρ t ∈ T.kappa := by
  rcases eq_or_lt_of_le (T.rho_le t) with h | h
  · rwa [h]
  · exact T.mem_kappa_of_lt (T.rho_mem ht.1) ht.1 h

namespace Nabla

variable (T : TimeScale)

/-- `x` solves `[p(t) x^Δ(t)]^∇ + q(t) x(t) = h(t)` on `T^κ_κ`: `x` is delta differentiable on
`T^κ`, and `p x^Δ` has nabla derivative `h - q x` at every point of `T^κ_κ`. -/
def IsSolution (p q h x : ℝ → ℝ) : Prop :=
  (∀ t ∈ T.kappa, T.DeltaDifferentiableAt x t) ∧
    ∀ t ∈ T.kappaStar, T.HasNablaDerivAt (fun s ↦ p s * T.deltaDeriv x s) (h t - q t * x t) t

/-- **Definition 8.51**: `k` is a *Cauchy function* for (8.11) if for each `s ∈ T^κ_κ`,
`k(·, s)` solves (8.11) with `k(s, s) = 0` and `k^Δ(ρ(s), s) = 1 / p(ρ(s))`. -/
def IsCauchyFunction (p q : ℝ → ℝ) (k : ℝ → ℝ → ℝ) : Prop :=
  ∀ s ∈ T.kappaStar, IsSolution T p q 0 (fun t ↦ k t s) ∧ k s s = 0 ∧
    T.deltaDeriv (fun t ↦ k t s) (T.ρ s) = 1 / p (T.ρ s)

/-- **Example 8.52**: if `p ≠ 0` on `T` and `1/p` is rd-continuous, then
`k(t, s) = ∫_s^t Δτ / p(τ)` is the Cauchy function for `[p x^Δ]^∇ = 0`. -/
theorem isCauchyFunction_deltaIntegral_inv {p : ℝ → ℝ} (hp : ∀ t ∈ T, p t ≠ 0)
    (hp' : T.IsRdContinuous fun t ↦ 1 / p t) :
    IsCauchyFunction T p 0 fun t s ↦ T.deltaIntegral (fun τ ↦ 1 / p τ) s t := by
  intro s hs
  have hd : ∀ t ∈ T, T.HasDeltaDerivAt (fun t ↦ T.deltaIntegral (fun τ ↦ 1 / p τ) s t)
      (1 / p t) t := fun t ht ↦ T.hasDeltaDerivAt_deltaIntegral hp' hs.1.1 ht
  have hdd : ∀ t ∈ T.kappa, T.deltaDeriv (fun t ↦ T.deltaIntegral (fun τ ↦ 1 / p τ) s t) t =
      1 / p t := fun t ht ↦ (hd t ht.1).deltaDeriv_eq ht
  refine ⟨⟨fun t ht ↦ (hd t ht.1).deltaDifferentiableAt, fun t ht ↦ ?_⟩,
    T.deltaIntegral_self _ _, hdd _ (rho_mem_kappa hs.1)⟩
  have h1 : T.HasNablaDerivAt (fun _ ↦ (1 : ℝ)) 0 t := hasNablaDerivAt_const 1
  simp only [Pi.zero_apply, zero_mul, sub_zero]
  refine Alpha.HasAlphaDerivAt.congr_of_eventuallyEq h1 ?_ ?_
  · filter_upwards [eventually_mem_kappa ht.1] with u hu
    rw [hdd u hu, mul_one_div_cancel (hp u hu.1)]
  · rw [hdd _ (rho_mem_kappa ht.1), mul_one_div_cancel (hp _ (T.rho_mem ht.1.1))]

/-- **Example 8.52**, special case: `k(t, s) = t - s` is the Cauchy function for
`(x^Δ)^∇ = 0`. -/
theorem isCauchyFunction_sub : IsCauchyFunction T (fun _ ↦ 1) 0 fun t s ↦ t - s := by
  intro s hs
  have hd : ∀ t, T.HasDeltaDerivAt (fun t ↦ t - s) 1 t := fun t ↦ by
    simpa using (hasDeltaDerivAt_id T t).sub (hasDeltaDerivAt_const T s t)
  have hdd : ∀ t ∈ T.kappa, T.deltaDeriv (fun t ↦ t - s) t = 1 := fun t ht ↦
    (hd t).deltaDeriv_eq ht
  refine ⟨⟨fun t _ ↦ (hd t).deltaDifferentiableAt, fun t ht ↦ ?_⟩, sub_self s,
    by rw [hdd _ (rho_mem_kappa hs.1)]; norm_num⟩
  simp only [Pi.zero_apply, zero_mul, sub_zero, one_mul]
  refine Alpha.HasAlphaDerivAt.congr_of_eventuallyEq
    (hasNablaDerivAt_const (T := T) (t := t) (1 : ℝ)) ?_ ?_
  · filter_upwards [eventually_mem_kappa ht.1] with u hu
    rw [hdd u hu]
  · rw [hdd _ (rho_mem_kappa ht.1)]

/-- **Theorem 8.53 (variation of constants)**: let `a ∈ T^κ_κ`, let `k` be a Cauchy function
for (8.11) with `k(s, s) = 0` on `T`, and let `p ≠ 0` on `T`. Then
`x(t) = ∫_a^t k(t, s) h(s) ∇s` solves `[p x^Δ]^∇ + q x = h` with `x(a) = x^Δ(a) = 0`.

Write `k^Δ(t, s)` for the delta derivative of `k(·, s)` at `t`. The proof differentiates `x`
by Theorem 8.50 (iii) and `p x^Δ` by Theorem 8.50 (iv); we assume the hypotheses of these rules
for the integrands `k(t, s) h(s)` (with derivative `k^Δ(t, s) h(s)`) and
`p(t) k^Δ(t, s) h(s)` (with derivative `-q(t) k(t, s) h(s)`, as Definition 8.51 gives). -/
theorem variation_of_constants {p q h : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {a : ℝ}
    (hk : IsCauchyFunction T p q k) (hk0 : ∀ s ∈ T, k s s = 0) (hp : ∀ t ∈ T, p t ≠ 0)
    (ha : a ∈ T.kappaStar)
    (hF : ∀ t ∈ T, T.IsLdContinuous fun s ↦ k t s * h s)
    (hF' : ∀ t ∈ T, T.IsLdContinuous fun s ↦ T.deltaDeriv (fun t ↦ k t s) t * h s)
    (huF : ∀ t ∈ T.kappa, ∀ ε > 0, ∀ᶠ u in 𝓝[(T : Set ℝ)] t, ∀ r ∈ T, min t a < r →
      r ≤ max t a → ‖k (T.σ t) r * h r - k u r * h r -
        (T.σ t - u) • (T.deltaDeriv (fun t ↦ k t r) t * h r)‖ ≤ ε * |T.σ t - u|)
    (hbF : ∀ t ∈ T.kappa, ∃ M, ∀ᶠ z in 𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t),
      ‖k z.1 z.2 * h z.2‖ ≤ M)
    (hcF : ∀ t ∈ T.kappa, T.σ t = t → ContinuousWithinAt
      (Function.uncurry fun t s ↦ k t s * h s) ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t))
    (huG : ∀ t ∈ T.kappaStar, ∀ ε > 0, ∀ᶠ u in 𝓝[(T : Set ℝ)] t, ∀ r ∈ T, min t a < r →
      r ≤ max t a → ‖p (T.ρ t) * T.deltaDeriv (fun t ↦ k t r) (T.ρ t) * h r -
        p u * T.deltaDeriv (fun t ↦ k t r) u * h r - (T.ρ t - u) • -(q t * k t r * h r)‖ ≤
        ε * |T.ρ t - u|)
    (hbG : ∀ t ∈ T.kappaStar, ∃ M, ∀ᶠ z in 𝓝[(T : Set ℝ) ×ˢ (T : Set ℝ)] (t, t),
      ‖p z.1 * T.deltaDeriv (fun t ↦ k t z.2) z.1 * h z.2‖ ≤ M)
    (hcG : ∀ t ∈ T.kappaStar, T.ρ t = t → ContinuousWithinAt
      (Function.uncurry fun t s ↦ p t * T.deltaDeriv (fun t ↦ k t s) t * h s)
      ((T : Set ℝ) ×ˢ (T : Set ℝ)) (t, t)) :
    IsSolution T p q h (fun t ↦ T.nablaIntegral (fun s ↦ k t s * h s) a t) ∧
      T.nablaIntegral (fun s ↦ k a s * h s) a a = 0 ∧
      T.deltaDeriv (fun t ↦ T.nablaIntegral (fun s ↦ k t s * h s) a t) a = 0 := by
  set x := fun t ↦ T.nablaIntegral (fun s ↦ k t s * h s) a t with hx
  have haT : a ∈ T := ha.1.1
  -- `x^Δ(t) = ∫_a^t k^Δ(t, s) h(s) ∇s` on `T^κ` (Theorem 8.50 (iii)).
  have hdx : ∀ t ∈ T.kappa, T.HasDeltaDerivAt x
      (T.nablaIntegral (fun s ↦ T.deltaDeriv (fun t ↦ k t s) t * h s) a t) t := by
    intro t ht
    have := T.hasDeltaDerivAt_nablaIntegral_param (f := fun t s ↦ k t s * h s)
      (f' := fun t s ↦ T.deltaDeriv (fun t ↦ k t s) t * h s) haT ht.1 hF (hF' t ht.1)
      (huF t ht) (hbF t ht) (hcF t ht)
    rwa [hk0 _ (T.sigma_mem ht.1), zero_mul, add_zero] at this
  have hddx : ∀ t ∈ T.kappa, T.deltaDeriv x t =
      T.nablaIntegral (fun s ↦ T.deltaDeriv (fun t ↦ k t s) t * h s) a t :=
    fun t ht ↦ (hdx t ht).deltaDeriv_eq ht
  refine ⟨⟨fun t ht ↦ (hdx t ht).deltaDifferentiableAt, fun t ht ↦ ?_⟩, nablaIntegral_self _,
    by rw [hddx a ha.1, nablaIntegral_self]⟩
  -- `p x^Δ` by Theorem 8.50 (iv).
  have hGld : ∀ u ∈ T, T.IsLdContinuous fun s ↦ p u * T.deltaDeriv (fun t ↦ k t s) u * h s := by
    intro u hu
    have := (hF' u hu).comp_continuous (h := fun y ↦ p u * y) (continuous_const.mul continuous_id)
    simpa only [mul_assoc] using this
  have hG'ld : T.IsLdContinuous fun s ↦ -(q t * k t s * h s) := by
    have := (hF t ht.1.1).comp_continuous (h := fun y ↦ -(q t * y))
      (continuous_const.mul continuous_id).neg
    simpa only [mul_assoc] using this
  have hG := T.hasNablaDerivAt_nablaIntegral_param
    (f := fun t s ↦ p t * T.deltaDeriv (fun t ↦ k t s) t * h s)
    (f' := fun t s ↦ -(q t * k t s * h s)) haT ht.1.1 hGld hG'ld
    (huG t ht) (hbG t ht) (hcG t ht)
  have hρ := hk t ht
  rw [hρ.2.2, mul_one_div_cancel (hp _ (T.rho_mem ht.1.1)), one_mul] at hG
  have hint : T.nablaIntegral (fun s ↦ -(q t * k t s * h s)) a t = -(q t * x t) := by
    rw [T.nablaIntegral_neg, hx]
    simp only [mul_assoc]
    rw [show (fun s ↦ q t * (k t s * h s)) = fun s ↦ q t • (k t s * h s) from rfl,
      T.nablaIntegral_const_smul, smul_eq_mul]
  rw [hint, neg_add_eq_sub] at hG
  refine Alpha.HasAlphaDerivAt.congr_of_eventuallyEq hG ?_ ?_
  · filter_upwards [eventually_mem_kappa ht.1] with u hu
    rw [hddx u hu, show (fun s ↦ p u * T.deltaDeriv (fun t ↦ k t s) u * h s) =
      fun s ↦ p u • (T.deltaDeriv (fun t ↦ k t s) u * h s) by ext; simp [mul_assoc],
      T.nablaIntegral_const_smul, smul_eq_mul]
  · rw [hddx _ (rho_mem_kappa ht.1), show (fun s ↦ p (T.ρ t) *
      T.deltaDeriv (fun t ↦ k t s) (T.ρ t) * h s) =
      fun s ↦ p (T.ρ t) • (T.deltaDeriv (fun t ↦ k t s) (T.ρ t) * h s) by ext; simp [mul_assoc],
      T.nablaIntegral_const_smul, smul_eq_mul]

/-! ### Example 8.54 -/

private theorem sum_Ioc_zero_eq_sum_range (g : ℤ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Ioc (0 : ℤ) n, g k = ∑ i ∈ Finset.range n, g ((i : ℤ) + 1) := by
  refine Finset.sum_nbij' (fun k : ℤ ↦ (k - 1).toNat) (fun i : ℕ ↦ (i : ℤ) + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢; omega
  · intro i hi; simp only [Finset.mem_Ioc, Finset.mem_range] at hi ⊢; omega
  · intro k hk; simp only [Finset.mem_Ioc] at hk; omega
  · intro i _; simp
  · intro k hk; simp only [Finset.mem_Ioc] at hk; congr 1; omega

private theorem sum_range_sub_mul (c : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (c - ((i : ℝ) + 1)) * ((i : ℝ) + 1) =
      c * (n * (n + 1) / 2) - n * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **Example 8.54**: on `T = ℤ`, the variation of constants formula with the Cauchy function
`k(t, s) = t - s` of `(x^Δ)^∇ = 0` gives `x(t) = ∫_0^t (t - s) s ∇s = (t + 1) t (t - 1) / 3!`,
which solves `(x^Δ)^∇ = t`, `x(0) = x^Δ(0) = 0`. -/
theorem example_8_54 :
    (∀ n : ℕ, integers.nablaIntegral (fun s ↦ ((n : ℝ) - s) * s) 0 n =
      ((n : ℝ) + 1) * n * (n - 1) / 6) ∧
    IsSolution integers (fun _ ↦ 1) 0 id (fun t ↦ (t + 1) * t * (t - 1) / 6) ∧
      (fun t : ℝ ↦ (t + 1) * t * (t - 1) / 6) 0 = 0 ∧
      integers.deltaDeriv (fun t : ℝ ↦ (t + 1) * t * (t - 1) / 6) 0 = 0 := by
  set x : ℝ → ℝ := fun t ↦ (t + 1) * t * (t - 1) / 6 with hx
  have hd : ∀ n : ℤ, integers.deltaDeriv x n = ((n : ℝ) + 1) * n / 2 := by
    intro n
    rw [(hasDeltaDerivAt_integers x n).deltaDeriv_eq (by rw [kappa_integers]; simp)]
    simp only [hx]; ring
  refine ⟨fun n ↦ ?_, ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, by simp [hx], ?_⟩
  · have := integers_nablaIntegral_eq_sum (fun s ↦ ((n : ℝ) - s) * s) (m := 0) (n := n)
      (by positivity)
    push_cast at this
    rw [this, sum_Ioc_zero_eq_sum_range]
    push_cast
    rw [sum_range_sub_mul]
    ring
  · rw [kappa_integers] at ht
    obtain ⟨n, rfl⟩ := ht
    exact (hasDeltaDerivAt_integers x n).deltaDifferentiableAt
  · obtain ⟨n, rfl⟩ := ht.1.1
    have := hasNablaDerivAt_integers (fun s ↦ 1 * integers.deltaDeriv x s) n
    convert this using 1
    have e : ((n : ℝ) - 1) = ((n - 1 : ℤ) : ℝ) := by push_cast; ring
    rw [e, hd, hd]
    simp only [id, Pi.zero_apply, zero_mul, sub_zero, one_mul]
    push_cast; ring
  · have := hd 0
    simpa using this

private theorem sum_Ico_zero_eq_sum_range (g : ℤ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Ico (0 : ℤ) n, g k = ∑ i ∈ Finset.range n, g (i : ℤ) := by
  refine Finset.sum_nbij' (fun k : ℤ ↦ k.toNat) (fun i : ℕ ↦ (i : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
  · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
  · intro k hk; simp only [Finset.mem_Ico] at hk; omega
  · intro i _; simp
  · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega

private theorem nablaIntegral_id_integers (i : ℕ) :
    integers.nablaIntegral id 0 (i : ℝ) = (i : ℝ) * (i + 1) / 2 := by
  have := integers_nablaIntegral_eq_sum (id : ℝ → ℝ) (m := 0) (n := i) (by positivity)
  push_cast at this
  rw [this, sum_Ioc_zero_eq_sum_range]
  clear this
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ, ih]; push_cast; simp only [id]; ring

private theorem sum_range_half (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) * (i + 1) / 2 = ((n : ℝ) + 1) * n * (n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **Exercise 8.55**: integrating `(x^Δ)^∇ = t` first with the nabla integral and then with the
delta integral solves the initial value problem of Example 8.54: every solution with
`x(0) = x^Δ(0) = 0` satisfies `x(t) = ∫_0^t (∫_0^s τ ∇τ) Δs = (t + 1) t (t - 1) / 3!` for
`t ∈ ℕ`. -/
theorem exercise_8_55 {x : ℝ → ℝ} (hx : IsSolution integers (fun _ ↦ 1) 0 id x) (hx0 : x 0 = 0)
    (hxΔ0 : integers.deltaDeriv x 0 = 0) (n : ℕ) :
    x n = integers.deltaIntegral (fun s ↦ integers.nablaIntegral id 0 s) 0 n ∧
      x n = ((n : ℝ) + 1) * n * (n - 1) / 6 := by
  have hmem : ∀ k : ℤ, (k : ℝ) ∈ integers := fun k ↦ intCast_mem_integers k
  have hmem0 : (0 : ℝ) ∈ integers := by simpa using hmem 0
  have hF : ∀ t ∈ integers.kappaSub,
      integers.HasNablaDerivAt (integers.deltaDeriv x) (id t) t := by
    intro t ht
    have h := hx.2 t ⟨by rw [kappa_integers]; exact integers.kappaSub_subset ht, ht⟩
    simpa using h
  have hd : ∀ k : ℤ, integers.deltaDeriv x k = integers.nablaIntegral id 0 k := by
    intro k
    rw [nablaIntegral_eq_sub_of_hasNablaDerivAt (IsLdContinuous.of_continuous continuous_id) hF
      hmem0 (hmem k), hxΔ0, sub_zero]
  have hrd : integers.IsRdContinuous (integers.deltaDeriv x) :=
    IsRdContinuous.of_continuousOn fun t ht ↦ by
      obtain ⟨k, rfl⟩ := ht; exact continuousWithinAt_integers _ k
  have hX : ∀ t ∈ integers.kappa, integers.HasDeltaDerivAt x (integers.deltaDeriv x t) t :=
    fun t ht ↦ (hx.1 t ht).hasDeltaDerivAt
  have h1 : x n = integers.deltaIntegral (integers.deltaDeriv x) 0 n := by
    rw [integers.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrd hX hmem0 (by exact_mod_cast hmem n),
      hx0, sub_zero]
  have e2 := integers_deltaIntegral_eq_sum (fun s ↦ integers.nablaIntegral id 0 s) (m := 0)
    (n := n) (by positivity)
  push_cast at e2
  have h2 : integers.deltaIntegral (integers.deltaDeriv x) 0 n =
      integers.deltaIntegral (fun s ↦ integers.nablaIntegral id 0 s) 0 n := by
    have e1 := integers_deltaIntegral_eq_sum (integers.deltaDeriv x) (m := 0) (n := n)
      (by positivity)
    push_cast at e1
    rw [e1, e2]
    exact Finset.sum_congr rfl fun k _ ↦ hd k
  refine ⟨h1.trans h2, ?_⟩
  rw [h1, h2, e2, sum_Ico_zero_eq_sum_range (fun k : ℤ ↦ integers.nablaIntegral id 0 (k : ℝ))]
  simp only [Int.cast_natCast, nablaIntegral_id_integers]
  exact sum_range_half n

end Nabla

end TimeScale
