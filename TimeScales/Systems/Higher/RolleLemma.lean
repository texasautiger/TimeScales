/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Higher.Rolle

/-!
# Lemma 5.124 in full (Bohner & Peterson, §5.5)

Let `y` be `n` times `Δ`-differentiable, `D k = y^{Δ^k}`, `t ∈ T` and `k ≤ n + 1`. Then

`y^{Δ^i}(t) = 0` for `0 ≤ i < k`  iff  `y^{Δ^{k-1-i}}(σ^i(t)) = 0` for `0 ≤ i < k`,

and in this case (when `k ≤ n`) `y^{Δ^{k-l}}(σ^l(t)) = (∏_{i<l} μ(σ^i(t))) y^{Δ^k}(t)` for
`l ≤ k`.

The right-hand condition is the "anti-diagonal" of the table `y^{Δ^a}(σ^b(t))`, `a + b = k - 1`.
This reading makes both directions true at every point, including right-dense ones, and matches
the product formula that the book states "in this case". See note 84 in `FORMALIZATION_NOTES.md`.

## Main statements

* `TimeScale.Systems.chain_sigma_eq`: `y^{Δ^a}(σ(s)) = y^{Δ^a}(s) + μ(s) y^{Δ^{a+1}}(s)` for every `s ∈ T`
  (also at the maximum of `T`, where `σ(s) = s` and `μ(s) = 0`).
* `TimeScale.Systems.chain_eq_zero_iff_antidiag` (Lemma 5.124).
* `TimeScale.Systems.chain_iterate_sigma_eq_prod` (the product formula of Lemma 5.124).
-/

@[expose] public section
open Set Filter Topology

namespace TimeScale.Systems

open TimeScale

variable {T : TimeScale}

/-- `y^{Δ^a}(σ(s)) = y^{Δ^a}(s) + μ(s) y^{Δ^{a+1}}(s)` for every `s ∈ T`. -/
theorem chain_sigma_eq {D : ℕ → ℝ → ℝ} {n : ℕ} (hD : IsDeltaChain T D n) {a : ℕ} (ha : a < n)
    {s : ℝ} (hs : s ∈ T) : D a (T.σ s) = D a s + T.μ s * D (a + 1) s := by
  by_cases hκ : s ∈ T.kappa
  · rw [hD.sigma ha hκ, smul_eq_mul]
  · have h := sigma_eq_self_of_not_mem_kappa hs hκ
    have hμ : T.μ s = 0 := by simp [TimeScale.μ, h]
    rw [h, hμ, zero_mul, add_zero]

/-- **Lemma 5.124.** For `k ≤ n + 1`: `y^{Δ^i}(t) = 0` for all `i < k` if and only if
`y^{Δ^{k-1-i}}(σ^i(t)) = 0` for all `i < k`. -/
theorem chain_eq_zero_iff_antidiag {D : ℕ → ℝ → ℝ} {n k : ℕ} (hD : IsDeltaChain T D n)
    (hk : k ≤ n + 1) {t : ℝ} (ht : t ∈ T) :
    (∀ i < k, D i t = 0) ↔ ∀ i < k, D (k - 1 - i) (T.σ^[i] t) = 0 := by
  constructor
  · intro h0 i hi
    exact chain_iterate_sigma_eq_zero hD hk ht h0 i (k - 1 - i) (by omega)
  · intro h
    -- Downward induction on the anti-diagonals `a + b = k - 1 - d`.
    have key : ∀ d a b, a + b + d = k - 1 → b < k → D a (T.σ^[b] t) = 0 := by
      intro d
      induction d with
      | zero =>
        intro a b hab hb
        have := h b hb
        rwa [show k - 1 - b = a by omega] at this
      | succ d ih =>
        intro a b hab hb
        have hτ := iterate_sigma_mem ht b
        have e := chain_sigma_eq hD (a := a) (by omega) hτ
        rw [← Function.iterate_succ_apply' T.σ b t, ih a (b + 1) (by omega) (by omega),
          ih (a + 1) b (by omega) hb, mul_zero, add_zero] at e
        exact e.symm
    intro i hi
    exact key (k - 1 - i) i 0 (by omega) (by omega)

/-- **Lemma 5.124 (product formula).** If `y^{Δ^i}(t) = 0` for `i < k` and `k ≤ n`, then
`y^{Δ^{k-l}}(σ^l(t)) = (∏_{i<l} μ(σ^i(t))) y^{Δ^k}(t)` for `l ≤ k`. -/
theorem chain_iterate_sigma_eq_prod {D : ℕ → ℝ → ℝ} {n k : ℕ} (hD : IsDeltaChain T D n)
    (hk : k ≤ n) {t : ℝ} (ht : t ∈ T) (h0 : ∀ i < k, D i t = 0) :
    ∀ l ≤ k, D (k - l) (T.σ^[l] t) = (∏ i ∈ Finset.range l, T.μ (T.σ^[i] t)) * D k t := by
  intro l
  induction l with
  | zero => intro _; simp
  | succ l ih =>
    intro hl
    have hτ := iterate_sigma_mem ht l
    have e := chain_sigma_eq hD (a := k - (l + 1)) (by omega) hτ
    rw [show k - (l + 1) + 1 = k - l by omega, ih (by omega),
      chain_iterate_sigma_eq_zero hD (by omega) ht h0 l (k - (l + 1)) (by omega), zero_add] at e
    rw [Function.iterate_succ_apply', e, Finset.prod_range_succ]
    ring

end TimeScale.Systems
