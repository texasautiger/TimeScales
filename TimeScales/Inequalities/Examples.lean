/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Inequalities.Comparison
public import TimeScales.Inequalities.Lyapunov
public import TimeScales.Inequalities.Wirtinger

/-!
# Worked examples for Chapter 6 (Bohner & Peterson, §6.1–§6.4)

## Main statements

* `TimeScale.Inequalities.gronwall_discrete` (Example 6.5): Gronwall's inequality on
  `T = hℕ₀`, written with the sums that the `Δ`-integral becomes there.
* `TimeScale.Inequalities.amgm_geometric` (Example 6.21 and Exercise 6.22): the weighted
  arithmetic-geometric mean inequality (6.3) on `T = q^ℕ₀`, `q > 1`.
* `TimeScale.Inequalities.opial_reals`, `opial_integers`, `opial_hIntegers`, `opial_qNumbers`
  (Exercise 6.25): Opial's inequality on `ℝ`, `ℤ`, `hℤ` and `q^ℕ₀`.
* `TimeScale.Inequalities.le_id_of_opial_ivp` (Example 6.26): a solution of
  `y^Δ = 1 - t + y²/t`, `y(0) = 0`, satisfies `y(t) ≤ t` on `[0, 1]`.
* `TimeScale.Inequalities.wirtinger_inv` (Example 6.34): Theorem 6.33 with `M(t) = 1/t`.

## Implementation notes

On `T = hℕ₀` the point `t = kh` is indexed by `k`, and `∫_0^{kh} γ y(τ) Δτ = γ h ∑_{r<k} y(rh)`.
Writing `c = γ h ≥ 0`, Example 6.5 is the statement `gronwall_discrete` about sequences.

On `T = q^ℕ₀` the graininess at `q^k` is `(q - 1) q^k`, so
`∫_1^{q^N} g(t) Δt = ∑_{k<N} (q - 1) q^k g(q^k)` and `q^N - 1 = ∑_{k<N} (q - 1) q^k`. The
inequality (6.3) is then the weighted AM-GM inequality with weights `(q - 1) q^k / (q^N - 1)`.
-/

@[expose] public section

open Finset

namespace TimeScale.Inequalities

/-- **Example 6.5** (Gronwall's inequality on `hℕ₀`). If `c ≥ 0` and
`y k ≤ f k + c ∑_{r<k} y r` for all `k`, then
`y k ≤ f k + c ∑_{r<k} f r (1 + c)^(k - 1 - r)` for all `k`. With `c = γ h` this is the book's
statement for `y(kh)`, `f(kh)`. -/
theorem gronwall_discrete {y f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hy : ∀ k, y k ≤ f k + c * ∑ r ∈ range k, y r) (k : ℕ) :
    y k ≤ f k + c * ∑ r ∈ range k, f r * (1 + c) ^ (k - 1 - r) := by
  have hS : ∀ n, ∑ r ∈ range n, y r ≤ ∑ r ∈ range n, f r * (1 + c) ^ (n - 1 - r) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      have h1 := hy n
      have h2 : ∑ r ∈ range n, f r * (1 + c) ^ (n + 1 - 1 - r) =
          (1 + c) * ∑ r ∈ range n, f r * (1 + c) ^ (n - 1 - r) := by
        rw [mul_sum]
        refine sum_congr rfl fun r hr ↦ ?_
        have hr' : r < n := mem_range.mp hr
        have : n + 1 - 1 - r = (n - 1 - r) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [h2, show n + 1 - 1 - n = 0 by omega, pow_zero, mul_one]
      nlinarith [mul_le_mul_of_nonneg_left ih hc]
  exact (hy k).trans (by linarith [mul_le_mul_of_nonneg_left (hS k) hc])

/-- **Example 6.21 and Exercise 6.22** (inequality (6.3) on `q^ℕ₀`). For `q > 1`, `N ≥ 1` and
`g > 0`,
`∏_{k<N} g(q^k)^((q-1)q^k/(q^N-1)) ≤ (∑_{k<N} (q-1) q^k g(q^k)) / (q^N - 1)`,
that is, the geometric mean is at most the arithmetic mean `(∫_1^{q^N} g Δt)/(q^N - 1)`. The
case `q = 2` is Example 6.21. -/
theorem amgm_geometric {q : ℝ} (hq : 1 < q) {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ}
    (hg : ∀ k < N, 0 < g (q ^ k)) :
    ∏ k ∈ range N, g (q ^ k) ^ ((q - 1) * q ^ k / (q ^ N - 1)) ≤
      (∑ k ∈ range N, (q - 1) * q ^ k * g (q ^ k)) / (q ^ N - 1) := by
  have hgeom : ∑ k ∈ range N, (q - 1) * q ^ k = q ^ N - 1 := by
    rw [← mul_sum, mul_comm, geom_sum_mul]
  have hden : 0 < q ^ N - 1 := by
    have : 1 < q ^ N := one_lt_pow₀ hq hN.ne'
    linarith
  have h := Real.geom_mean_le_arith_mean_weighted (range N)
    (fun k ↦ (q - 1) * q ^ k / (q ^ N - 1)) (fun k ↦ g (q ^ k))
    (fun k _ ↦ div_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) k)) hden.le)
    (by rw [← sum_div, hgeom, div_self hden.ne'])
    (fun k hk ↦ (hg k (mem_range.mp hk)).le)
  refine h.trans (le_of_eq ?_)
  rw [sum_div]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### Opial's inequality on `ℝ`, `ℤ`, `hℤ` and `q^ℕ₀` (Exercise 6.25) -/

/-- On `T = q^ℕ₀` every function is rd-continuous (all points are isolated, except the minimum
`1`, which is right-scattered). -/
theorem isRdContinuous_qNumbers {q : ℝ} (hq : 1 < q) (f : ℝ → ℝ) :
    (qNumbers q hq).IsRdContinuous f := by
  refine IsRdContinuous.of_continuousOn ((qNumbers q hq).continuousOn_of_hasDeltaDerivAt
    (f' := fun t ↦ ((q - 1) * t)⁻¹ • (f (q * t) - f t)) fun t ht ↦ ?_)
  obtain ⟨n, rfl⟩ := (qNumbers q hq).kappa_subset ht
  exact hasDeltaDerivAt_qNumbers hq f n

/-- On `T = hℤ` every function is rd-continuous. -/
theorem isRdContinuous_hIntegers {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) :
    (hIntegers h hh).IsRdContinuous f := by
  refine IsRdContinuous.of_continuousOn ((hIntegers h hh).continuousOn_of_hasDeltaDerivAt
    (f' := fun t ↦ h⁻¹ • (f (t + h) - f t)) fun t ht ↦ ?_)
  obtain ⟨n, rfl⟩ := (hIntegers h hh).kappa_subset ht
  exact hasDeltaDerivAt_hIntegers hh f n

/-- On `T = q^ℕ₀`, `∫_{q^m}^{q^n} f(t) Δt = ∑_{k=m}^{n-1} (q - 1) q^k f(q^k)` for `m ≤ n`. -/
theorem qNumbers_deltaIntegral_eq_sum {q : ℝ} (hq : 1 < q) (f : ℝ → ℝ) {m n : ℕ}
    (hmn : m ≤ n) :
    (qNumbers q hq).deltaIntegral f (q ^ m) (q ^ n) =
      ∑ k ∈ Ico m n, (q - 1) * q ^ k * f (q ^ k) := by
  induction n, hmn using Nat.le_induction with
  | base => simp [TimeScale.deltaIntegral_self]
  | succ n hmn ih =>
    rw [← (qNumbers q hq).deltaIntegral_add_adjacent (isRdContinuous_qNumbers hq f)
      (pow_mem_qNumbers hq m) (pow_mem_qNumbers hq n) (pow_mem_qNumbers hq (n + 1)), ih,
      ← sigma_qNumbers hq n, (qNumbers q hq).deltaIntegral_sigma f (pow_mem_qNumbers hq n),
      mu_qNumbers hq n, smul_eq_mul, sum_Ico_succ_top hmn]

/-- **Exercise 6.25, `T = ℝ`** (Opial's classical inequality). If `x(a) = 0`, `x` is
differentiable with continuous derivative `x'`, and `a ≤ b`, then
`∫_a^b |2 x(t) x'(t)| dt ≤ (b - a) ∫_a^b x'(t)² dt`. -/
theorem opial_reals {x x' : ℝ → ℝ} (hx' : Continuous x') (hx : ∀ t, HasDerivAt x (x' t) t)
    {a b : ℝ} (hab : a ≤ b) (hxa : x a = 0) :
    ∫ t in a..b, |2 * x t * x' t| ≤ (b - a) * ∫ t in a..b, x' t ^ 2 := by
  have h := opial (T := reals) (IsRdContinuous.of_continuousOn hx'.continuousOn)
    (fun t _ ↦ hasDeltaDerivAt_reals_iff.mpr (hx t)) trivial trivial hab hxa
  simp only [sigma_reals, reals_deltaIntegral_eq_intervalIntegral] at h
  convert h using 3 with t
  ring_nf

/-- **Exercise 6.25, `T = ℤ`** (Opial's inequality for sequences). For integers `a ≤ b` and
`x(a) = 0`, with `Δx(k) = x(k+1) - x(k)`,
`∑_{k=a}^{b-1} |(x(k) + x(k+1)) Δx(k)| ≤ (b - a) ∑_{k=a}^{b-1} (Δx(k))²`. -/
theorem opial_integers (x : ℝ → ℝ) {a b : ℤ} (hab : a ≤ b) (hxa : x a = 0) :
    ∑ k ∈ Ico a b, |(x k + x (k + 1)) * (x (k + 1) - x k)| ≤
      ((b : ℝ) - a) * ∑ k ∈ Ico a b, (x (k + 1) - x k) ^ 2 := by
  have h := opial (T := integers) (x' := fun t ↦ x (t + 1) - x t)
    (isRdContinuous_integers _) (fun t ht ↦ by
      obtain ⟨n, rfl⟩ := integers.kappa_subset ht
      exact hasDeltaDerivAt_integers x n)
    (intCast_mem_integers a) (intCast_mem_integers b) (by exact_mod_cast hab) hxa
  rw [integers_deltaIntegral_eq_sum _ hab, integers_deltaIntegral_eq_sum _ hab] at h
  simpa only [sigma_integers] using h

/-- **Exercise 6.25, `T = hℤ`.** For integers `m ≤ n` and `x(hm) = 0`, with
`Δx(k) = x(hk + h) - x(hk)`,
`∑_{k=m}^{n-1} |(x(hk) + x(hk + h)) Δx(k)| ≤ (n - m) ∑_{k=m}^{n-1} (Δx(k))²`; the step `h`
cancels. -/
theorem opial_hIntegers {h : ℝ} (hh : 0 < h) (x : ℝ → ℝ) {m n : ℤ} (hmn : m ≤ n)
    (hxa : x (h * m) = 0) :
    ∑ k ∈ Ico m n, |(x (h * k) + x (h * k + h)) * (x (h * k + h) - x (h * k))| ≤
      ((n : ℝ) - m) * ∑ k ∈ Ico m n, (x (h * k + h) - x (h * k)) ^ 2 := by
  have H := opial (T := hIntegers h hh) (x' := fun t ↦ h⁻¹ * (x (t + h) - x t))
    (isRdContinuous_hIntegers hh _) (fun t ht ↦ by
      obtain ⟨k, rfl⟩ := (hIntegers h hh).kappa_subset ht
      exact hasDeltaDerivAt_hIntegers hh x k)
    (mul_intCast_mem_hIntegers hh m) (mul_intCast_mem_hIntegers hh n)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) hh.le) hxa
  rw [hIntegers_deltaIntegral_eq_sum hh _ hmn, hIntegers_deltaIntegral_eq_sum hh _ hmn] at H
  simp only [sigma_hIntegers, smul_eq_mul] at H
  have hL : ∀ k ∈ Ico m n, |(x (h * k) + x (h * k + h)) * (h⁻¹ * (x (h * k + h) - x (h * k)))| =
      h⁻¹ * |(x (h * k) + x (h * k + h)) * (x (h * k + h) - x (h * k))| := fun k _ ↦ by
    rw [mul_left_comm, abs_mul (h⁻¹), abs_of_pos (inv_pos.mpr hh)]
  have hR : ∀ k ∈ Ico m n, (h⁻¹ * (x (h * k + h) - x (h * k))) ^ 2 =
      h⁻¹ ^ 2 * (x (h * k + h) - x (h * k)) ^ 2 := fun k _ ↦ by ring
  rw [sum_congr rfl hL, sum_congr rfl hR, ← mul_sum, ← mul_sum] at H
  have hne : h ≠ 0 := hh.ne'
  have key : h * (h⁻¹ * ∑ k ∈ Ico m n, |(x (h * k) + x (h * k + h)) * (x (h * k + h) - x (h * k))|)
      ≤ (h * n - h * m) * (h * (h⁻¹ ^ 2 * ∑ k ∈ Ico m n, (x (h * k + h) - x (h * k)) ^ 2)) := H
  have e1 : h * (h⁻¹ * ∑ k ∈ Ico m n, |(x (h * k) + x (h * k + h)) * (x (h * k + h) - x (h * k))|)
      = ∑ k ∈ Ico m n, |(x (h * k) + x (h * k + h)) * (x (h * k + h) - x (h * k))| := by
    field_simp
  have e2 : (h * n - h * m) * (h * (h⁻¹ ^ 2 * ∑ k ∈ Ico m n, (x (h * k + h) - x (h * k)) ^ 2))
      = ((n : ℝ) - m) * ∑ k ∈ Ico m n, (x (h * k + h) - x (h * k)) ^ 2 := by
    field_simp
  rw [e1, e2] at key
  exact key

/-- **Exercise 6.25, `T = q^ℕ₀`.** For `m ≤ n` and `x(q^m) = 0`, with
`Δx(k) = x(q^{k+1}) - x(q^k)`,
`∑_{k=m}^{n-1} |(x(q^k) + x(q^{k+1})) Δx(k)| ≤ (q^n - q^m) ∑_{k=m}^{n-1} (Δx(k))²/((q-1) q^k)`. -/
theorem opial_qNumbers {q : ℝ} (hq : 1 < q) (x : ℝ → ℝ) {m n : ℕ} (hmn : m ≤ n)
    (hxa : x (q ^ m) = 0) :
    ∑ k ∈ Ico m n, |(x (q ^ k) + x (q ^ (k + 1))) * (x (q ^ (k + 1)) - x (q ^ k))| ≤
      (q ^ n - q ^ m) * ∑ k ∈ Ico m n, (x (q ^ (k + 1)) - x (q ^ k)) ^ 2 / ((q - 1) * q ^ k) := by
  have H := opial (T := qNumbers q hq) (x' := fun t ↦ ((q - 1) * t)⁻¹ * (x (q * t) - x t))
    (isRdContinuous_qNumbers hq _) (fun t ht ↦ by
      obtain ⟨k, rfl⟩ := (qNumbers q hq).kappa_subset ht
      exact hasDeltaDerivAt_qNumbers hq x k)
    (pow_mem_qNumbers hq m) (pow_mem_qNumbers hq n)
    (pow_le_pow_right₀ hq.le hmn) hxa
  rw [qNumbers_deltaIntegral_eq_sum hq _ hmn, qNumbers_deltaIntegral_eq_sum hq _ hmn] at H
  simp only [sigma_qNumbers, ← pow_succ'] at H
  refine le_of_eq_of_le (sum_congr rfl fun k _ ↦ ?_) (H.trans_eq (congrArg _ (sum_congr rfl
    fun k _ ↦ ?_)))
  · have hμ : 0 < (q - 1) * q ^ k := mul_pos (by linarith) (pow_pos (by linarith) k)
    rw [mul_left_comm _ (((q - 1) * q ^ k)⁻¹), abs_mul (((q - 1) * q ^ k)⁻¹),
      abs_of_pos (inv_pos.mpr hμ), ← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]
  · have hμ : 0 < (q - 1) * q ^ k := mul_pos (by linarith) (pow_pos (by linarith) k)
    rw [pow_succ]
    field_simp

/-! ### An application of Opial's inequality (Example 6.26) -/

section Example626

variable {T : TimeScale}

/-- **Example 6.26.** Let `0 ∈ T` and let `y` solve
`y^Δ = 1 - t + y²/t` on `[0, 1) ∩ T`, `y(0) = 0` (with `y^Δ` rd-continuous). Then `y(t) ≤ t` on
`[0, 1] ∩ T`, i.e. `y` lies below the solution `ỹ(t) = t`. At `t = 0` the right-hand side is read
with Lean's convention `y(0)²/0 = 0`, i.e. `y^Δ(0) = 1`. -/
theorem le_id_of_opial_ivp {y y' : ℝ → ℝ} (h0 : (0 : ℝ) ∈ T)
    (hy' : T.IsRdContinuous y') (hy : ∀ t ∈ T.kappa, T.HasDeltaDerivAt y (y' t) t)
    (hy0 : y 0 = 0) (heq : ∀ t ∈ T, 0 ≤ t → t < 1 → y' t = 1 - t + y t ^ 2 / t) :
    ∀ t ∈ T, 0 ≤ t → t ≤ 1 → y t ≤ t := by
  have hyc : ContinuousOn y (T : Set ℝ) := T.continuousOn_of_hasDeltaDerivAt hy
  have hyrd : T.IsRdContinuous y := IsRdContinuous.of_continuousOn hyc
  have hsq_rd : T.IsRdContinuous (fun t ↦ y' t ^ 2) := hy'.pow 2
  -- `R(t) = 1 - t + ∫_0^t (y^Δ)² Δs`
  set R : ℝ → ℝ := fun t ↦ 1 - t + T.deltaIntegral (fun s ↦ y' s ^ 2) 0 t with hRdef
  have hR : ∀ t ∈ T.kappa, T.HasDeltaDerivAt R (-1 + y' t ^ 2) t := fun t ht ↦ by
    have h := ((T.hasDeltaDerivAt_const 1 t).sub (T.hasDeltaDerivAt_id t)).add
      (T.hasDeltaDerivAt_deltaIntegral hsq_rd h0 ht.1)
    convert h using 1
    ring
  have hRc : ContinuousOn R (T : Set ℝ) := T.continuousOn_of_hasDeltaDerivAt hR
  have hR0 : R 0 = 1 := by simp [hRdef]
  -- Step 1: `|y^Δ(t)| ≤ R(t)` on `[0, 1)`.
  have hbound : ∀ t ∈ T, 0 ≤ t → t < 1 → |y' t| ≤ R t := by
    intro t ht ht0 ht1
    rcases ht0.eq_or_lt with rfl | htpos
    · rw [heq 0 h0 le_rfl one_pos, hy0, hR0]; norm_num
    have hS0 : 0 ≤ T.deltaIntegral (fun s ↦ y' s ^ 2) 0 t :=
      deltaIntegral_nonneg hsq_rd h0 ht htpos.le fun s _ ↦ sq_nonneg _
    -- `y(t)² ≤ ∫_0^t |(y + y^σ) y^Δ| ≤ t ∫_0^t (y^Δ)²`
    have hd2 : ∀ s ∈ T.kappa, T.HasDeltaDerivAt (fun r ↦ y r ^ 2) ((y s + y (T.σ s)) * y' s) s :=
      fun s hs ↦ hasDeltaDerivAt_sq (hy s hs) hs.1
    have hd2rd : T.IsRdContinuous (fun s ↦ (y s + y (T.σ s)) * y' s) :=
      (hyrd.add hyrd.sigmaComp).mul hy'
    have hA := abs_sub_le_deltaIntegral hd2rd hd2 h0 ht htpos.le
    have hB := opial hy' hy h0 ht htpos.le hy0
    simp only [hy0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      abs_pow, sq_abs] at hA
    have hy2 : y t ^ 2 / t ≤ T.deltaIntegral (fun s ↦ y' s ^ 2) 0 t := by
      rw [div_le_iff₀ htpos]
      nlinarith
    rw [heq t ht htpos.le ht1, abs_of_nonneg (by positivity)]
    simp only [hRdef]
    linarith
  -- Step 2: `R ≤ 1` on `[0, 1]`, by the comparison theorem applied to `u = R - 1`.
  set p : ℝ → ℝ := fun t ↦ max (R t) 0 + 1 with hpdef
  have hp : T.IsPosRegressive p := ⟨IsRdContinuous.of_continuousOn
      ((continuous_max.comp_continuousOn (hRc.prodMk continuousOn_const)).add
        continuousOn_const), fun t _ ↦ by
    have : 0 ≤ T.μ t * p t := mul_nonneg (T.mu_nonneg t) (by positivity)
    linarith⟩
  have hcmp := comparison_Icc (y := fun t ↦ R t - 1) (y' := fun t ↦ -1 + y' t ^ 2)
    (f := fun _ ↦ 0) (p := p) ((isRdContinuous_const T (-1)).add hsq_rd)
    (fun t ht ↦ by simpa using (hR t ht).sub (T.hasDeltaDerivAt_const 1 t))
    (isRdContinuous_const T 0) hp h0 (t₁ := 1) (fun t ht ht0 ht1 ↦ by
      have hb := hbound t ht.1 ht0 ht1
      have hRnn : 0 ≤ R t := (abs_nonneg _).trans hb
      have hsq : y' t ^ 2 ≤ R t ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      simp only [hpdef, max_eq_left hRnn]
      nlinarith)
  have hR1 : ∀ t ∈ T, 0 ≤ t → t ≤ 1 → R t ≤ 1 := fun t ht ht0 ht1 ↦ by
    have := hcmp t ht ht0 ht1
    simp only [hR0, sub_self, zero_mul, mul_zero, zero_add, T.deltaIntegral_const h0 ht,
      smul_zero] at this
    linarith
  -- Step 3: `y^Δ ≤ 1` on `[0, 1)`, hence `y(t) = ∫_0^t y^Δ ≤ t`.
  intro t ht ht0 ht1
  have hint := sub_eq_deltaIntegral hy' hy h0 ht
  have hmono := T.deltaIntegral_mono hy' (isRdContinuous_const T 1) h0 ht ht0
    (fun s ⟨hs, hs0, hst⟩ ↦ (le_abs_self _).trans ((hbound s hs hs0 (hst.trans_le ht1)).trans
      (hR1 s hs hs0 (hst.le.trans ht1))))
  rw [T.deltaIntegral_const h0 ht, smul_eq_mul, mul_one, sub_zero] at hmono
  rw [hy0, sub_zero] at hint
  linarith

end Example626

/-! ### Wirtinger's inequality with `M(t) = 1/t` (Example 6.34) -/

section Example634

variable {T : TimeScale}

/-- **Example 6.34.** Let `T ⊆ (0, ∞)`, `a ≤ b` in `T`, and let `K₁ ≥ σ(t)/t` and
`K₂ ≥ μ(t)/t` on `[a, b)` (the book takes the suprema). Then for `y ∈ C¹_rd` with
`y(a) = y(b) = 0`,
`∫_a^b (y^σ)²/(t σ(t)) Δt ≤ (√K₁ + √(K₁ + K₂))² ∫_a^b (y^Δ)² Δt`. This is Theorem 6.33 with
`M(t) = 1/t`. -/
theorem wirtinger_inv {y y' : ℝ → ℝ} (hT : ∀ t ∈ T, 0 < t)
    (hy' : T.IsRdContinuous y') (hy : ∀ t ∈ T.kappa, T.HasDeltaDerivAt y (y' t) t)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) {K₁ K₂ : ℝ}
    (hK₁ : ∀ t ∈ (T : Set ℝ) ∩ Set.Ico a b, T.σ t / t ≤ K₁)
    (hK₂ : ∀ t ∈ (T : Set ℝ) ∩ Set.Ico a b, T.μ t / t ≤ K₂) (hya : y a = 0) (hyb : y b = 0) :
    T.deltaIntegral (fun t ↦ y (T.σ t) ^ 2 / (t * T.σ t)) a b ≤
      wirtingerConst K₁ K₂ * T.deltaIntegral (fun t ↦ y' t ^ 2) a b := by
  have hσ : ∀ t ∈ T, 0 < T.σ t := fun t ht ↦ hT _ (T.sigma_mem ht)
  have hinvc : ContinuousOn (fun t : ℝ ↦ t⁻¹) (T : Set ℝ) :=
    continuousOn_inv₀.mono fun t ht ↦ (hT t ht).ne'
  have hinvrd : T.IsRdContinuous (fun t : ℝ ↦ t⁻¹) := IsRdContinuous.of_continuousOn hinvc
  set M' : ℝ → ℝ := fun t ↦ -(t⁻¹ * (T.σ t)⁻¹) with hM'def
  have hM'rd : T.IsRdContinuous M' := (hinvrd.mul hinvrd.sigmaComp).neg
  have hM : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (fun t ↦ t⁻¹) (M' t) t := fun t ht ↦ by
    have h := (T.hasDeltaDerivAt_id t).inv ht.1 (hT t ht.1).ne' (hσ t ht.1).ne'
    convert h using 1
    simp only [hM'def, one_div, mul_inv]
  have hinv : T.IsRdContinuous (fun t ↦ (M' t)⁻¹) := by
    refine ((isRdContinuous_id T).mul (isRdContinuous_id T).sigmaComp).neg.congr ?_
    intro t ht
    simp only [hM'def, TimeScale.sigmaComp, inv_neg, mul_inv, inv_inv]
  have hW := wirtinger (M := fun t ↦ t⁻¹) hM'rd hM hinv hy' hy ha hb hab
    (fun t ht ↦ inv_pos.mpr (hT t ht.1))
    (Or.inr fun t ht ↦ by
      simp only [hM'def, neg_lt_zero]
      exact mul_pos (inv_pos.mpr (hT t ht.1)) (inv_pos.mpr (hσ t ht.1)))
    (K₁ := K₁) (K₂ := K₂)
    (fun t ht ↦ by
      have h1 := hT t ht.1; have h2 := hσ t ht.1
      rw [inv_div_inv]; exact hK₁ t ht)
    (fun t ht ↦ by
      have h1 := hT t ht.1; have h2 := hσ t ht.1
      have := hK₂ t ht
      rw [hM'def, abs_neg, abs_of_pos (by positivity)]
      convert this using 1
      field_simp)
    hya hyb
  have e1 : T.deltaIntegral (fun t ↦ |M' t| * y (T.σ t) ^ 2) a b =
      T.deltaIntegral (fun t ↦ y (T.σ t) ^ 2 / (t * T.σ t)) a b :=
    T.deltaIntegral_congr_on (fun t ht ↦ by
      have h1 := hT t ht; have h2 := hσ t ht
      rw [hM'def, abs_neg, abs_of_pos (by positivity)]
      field_simp) a b
  have e2 : T.deltaIntegral (fun t ↦ t⁻¹ * (T.σ t)⁻¹ / |M' t| * y' t ^ 2) a b =
      T.deltaIntegral (fun t ↦ y' t ^ 2) a b :=
    T.deltaIntegral_congr_on (fun t ht ↦ by
      have h1 := hT t ht; have h2 := hσ t ht
      rw [hM'def, abs_neg, abs_of_pos (by positivity)]
      field_simp) a b
  rw [e1, e2] at hW
  exact hW

end Example634

end TimeScale.Inequalities
