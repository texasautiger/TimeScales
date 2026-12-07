/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Higher.Leading
public import TimeScales.Examples

/-!
# Examples of regressivity (Bohner & Peterson, §5.5, Example 5.92 and Exercise 5.93)

## Main statements

* Example 5.92: `TimeScale.Systems.isHRegressive_reals` and `TimeScale.Systems.isHRegressive_integers_iff`.
* Exercise 5.93 (i): `y^{ΔΔ} = y` on `ℤ` is not regressive (`TimeScale.Systems.not_isHRegressive_ex93_i`).
* Exercise 5.93 (ii): `y^{ΔΔ} = y^σ` is regressive on every time scale
  (`TimeScale.Systems.isHRegressive_ex93_ii`).
* Exercise 5.93 (iii): `∑_{k=0}^n t^k y^{Δ^{n-k}} = 0` on `2^ℕ₀` is regressive iff `n` is even
  (`TimeScale.Systems.isHRegressive_ex93_iii_iff`).

* Exercise 5.93 (iv), as we read the garbled equation (`y^{ΔΔΔ} - 3y^{ΔΔ} + 3y^Δ - y = 0`):
  regressive on every time scale (`TimeScale.Systems.isHRegressive_ex93_iv`).
* Exercise 5.113: on `hℤ`, `{cosh t, sinh t}` is a fundamental system of
  `h² / (2 (cosh h - 1)) y^{ΔΔ} = y + h y^Δ` (`TimeScale.Systems.isFundamentalSystem_ex113`), again as we read
  the garbled equation.
-/

@[expose] public section
open Set Filter Topology

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {n : ℕ}

/-- **Example 5.92** (`T = ℝ`). Every equation (5.85) with rd-continuous coefficients is
regressive on `ℝ`, since `μ = 0`. -/
theorem isHRegressive_reals {a : ℕ → ℝ → 𝕂} (ha : ∀ j, reals.IsRdContinuous (a j)) :
    IsHRegressive reals n a := by
  refine (isHRegressive_iff ha).mpr fun t _ ↦ ?_
  rw [regSum, mu_reals, Finset.sum_eq_zero fun j hj ↦ by
    rw [RCLike.ofReal_zero, neg_zero, zero_pow (by have := Finset.mem_range.mp hj; omega),
      zero_mul], add_zero]
  exact one_ne_zero

/-- **Example 5.92** (`T = ℤ`). On `ℤ`, `μ = 1` and (5.87) reads `1 + ∑_{i=1}^n (-1)^i p_i ≠ 0`. -/
theorem isHRegressive_integers_iff {a : ℕ → ℝ → 𝕂} (ha : ∀ j, integers.IsRdContinuous (a j)) :
    IsHRegressive integers n a ↔
      ∀ m : ℤ, 1 + ∑ j ∈ Finset.range n, (-1 : 𝕂) ^ (n - j) * a j m ≠ 0 := by
  rw [isHRegressive_iff ha, kappa_integers]
  constructor
  · intro h m
    have := h m (intCast_mem_integers m)
    rwa [regSum, mu_integers, RCLike.ofReal_one] at this
  · rintro h _ ⟨m, rfl⟩
    rw [regSum, mu_integers, RCLike.ofReal_one]
    exact h m

/-- **Exercise 5.93 (i).** `y^{ΔΔ} = y` (coefficients `a₀ = -1`, `a₁ = 0`) is not regressive
on `ℤ`. -/
theorem not_isHRegressive_ex93_i :
    ¬IsHRegressive integers 2 (fun j _ ↦ if j = 0 then (-1 : ℝ) else 0) := by
  rw [isHRegressive_integers_iff fun j ↦ isRdContinuous_const _ _]
  intro h
  exact h 0 (by norm_num [Finset.sum_range_succ])

/-- The equation of Exercise 5.93 (ii): with `a₀ = -1`, `a₁ = -μ`, `L y = y^{ΔΔ} - y^σ`. -/
theorem lOp_ex93_ii (T : TimeScale) (D : ℕ → ℝ → ℝ) (t : ℝ) :
    lOp 2 (fun j t ↦ if j = 0 then -1 else -T.μ t) D t = D 2 t - (D 0 t + T.μ t * D 1 t) := by
  simp [lOp, Finset.sum_range_succ]
  ring

/-- **Exercise 5.93 (ii).** `y^{ΔΔ} = y^σ` is regressive on every time scale: here
`1 + ∑ (-μ)^i p_i = 1 - μ^2 + μ^2 = 1`. -/
theorem isHRegressive_ex93_ii (T : TimeScale) :
    IsHRegressive T 2 (fun j t ↦ if j = 0 then (-1 : ℝ) else -T.μ t) := by
  refine (isHRegressive_iff fun j ↦ ?_).mpr fun t _ ↦ ?_
  · by_cases hj : j = 0
    · simpa [hj] using isRdContinuous_const T (-1 : ℝ)
    · simpa [hj] using T.isRdContinuous_mu.neg
  · simp [regSum, Finset.sum_range_succ]
    ring_nf
    norm_num

/-- `1 + ∑_{j<n} x^{n-j} = ∑_{i=0}^n x^i`. -/
theorem one_add_sum_pow_sub (x : ℝ) (n : ℕ) :
    1 + ∑ j ∈ Finset.range n, x ^ (n - j) = ∑ i ∈ Finset.range (n + 1), x ^ i := by
  rw [Finset.sum_range_succ', pow_zero, add_comm]
  congr 1
  rw [← Finset.sum_range_reflect (fun i ↦ x ^ (i + 1)) n]
  exact Finset.sum_congr rfl fun j hj ↦ by
    have := Finset.mem_range.mp hj
    rw [show n - 1 - j + 1 = n - j by omega]

/-- **Exercise 5.93 (iii).** On `T = 2^ℕ₀`, `∑_{k=0}^n t^k y^{Δ^{n-k}} = 0`
(coefficients `a_j(t) = t^{n-j}`) is regressive iff `n` is even. Here `μ(t) = t`, so (5.87) reads
`∑_{i=0}^n (-t^2)^i ≠ 0`, which fails at `t = 1` exactly when `n` is odd. -/
theorem isHRegressive_ex93_iii_iff :
    IsHRegressive (qNumbers 2 one_lt_two) n (fun j t ↦ t ^ (n - j)) ↔ Even n := by
  set T := qNumbers 2 one_lt_two
  have hκ : T.kappa = (T : Set ℝ) := T.kappa_eq_self_of_no_max (by
    rintro _ ⟨k, rfl⟩
    exact ⟨2 ^ (k + 1), pow_mem_qNumbers _ _, pow_lt_pow_right₀ one_lt_two k.lt_succ_self⟩)
  -- the regressivity expression at `t = 2^k`
  have hreg : ∀ k : ℕ, regSum n (T.μ (2 ^ k)) (fun j ↦ ((2 : ℝ) ^ k) ^ (n - j)) =
      ∑ i ∈ Finset.range (n + 1), (-((2 : ℝ) ^ k) ^ 2) ^ i := by
    intro k
    rw [regSum, mu_qNumbers, ← one_add_sum_pow_sub]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.ofReal_real_eq_id, id, ← mul_pow]
    ring_nf
  -- `∑_{i ≤ n} x^i ≠ 0 ↔ x^{n+1} ≠ 1` for `x = -s`, `s > 0`
  have hgeom : ∀ s : ℝ, 0 < s →
      (∑ i ∈ Finset.range (n + 1), (-s) ^ i ≠ 0 ↔ (-s) ^ (n + 1) ≠ 1) := by
    intro s hs
    have h := geom_sum_mul (-s) (n + 1)
    have hne : -s - 1 ≠ 0 := by linarith
    constructor
    · intro hsum h1
      rw [h1, sub_self] at h
      exact hsum ((mul_eq_zero.mp h).resolve_right hne)
    · intro h1 hsum
      rw [hsum, zero_mul] at h
      exact h1 (sub_eq_zero.mp h.symm)
  rw [isHRegressive_iff fun j ↦ .of_continuous (continuous_pow _), hκ]
  constructor
  · intro h
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have := h 1 ⟨0, pow_zero 2⟩
    rw [show (1 : ℝ) = 2 ^ 0 from (pow_zero 2).symm, hreg 0, pow_zero, one_pow,
      hgeom 1 one_pos] at this
    exact this ((hodd.add_one).neg_one_pow)
  · rintro he _ ⟨k, rfl⟩
    have hs : 0 < ((2 : ℝ) ^ k) ^ 2 := by positivity
    simp only
    rw [hreg k, hgeom _ hs, (he.add_one).neg_pow]
    have : 0 < (((2 : ℝ) ^ k) ^ 2) ^ (n + 1) := by positivity
    linarith

/-- **Exercise 5.93 (iv)** (our reading: `y^{ΔΔΔ} - 3 y^{ΔΔ} + 3 y^Δ - y = 0`, coefficients
`a₀ = -1`, `a₁ = 3`, `a₂ = -3`). It is regressive on every time scale: (5.87) is `(1 + μ)³`. -/
theorem isHRegressive_ex93_iv (T : TimeScale) :
    IsHRegressive T 3 (fun j _ ↦ if j = 0 then (-1 : ℝ) else if j = 1 then 3 else -3) := by
  refine (isHRegressive_iff fun j ↦ ?_).mpr fun t _ ↦ ?_
  · exact isRdContinuous_const T _
  · simp only [regSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    have := T.mu_nonneg t
    have h : 1 + (T.μ t) ^ 3 + 3 * (T.μ t) ^ 2 + 3 * T.μ t = (1 + T.μ t) ^ 3 := by ring
    nlinarith [pow_pos (show 0 < 1 + T.μ t by linarith) 3]

/-! ### Exercise 5.113 -/

section Ex113

variable {h : ℝ} (hh : 0 < h)

/-- Iterated forward difference quotients with step `h`: on `hℤ`, `fdChain h f k = f^{Δ^k}`. -/
noncomputable def fdChain (h : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | k + 1 => fun t ↦ (fdChain h f k (t + h) - fdChain h f k t) / h

theorem kappa_hIntegers : (hIntegers h hh).kappa = (hIntegers h hh : Set ℝ) :=
  (hIntegers h hh).kappa_eq_self_of_no_max (by
    rintro _ ⟨n, rfl⟩
    exact ⟨h * ((n + 1 : ℤ) : ℝ), ⟨n + 1, rfl⟩, by push_cast; linarith⟩)

theorem isDeltaChain_fdChain (f : ℝ → ℝ) (m : ℕ) :
    IsDeltaChain (hIntegers h hh) (fdChain h f) m := by
  intro k _ t ht
  rw [kappa_hIntegers hh] at ht
  obtain ⟨n, rfl⟩ := ht
  have := hasDeltaDerivAt_hIntegers hh (fdChain h f k) n
  convert this using 1
  simp only [fdChain, smul_eq_mul]
  field_simp

/-- The constant `c = 2 (cosh h - 1) / h²` of Exercise 5.113. -/
noncomputable def ex113c (h : ℝ) : ℝ := 2 * (Real.cosh h - 1) / h ^ 2

/-- The coefficients of `y^{ΔΔ} = c (y + h y^Δ)`, i.e. `a₀ = -c`, `a₁ = -c h`. -/
noncomputable def ex113Coeff (h : ℝ) (j : ℕ) (_ : ℝ) : ℝ :=
  if j = 0 then -ex113c h else -(ex113c h * h)

theorem ex113Coeff_zero (h t : ℝ) : ex113Coeff h 0 t = -ex113c h := by simp [ex113Coeff]

theorem ex113Coeff_one (h t : ℝ) : ex113Coeff h 1 t = -(ex113c h * h) := by simp [ex113Coeff]

theorem isHRegressive_ex113 : IsHRegressive (hIntegers h hh) 2 (ex113Coeff h) := by
  have hrd : ∀ j, (hIntegers h hh).IsRdContinuous (ex113Coeff h j) := fun j ↦ by
    unfold ex113Coeff
    exact isRdContinuous_const _ _
  refine (isHRegressive_iff hrd).mpr fun t ht ↦ ?_
  rw [kappa_hIntegers hh] at ht
  obtain ⟨n, rfl⟩ := ht
  simp only [regSum, Finset.sum_range_succ, Finset.sum_range_zero, mu_hIntegers]
  norm_num [ex113Coeff]
  ring_nf
  norm_num

include hh in
/-- `cosh` and `sinh` satisfy `f(t + 2h) - 2 f(t + h) + f(t) = 2 (cosh h - 1) f(t + h)`. -/
theorem lOp_ex113 {f : ℝ → ℝ} (hf : ∀ t, f (t + 2 * h) + f t = 2 * Real.cosh h * f (t + h))
    (t : ℝ) : lOp 2 (ex113Coeff h) (fdChain h f) t = 0 := by
  have hh0 := hh.ne'
  simp only [lOp, Finset.sum_range_succ, Finset.sum_range_zero, ex113Coeff, ex113c, fdChain]
  norm_num
  have e := hf t
  rw [show t + h + h = t + 2 * h by ring]
  field_simp
  linear_combination e

theorem cosh_add_two_mul (t : ℝ) :
    Real.cosh (t + 2 * h) + Real.cosh t = 2 * Real.cosh h * Real.cosh (t + h) := by
  rw [show t + 2 * h = (t + h) + h by ring, show t = (t + h) - h by ring, Real.cosh_add,
    Real.cosh_sub]
  ring_nf

theorem sinh_add_two_mul (t : ℝ) :
    Real.sinh (t + 2 * h) + Real.sinh t = 2 * Real.cosh h * Real.sinh (t + h) := by
  rw [show t + 2 * h = (t + h) + h by ring, show t = (t + h) - h by ring, Real.sinh_add,
    Real.sinh_sub]
  ring_nf

/-- **Exercise 5.113.** On `T = hℤ`, `{cosh t, sinh t}` is a fundamental system of
`h² / (2 (cosh h - 1)) y^{ΔΔ} = y + h y^Δ` (our reading of the garbled equation; it is
`y^{ΔΔ} = c (y + h y^Δ)` with `c = 2 (cosh h - 1) / h²`). The Wronskian is `sinh h / h`. -/
theorem isFundamentalSystem_ex113 :
    IsFundamentalSystem (hIntegers h hh) 2 (ex113Coeff h)
      ![fdChain h Real.cosh, fdChain h Real.sinh] := by
  have hY : ∀ j, IsHSolution (hIntegers h hh) 2 (ex113Coeff h)
      (![fdChain h Real.cosh, fdChain h Real.sinh] j) := by
    intro j
    fin_cases j
    · exact ⟨isDeltaChain_fdChain hh _ _, fun t _ ↦ lOp_ex113 hh cosh_add_two_mul t⟩
    · exact ⟨isDeltaChain_fdChain hh _ _, fun t _ ↦ lOp_ex113 hh sinh_add_two_mul t⟩
  refine ⟨hY, 0, ⟨0, by simp⟩, ?_⟩
  have hW : wronskian 2 ![fdChain h Real.cosh, fdChain h Real.sinh] 0 = Real.sinh h / h := by
    simp [wronskian, wronskMat, Matrix.det_fin_two, fdChain]
  rw [hW]
  refine div_ne_zero (ne_of_gt ?_) hh.ne'
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (show -h < h by linarith)]

end Ex113

end TimeScale.Systems
