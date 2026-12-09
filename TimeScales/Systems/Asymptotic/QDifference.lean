/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Matrix.RegressiveExamples

/-!
# Jacobi's `q`-difference equation (Bohner & Peterson, Example 5.87)

On `T = q^ℕ₀` (`q > 1`) the book studies Jacobi's equation

`(5.80)   t y(qt) - y(t) = 1`

and shows that it has a solution `y(t) = (q/t)(1 + o(1))` as `t → ∞` (5.84).

## Main statements

* The computations of the example: `TimeScale.Systems.ex87_x` (the comparison solution
  `x = q/t`), `TimeScale.Systems.ex87_secondOrder` (the homogeneous second order equation),
  `TimeScale.Systems.ex87_sigma` (`x^σ = Ã x`, (5.81)), `TimeScale.Systems.ex87_transform`
  (`P⁻¹ Ã P = A*`), `TimeScale.Systems.ex87_split` (`A = (A* - I)/((q - 1)t) = Λ + V`),
  `TimeScale.Systems.ex87_hDelta` (`(1/t²)^Δ = -(1 + q)/(q² t³)`), `TimeScale.Systems.ex87_lambda`
  (the scalar equations of `w^Δ = Λ w`), `TimeScale.Systems.ex87_w1` (`w₁`) and
  `TimeScale.Systems.ex87_wTilde` (the solution `w̃` of (5.83)).
* **(5.84)**: `TimeScale.Systems.ex87_asymptotic`. *Every* solution of (5.80) satisfies
  `y(t) = (q/t)(1 + o(1))`, and `TimeScale.Systems.ex87_exists` gives a solution of the second
  order equation with this behavior.

We prove (5.84) directly from the recursion `y(qt) = (1 + y(t))/t` instead of through
Theorems 5.81 and 5.76: `y(t) → 0`, so `(t/q) y(t) = 1 + y(t/q) → 1`. This is stronger than the
book's statement, which only asserts that some solution behaves this way. See Chapter 5,
note 86, in `FORMALIZATION_NOTES.md`.
-/

@[expose] public section

open Filter Topology Matrix

namespace TimeScale.Systems

open TimeScale

variable {q : ℝ}

/-! ### The computations of the example -/

/-- `x(t) = q/t` solves the perturbed equation `t x(qt) - x(t) = 1 - q/t`. -/
theorem ex87_x (hq : 1 < q) {t : ℝ} (ht : t ≠ 0) : t * (q / (q * t)) - q / t = 1 - q / t := by
  have : q ≠ 0 := by positivity
  field_simp

/-- Jacobi's equation (5.80) on `q^ℕ₀`, in the form `t y(σ(t)) - y(t) = 1`. -/
def IsJacobiSol (q : ℝ) (hq : 1 < q) (y : ℝ → ℝ) : Prop :=
  ∀ t ∈ qNumbers q hq, t * y ((qNumbers q hq).σ t) - y t = 1

theorem IsJacobiSol.apply_pow {hq : 1 < q} {y : ℝ → ℝ} (h : IsJacobiSol q hq y) (n : ℕ) :
    q ^ n * y (q ^ (n + 1)) - y (q ^ n) = 1 := by
  have := h _ (pow_mem_qNumbers hq n)
  rwa [sigma_qNumbers hq n] at this

/-- Replacing `t` by `qt` and subtracting: `qt y(q²t) - (t + 1) y(qt) + y(t) = 0`. -/
theorem ex87_secondOrder {hq : 1 < q} {y : ℝ → ℝ} (h : IsJacobiSol q hq y) (n : ℕ) :
    q * q ^ n * y (q ^ (n + 2)) - (q ^ n + 1) * y (q ^ (n + 1)) + y (q ^ n) = 0 := by
  have h0 := h.apply_pow n
  have h1 := h.apply_pow (n + 1)
  rw [show n + 1 + 1 = n + 2 by ring] at h1
  linear_combination h1 - h0

/-- The matrix `Ã(t)` of (5.81). -/
noncomputable def ex87ATilde (q t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1 / (q * t), (t + 1) / (q * t)]

/-- `P = (1, q; 0, 1)`. -/
def ex87P (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, q; 0, 1]

/-- `A*(t) = P⁻¹ Ã(t) P`. -/
noncomputable def ex87AStar (q t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / t, (q - 1) / t; -1 / (q * t), 1 / q + (1 - q) / (q * t)]

/-- `Λ(t)`, the diagonal part of `A(t)`. -/
noncomputable def ex87Lambda (q t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((q - 1) * t)⁻¹ • !![1 / t - 1, 0; 0, 1 / q + (1 - q) / (q * t) - 1]

/-- `V(t)`, the off-diagonal part of `A(t)`. -/
noncomputable def ex87V (q t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1 / t ^ 2; -1 / (q * (q - 1) * t ^ 2), 0]

/-- **(5.81).** For a solution `y` of (5.80), `x = (y, y^σ)` solves `x^σ = Ã x`. -/
theorem ex87_sigma (hq : 1 < q) {y : ℝ → ℝ} (h : IsJacobiSol q hq y) (n : ℕ) :
    ![y (q ^ (n + 1)), y (q ^ (n + 2))] =
      ex87ATilde q (q ^ n) *ᵥ ![y (q ^ n), y (q ^ (n + 1))] := by
  have h2 := ex87_secondOrder h n
  have hqn : q * q ^ n ≠ 0 := by positivity
  ext i
  fin_cases i
  · simp [ex87ATilde, mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [ex87ATilde, mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.of_apply]
    field_simp
    linear_combination h2

/-- `P⁻¹ Ã(t) P = A*(t)`, stated as `Ã(t) P = P A*(t)`. -/
theorem ex87_transform (hq : 1 < q) {t : ℝ} (ht : t ≠ 0) :
    ex87ATilde q t * ex87P q = ex87P q * ex87AStar q t := by
  have : q ≠ 0 := by positivity
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex87ATilde, ex87P, ex87AStar, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem ex87P_det (q : ℝ) : Matrix.det (ex87P q) = 1 := by simp [ex87P, Matrix.det_fin_two]

/-- `A(t) = (A*(t) - I)/((q - 1)t) = Λ(t) + V(t)`. -/
theorem ex87_split (hq : 1 < q) {t : ℝ} (ht : t ≠ 0) :
    ((q - 1) * t)⁻¹ • (ex87AStar q t - 1) = ex87Lambda q t + ex87V q t := by
  have : q ≠ 0 := by positivity
  have : q - 1 ≠ 0 := by linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex87AStar, ex87Lambda, ex87V] <;> field_simp

/-- `h(t) = 1/t²` has `h^Δ(t) = -(1 + q)/(q² t³)` on `q^ℕ₀`. -/
theorem ex87_hDelta (hq : 1 < q) (n : ℕ) :
    (qNumbers q hq).HasDeltaDerivAt (fun s ↦ 1 / s ^ 2) (-(1 + q) / (q ^ 2 * (q ^ n) ^ 3))
      (q ^ n) := by
  convert hasDeltaDerivAt_qNumbers hq (fun s ↦ 1 / s ^ 2) n using 1
  have : q ^ n ≠ 0 := by positivity
  have : q - 1 ≠ 0 := by linarith
  have : q ≠ 0 := by positivity
  simp only [smul_eq_mul]
  field_simp
  ring

/-- With `μ(t) = (q - 1)t`, the scalar equations of `w^Δ = Λ(t) w` are `w(qt) = w(t)/t` and
(5.82) `w(qt) = (1/q + (1 - q)/(qt)) w(t)`. -/
theorem ex87_lambda (hq : 1 < q) {t : ℝ} (ht : t ≠ 0) :
    1 + (q - 1) * t * ex87Lambda q t 0 0 = 1 / t ∧
      1 + (q - 1) * t * ex87Lambda q t 1 1 = 1 / q + (1 - q) / (q * t) := by
  have : q ≠ 0 := by positivity
  have : q - 1 ≠ 0 := by linarith
  constructor <;> simp [ex87Lambda] <;> field_simp <;> ring

/-- `w₁(t) = √t exp(-(ln t)²/(2 ln q))`. -/
noncomputable def ex87w1 (q t : ℝ) : ℝ :=
  Real.sqrt t * Real.exp (-(Real.log t) ^ 2 / (2 * Real.log q))

/-- `w₁` solves `w(qt) = w(t)/t`. -/
theorem ex87_w1 (hq : 1 < q) {t : ℝ} (ht : 0 < t) : ex87w1 q (q * t) = ex87w1 q t / t := by
  have hq0 : 0 < q := by linarith
  have hl : 0 < Real.log q := Real.log_pos hq
  unfold ex87w1
  rw [Real.log_mul hq0.ne' ht.ne', Real.sqrt_mul hq0.le]
  have e : -(Real.log q + Real.log t) ^ 2 / (2 * Real.log q) =
      -(Real.log t) ^ 2 / (2 * Real.log q) + (-Real.log t + -(Real.log q / 2)) := by
    field_simp; ring
  have hs : Real.exp (Real.log q / 2) = Real.sqrt q := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq0]; ring_nf
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  rw [e, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log ht, hs]
  field_simp

/-- `w̃(t) = 1/t + q/t²`. -/
noncomputable def ex87wTilde (q t : ℝ) : ℝ := 1 / t + q / t ^ 2

/-- `w̃` solves (5.83) `w(qt) = (1/q + (1 - q)/(qt) + r(t)) w(t)` with
`r(t) = (q - 1)/t² (1 + q/t)⁻¹`. -/
theorem ex87_wTilde (hq : 1 < q) {t : ℝ} (ht : 0 < t) :
    ex87wTilde q (q * t) =
      (1 / q + (1 - q) / (q * t) + (q - 1) / t ^ 2 * (1 + q / t)⁻¹) * ex87wTilde q t := by
  have : q ≠ 0 := by positivity
  have : t + q ≠ 0 := by linarith
  have : t ≠ 0 := ht.ne'
  unfold ex87wTilde
  rw [show 1 + q / t = (t + q) / t by field_simp]
  field_simp
  ring

/-! ### (5.84) -/

/-- The solutions of (5.80) tend to `0`. -/
theorem IsJacobiSol.tendsto_zero {hq : 1 < q} {y : ℝ → ℝ} (h : IsJacobiSol q hq y) :
    Tendsto (fun n : ℕ ↦ y (q ^ n)) atTop (𝓝 0) := by
  set a : ℕ → ℝ := fun n ↦ y (q ^ n)
  have hrec : ∀ n, a (n + 1) = (1 + a n) / q ^ n := fun n ↦ by
    have := h.apply_pow n
    have : q ^ n ≠ 0 := by positivity
    field_simp
    simp only [a]; linarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt 2 hq
  set B := max |a N| 1
  have hB : ∀ k, |a (N + k)| ≤ B := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      have hqk : 2 ≤ q ^ (N + k) := hN.le.trans (pow_le_pow_right₀ hq.le (by omega))
      rw [← add_assoc, hrec, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q ^ (N + k)),
        div_le_iff₀ (by positivity)]
      have := abs_add_le 1 (a (N + k))
      rw [abs_one] at this
      have h1 : (1 : ℝ) ≤ B := le_max_right _ _
      nlinarith [abs_nonneg (a (N + k))]
  have hle : ∀ k, |a (N + k + 1)| ≤ (1 + B) * (q⁻¹) ^ k := by
    intro k
    rw [hrec, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q ^ (N + k)), inv_pow,
      ← div_eq_mul_inv]
    refine div_le_div₀ (by positivity) ?_ (by positivity)
      (pow_le_pow_right₀ hq.le (by omega))
    exact (abs_add_le _ _).trans (by simpa using hB k)
  have hlim : Tendsto (fun k ↦ (1 + B) * (q⁻¹) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hq)).const_mul (1 + B)
  rw [← Filter.tendsto_add_atTop_iff_nat (N + 1)]
  refine squeeze_zero_norm (fun k ↦ ?_) hlim
  rw [show k + (N + 1) = N + k + 1 by ring, Real.norm_eq_abs]
  exact hle k

/-- **(5.84).** Every solution of Jacobi's equation (5.80) on `q^ℕ₀` satisfies
`y(t) = (q/t)(1 + o(1))`: `(t/q) y(t) → 1` as `t = q^n → ∞`. -/
theorem ex87_asymptotic {hq : 1 < q} {y : ℝ → ℝ} (h : IsJacobiSol q hq y) :
    Tendsto (fun n : ℕ ↦ q ^ n / q * y (q ^ n)) atTop (𝓝 1) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have e : ∀ n : ℕ, q ^ (n + 1) / q * y (q ^ (n + 1)) = 1 + y (q ^ n) := fun n ↦ by
    have := h.apply_pow n
    have hq0 : q ≠ 0 := by positivity
    have e' : q ^ (n + 1) / q = q ^ n := by rw [pow_succ, mul_div_cancel_right₀ _ hq0]
    rw [e']
    linarith
  simp only [e]
  simpa using h.tendsto_zero.const_add 1

/-- Jacobi's equation has a solution (with `y(1) = 0`). -/
theorem exists_isJacobiSol (hq : 1 < q) : ∃ y, IsJacobiSol q hq y := by
  classical
  let a : ℕ → ℝ := fun n ↦ Nat.rec 0 (fun k ak ↦ (1 + ak) / q ^ k) n
  have hinj : Function.Injective fun n : ℕ ↦ q ^ n := pow_right_injective₀ (by linarith) hq.ne'
  let y : ℝ → ℝ := fun t ↦ if h : ∃ n : ℕ, q ^ n = t then a h.choose else 0
  have hy : ∀ n, y (q ^ n) = a n := fun n ↦ by
    have h : ∃ m : ℕ, q ^ m = q ^ n := ⟨n, rfl⟩
    simp only [y, h, ↓reduceDIte]
    rw [hinj h.choose_spec]
  refine ⟨y, ?_⟩
  rintro t ⟨n, rfl⟩
  simp only
  rw [sigma_qNumbers hq n, hy (n + 1), hy n]
  have : q ^ n ≠ 0 := by positivity
  change q ^ n * ((1 + a n) / q ^ n) - a n = 1
  field_simp
  ring

/-- **(5.84).** The second order equation `qt y(q²t) - (t + 1) y(qt) + y(t) = 0` has a solution
with `y(t) = (q/t)(1 + o(1))` as `t → ∞`. -/
theorem ex87_exists (hq : 1 < q) : ∃ y : ℝ → ℝ,
    (∀ n : ℕ, q * q ^ n * y (q ^ (n + 2)) - (q ^ n + 1) * y (q ^ (n + 1)) + y (q ^ n) = 0) ∧
      Tendsto (fun n : ℕ ↦ q ^ n / q * y (q ^ n)) atTop (𝓝 1) := by
  obtain ⟨y, hy⟩ := exists_isJacobiSol hq
  exact ⟨y, ex87_secondOrder hy, ex87_asymptotic hy⟩

end TimeScale.Systems
