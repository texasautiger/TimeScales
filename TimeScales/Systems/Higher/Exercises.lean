/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Higher.Cauchy
public import TimeScales.TaylorMonomials
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Wronskians and Cauchy functions of model equations (Bohner & Peterson, §5.5,
Exercise 5.102, Example 5.115, Exercises 5.118 (i) and 5.120 (i))

The model functions are complex-valued, like the exponential `e_λ(t, t₀)` (`TimeScale.deltaExp`)
and the Taylor monomials `h_k(t, s)` (`TimeScale.taylorMono`).

## Main statements

* Exercise 5.102 (i), for any number of exponentials:
  `W(e_{λ₁}, …, e_{λ_m}) = e_{λ₁} ⋯ e_{λ_m} ∏_{i < j} (λ_j - λ_i)` (`TimeScale.Systems.wronskian_expChain`).
* Exercise 5.102 (ii): `W(h₀, …, h_{m-1}) = 1` (`TimeScale.Systems.wronskian_taylorChain`).
* Example 5.115: the Cauchy function of `y^{Δ^{n+1}} = 0` is `h_n(t, σ(s))`
  (`TimeScale.Systems.cauchyChain_zero`); Exercise 5.118 (i) is the case `n = 2`.
* Exercise 5.120 (i), for any order: the solution of `y^{Δ^{n+1}} = 1` with zero initial values
  at `t₀` is `h_{n+1}(t, t₀)` (`TimeScale.Systems.eq_taylorMono_of_isHSolutionF_one`).
* Exercise 5.118 (ii): if `μ ≠ 1`, the Cauchy function of `y^{ΔΔΔ} - y^Δ = 0` is
  `(e₁(t, σ(s)) + e₋₁(t, σ(s))) / 2 - 1` (`TimeScale.Systems.cauchyChain_ex118_ii_apply`).
* Exercise 5.120 (ii): if `μ ≠ 1`, the solution of `y^{ΔΔΔ} - y^Δ = 2` with zero initial values
  at `t₀` is `e₁(t, t₀) - e₋₁(t, t₀) - 2(t - t₀)` (`TimeScale.Systems.eq_sinhChain_of_isHSolutionF`).
-/

@[expose] public section
open Set Filter Topology TimeScale

namespace TimeScale.Systems

open TimeScale

variable {T : TimeScale}

/-! ### Exponentials (Exercise 5.102 (i)) -/

/-- The chain of `e_λ(·, t₀)`: `y^{Δ^i} = λ^i e_λ(·, t₀)`. -/
noncomputable def expChain (T : TimeScale) (l : ℂ) (t₀ : ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  l ^ i * T.deltaExp (fun _ ↦ l) t t₀

theorem isDeltaChain_expChain {l : ℂ} (hl : T.IsRegressive fun _ ↦ l) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (m : ℕ) : IsDeltaChain T (expChain T l t₀) m := by
  intro k _ t ht
  have h := (T.hasDeltaDerivAt_deltaExp hl ht₀ (T.kappa_subset ht)).const_mul (l ^ k)
  have e : expChain T l t₀ (k + 1) t = l ^ k * (l * T.deltaExp (fun _ ↦ l) t t₀) := by
    simp only [expChain, pow_succ]; ring
  rw [e]
  exact h

/-- **Exercise 5.102 (i).** `W(e_{λ₁}, …, e_{λ_m}) = e_{λ₁} ⋯ e_{λ_m} ∏_{i < j} (λ_j - λ_i)`,
a Vandermonde determinant. -/
theorem wronskian_expChain {m : ℕ} (l : Fin m → ℂ) (t₀ t : ℝ) :
    wronskian m (fun j ↦ expChain T (l j) t₀) t =
      (∏ j, T.deltaExp (fun _ ↦ l j) t t₀) * ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (l j - l i) := by
  have hM : wronskMat m (fun j ↦ expChain T (l j) t₀) t =
      Matrix.transpose (Matrix.vandermonde l) *
        Matrix.diagonal fun j ↦ T.deltaExp (fun _ ↦ l j) t t₀ := by
    ext i j
    simp [wronskMat, expChain, Matrix.vandermonde, Matrix.mul_diagonal]
  rw [wronskian, hM, Matrix.det_mul, Matrix.det_transpose, Matrix.det_vandermonde,
    Matrix.det_diagonal, mul_comm]

/-! ### Taylor monomials (Exercise 5.102 (ii), Example 5.115, Exercises 5.118 (i), 5.120 (i)) -/

/-- The chain of `h_j(·, s)`: `y^{Δ^i} = h_{j-i}(·, s)` for `i ≤ j` and `0` for `i > j`. -/
noncomputable def taylorChain (T : TimeScale) (j : ℕ) (s : ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  if i ≤ j then taylorMono T (j - i) t s else 0

theorem isDeltaChain_taylorChain (j : ℕ) {s : ℝ} (hs : s ∈ T) (m : ℕ) :
    IsDeltaChain T (taylorChain T j s) m := by
  intro i _ t ht
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h := hasDeltaDerivAt_taylorMono (T := T) (j - i - 1) hs ht
    rw [show j - i - 1 + 1 = j - i by omega] at h
    have e : taylorChain T j s (i + 1) t = taylorMono T (j - i - 1) t s := by
      simp [taylorChain, show i + 1 ≤ j by omega, show j - (i + 1) = j - i - 1 by omega]
    rw [e]
    exact h.congr (T.kappa_subset ht) fun u _ ↦ by simp [taylorChain, hij.le]
  · have e : taylorChain T i s (i + 1) t = 0 := by simp [taylorChain]
    rw [e]
    exact (hasDeltaDerivAt_const T (1 : ℂ) t).congr (T.kappa_subset ht) fun u _ ↦ by
      simp [taylorChain, taylorMono_zero_apply]
  · have e : taylorChain T j s (i + 1) t = 0 := by simp [taylorChain, show ¬i + 1 ≤ j by omega]
    rw [e]
    exact (hasDeltaDerivAt_const T (0 : ℂ) t).congr (T.kappa_subset ht) fun u _ ↦ by
      simp [taylorChain, show ¬i ≤ j by omega]

/-- **Exercise 5.102 (ii).** `W(h₀(·, s), …, h_{m-1}(·, s)) = 1` everywhere: the Wronski matrix
is upper triangular with `h₀ = 1` on the diagonal. -/
theorem wronskian_taylorChain (m : ℕ) (s t : ℝ) :
    wronskian m (fun j ↦ taylorChain T j s) t = 1 := by
  rw [wronskian, Matrix.det_of_isUpperTriangular]
  · simp [wronskMat, taylorChain, taylorMono_zero_apply]
  · intro i j hji
    simp only [wronskMat, Matrix.of_apply, taylorChain]
    have : ¬(i : ℕ) ≤ j := not_le.mpr hji
    simp [this]

/-- `y^{Δ^{n+1}} = 0` (all coefficients zero) is regressive. -/
theorem isHRegressive_zero_coeff (n : ℕ) : IsHRegressive T n (fun _ _ ↦ (0 : ℂ)) :=
  (isHRegressive_iff fun _ ↦ isRdContinuous_const T _).mpr fun t _ ↦ by simp [regSum]

/-- `h_n(·, s)` solves `y^{Δ^{n+1}} = 0`. -/
theorem isHSolution_taylorChain (n : ℕ) {s : ℝ} (hs : s ∈ T) :
    IsHSolution T (n + 1) (fun _ _ ↦ (0 : ℂ)) (taylorChain T n s) :=
  ⟨isDeltaChain_taylorChain n hs _, fun t _ ↦ by simp [lOp, taylorChain]⟩

/-- **Example 5.115.** The Cauchy function of `y^{Δ^{n+1}} = 0` is `y(t, s) = h_n(t, σ(s))`
(with its derivatives). -/
theorem cauchyChain_zero (n : ℕ) {s : ℝ} (hs : s ∈ T) :
    ∀ k < n + 1, ∀ t ∈ T,
      cauchyChain T n (fun _ _ ↦ (0 : ℂ)) s k t = taylorChain T n (T.σ s) k t := by
  have hσ := T.sigma_mem hs
  obtain ⟨hY, hY0⟩ := isCauchyChain (isHRegressive_zero_coeff (T := T) (n + 1)) hs
  refine IsHSolution.eq_of_eq (isHRegressive_zero_coeff (n + 1)) hY
    (isHSolution_taylorChain n hσ) hσ fun k hk ↦ ?_
  rw [hY0 k hk]
  by_cases h : k = n
  · subst h; simp [taylorChain, taylorMono_zero_apply]
  · have e : n - k = (n - k - 1) + 1 := by omega
    simp only [h, ↓reduceIte, taylorChain, show k ≤ n by omega]
    rw [e, taylorMono_succ_self]

/-- **Exercise 5.118 (i).** The Cauchy function of `y^{ΔΔΔ} = 0` is `h₂(t, σ(s))`. -/
theorem cauchyChain_ex118_i {s : ℝ} (hs : s ∈ T) {t : ℝ} (ht : t ∈ T) :
    cauchyChain T 2 (fun _ _ ↦ (0 : ℂ)) s 0 t = taylorMono T 2 t (T.σ s) := by
  rw [cauchyChain_zero 2 hs 0 (by norm_num) t ht]
  simp [taylorChain]

/-- **Exercise 5.120 (i)** (any order). If `y^{Δ^{n+1}} = 1` and `y^{Δ^k}(t₀) = 0` for
`k ≤ n`, then `y = h_{n+1}(·, t₀)` (with its derivatives). For `n = 2` this is the book's
`y^{ΔΔΔ} = 1`, `y(t₀) = y^Δ(t₀) = y^{ΔΔ}(t₀) = 0`. -/
theorem eq_taylorMono_of_isHSolutionF_one (n : ℕ) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {D : ℕ → ℝ → ℂ}
    (hD : IsHSolutionF T (n + 1) (fun _ _ ↦ 0) (fun _ ↦ 1) D) (h0 : ∀ k < n + 1, D k t₀ = 0) :
    ∀ k < n + 1, ∀ t ∈ T, D k t = taylorChain T (n + 1) t₀ k t := by
  have hE : IsHSolutionF T (n + 1) (fun _ _ ↦ 0) (fun _ ↦ 1) (taylorChain T (n + 1) t₀) :=
    ⟨isDeltaChain_taylorChain _ ht₀ _, fun t _ ↦ by
      simp [lOp, taylorChain, taylorMono_zero_apply]⟩
  refine IsHSolutionF.eq_of_eq (isHRegressive_zero_coeff (n + 1)) (isRdContinuous_const T 1) hD
    hE ht₀ fun k hk ↦ ?_
  rw [h0 k hk]
  have e : n + 1 - k = (n - k) + 1 := by omega
  simp only [taylorChain, show k ≤ n + 1 by omega, ↓reduceIte]
  rw [e, taylorMono_succ_self]

/-! ### `y^{ΔΔΔ} - y^Δ = 0` and `= 2` (Exercises 5.118 (ii), 5.120 (ii)) -/

section Hyperbolic

/-- The chain `α_k e₁(·, s) + β_k e₋₁(·, s) + γ_k h₁(·, s) + δ_k`. -/
noncomputable def combChain (T : TimeScale) (s : ℝ) (α β γ δ : ℕ → ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  α k * T.deltaExp (fun _ ↦ 1) t s + β k * T.deltaExp (fun _ ↦ -1) t s +
    γ k * taylorMono T 1 t s + δ k

theorem isRegressive_one (T : TimeScale) : T.IsRegressive (fun _ ↦ (1 : ℂ)) where
  rdContinuous := isRdContinuous_const T _
  regressive t _ := by
    have := T.mu_nonneg t
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith

theorem isRegressive_neg_one (hμ : ∀ t ∈ T.kappa, T.μ t ≠ 1) :
    T.IsRegressive (fun _ ↦ (-1 : ℂ)) where
  rdContinuous := isRdContinuous_const T _
  regressive t ht := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    exact hμ t ht (by linarith)

/-- `combChain` is a chain of derivatives as soon as the coefficients follow
`e₁^Δ = e₁`, `e₋₁^Δ = -e₋₁`, `h₁^Δ = 1`. -/
theorem isDeltaChain_combChain (hμ : ∀ t ∈ T.kappa, T.μ t ≠ 1) {s : ℝ} (hs : s ∈ T)
    {α β γ δ : ℕ → ℂ} {m : ℕ}
    (h : ∀ k < m, α (k + 1) = α k ∧ β (k + 1) = -β k ∧ γ (k + 1) = 0 ∧ δ (k + 1) = γ k) :
    IsDeltaChain T (combChain T s α β γ δ) m := by
  intro k hk t ht
  obtain ⟨h1, h2, h3, h4⟩ := h k hk
  have tT := T.kappa_subset ht
  have hd := ((((T.hasDeltaDerivAt_deltaExp (isRegressive_one T) hs tT).const_mul (α k)).add
    ((T.hasDeltaDerivAt_deltaExp (isRegressive_neg_one hμ) hs tT).const_mul (β k))).add
    ((hasDeltaDerivAt_taylorMono (T := T) 0 hs ht).const_mul (γ k))).add
    (hasDeltaDerivAt_const T (δ k) t)
  convert hd using 1
  · rfl
  · simp only [combChain, h1, h2, h3, h4, taylorMono_zero_apply]
    ring

/-- The coefficients of `y^{ΔΔΔ} - y^Δ = 0`: `a₁ = -1`, `a₀ = a₂ = 0`. -/
def ex118Coeff (j : ℕ) (_ : ℝ) : ℂ := if j = 1 then -1 else 0

/-- `y^{ΔΔΔ} - y^Δ = 0` is regressive iff `μ ≠ 1` (here (5.87) is `1 - μ²`). -/
theorem isHRegressive_ex118 (hμ : ∀ t ∈ T.kappa, T.μ t ≠ 1) : IsHRegressive T 3 ex118Coeff := by
  refine (isHRegressive_iff fun j ↦ ?_).mpr fun t ht ↦ ?_
  · by_cases hj : j = 1
    · rw [show ex118Coeff j = fun _ ↦ (-1 : ℂ) from funext fun _ ↦ by simp [ex118Coeff, hj]]
      exact isRdContinuous_const T _
    · rw [show ex118Coeff j = fun _ ↦ (0 : ℂ) from funext fun _ ↦ by simp [ex118Coeff, hj]]
      exact isRdContinuous_const T _
  · simp only [regSum, Finset.sum_range_succ, Finset.sum_range_zero, ex118Coeff]
    norm_num
    intro h
    have h' := congrArg Complex.re h
    simp only [pow_two, Complex.add_re, Complex.one_re, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at h'
    have := T.mu_nonneg t
    have h1 : (1 - T.μ t) * (1 + T.μ t) = 0 := by linear_combination h'
    rcases mul_eq_zero.mp h1 with h1 | h1
    · exact hμ t ht (by linarith)
    · linarith

theorem lOp_combChain (s : ℝ) (α β γ δ : ℕ → ℂ) (t : ℝ) :
    lOp 3 ex118Coeff (combChain T s α β γ δ) t =
      combChain T s α β γ δ 3 t - combChain T s α β γ δ 1 t := by
  simp only [lOp, ex118Coeff, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- The chain of `cosh₁(·, s) - 1 = (e₁(·, s) + e₋₁(·, s)) / 2 - 1`. -/
noncomputable def coshChain (T : TimeScale) (s : ℝ) : ℕ → ℝ → ℂ :=
  combChain T s (fun _ ↦ 1 / 2) (fun k ↦ (-1) ^ k / 2) 0 fun k ↦ if k = 0 then -1 else 0

theorem isHSolution_coshChain (hμ : ∀ t ∈ T.kappa, T.μ t ≠ 1) {s : ℝ} (hs : s ∈ T) :
    IsHSolution T 3 ex118Coeff (coshChain T s) := by
  refine ⟨isDeltaChain_combChain hμ hs fun k _ ↦ ⟨rfl, by ring, rfl, by simp⟩, fun t _ ↦ ?_⟩
  rw [coshChain, lOp_combChain, combChain, combChain]
  norm_num

/-- **Exercise 5.118 (ii).** If `μ ≠ 1` on `T^κ`, the Cauchy function of `y^{ΔΔΔ} - y^Δ = 0` is
`y(t, s) = cosh₁(t, σ(s)) - 1 = (e₁(t, σ(s)) + e₋₁(t, σ(s))) / 2 - 1` (with its derivatives). -/
theorem cauchyChain_ex118_ii (hμ : ∀ t ∈ T.kappa, T.μ t ≠ 1) {s : ℝ} (hs : s ∈ T) :
    ∀ k < 3, ∀ t ∈ T, cauchyChain T 2 ex118Coeff s k t = coshChain T (T.σ s) k t := by
  have hσ := T.sigma_mem hs
  obtain ⟨hY, hY0⟩ := isCauchyChain (isHRegressive_ex118 hμ) hs
  refine IsHSolution.eq_of_eq (isHRegressive_ex118 hμ) hY (isHSolution_coshChain hμ hσ) hσ
    fun k hk ↦ ?_
  rw [hY0 k hk]
  simp only [coshChain, combChain, deltaExp_self, taylorMono_succ_self, Pi.zero_apply]
  interval_cases k <;> norm_num

/-- **Exercise 5.118 (ii)**, the Cauchy function itself. -/
theorem cauchyChain_ex118_ii_apply (hμ : ∀ t ∈ T.kappa, T.μ t ≠ 1) {s : ℝ} (hs : s ∈ T) {t : ℝ}
    (ht : t ∈ T) : cauchyChain T 2 ex118Coeff s 0 t =
      (T.deltaExp (fun _ ↦ 1) t (T.σ s) + T.deltaExp (fun _ ↦ -1) t (T.σ s)) / 2 - 1 := by
  rw [cauchyChain_ex118_ii hμ hs 0 (by norm_num) t ht, coshChain, combChain]
  simp
  ring

/-- The chain of `2 sinh₁(·, t₀) - 2 h₁(·, t₀) = e₁(·, t₀) - e₋₁(·, t₀) - 2 (t - t₀)`. -/
noncomputable def sinhChain (T : TimeScale) (t₀ : ℝ) : ℕ → ℝ → ℂ :=
  combChain T t₀ (fun _ ↦ 1) (fun k ↦ -(-1) ^ k) (fun k ↦ if k = 0 then -2 else 0)
    fun k ↦ if k = 1 then -2 else 0

/-- **Exercise 5.120 (ii).** If `μ ≠ 1` on `T^κ`, the solution of `y^{ΔΔΔ} - y^Δ = 2`,
`y(t₀) = y^Δ(t₀) = y^{ΔΔ}(t₀) = 0`, is `y(t) = e₁(t, t₀) - e₋₁(t, t₀) - 2 h₁(t, t₀)`
(with its derivatives); here `h₁(t, t₀) = t - t₀`. -/
theorem eq_sinhChain_of_isHSolutionF (hμ : ∀ t ∈ T.kappa, T.μ t ≠ 1) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    {D : ℕ → ℝ → ℂ} (hD : IsHSolutionF T 3 ex118Coeff (fun _ ↦ 2) D)
    (h0 : ∀ k < 3, D k t₀ = 0) : ∀ k < 3, ∀ t ∈ T, D k t = sinhChain T t₀ k t := by
  have hE : IsHSolutionF T 3 ex118Coeff (fun _ ↦ 2) (sinhChain T t₀) := by
    refine ⟨isDeltaChain_combChain hμ ht₀ fun k hk ↦ ⟨rfl, by ring, by simp, ?_⟩, fun t _ ↦ ?_⟩
    · interval_cases k <;> simp
    · rw [sinhChain, lOp_combChain, combChain, combChain]
      norm_num
  refine IsHSolutionF.eq_of_eq (isHRegressive_ex118 hμ) (isRdContinuous_const T 2) hD hE ht₀
    fun k hk ↦ ?_
  rw [h0 k hk]
  simp only [sinhChain, combChain, deltaExp_self, taylorMono_succ_self]
  interval_cases k <;> norm_num

end Hyperbolic

end TimeScale.Systems
