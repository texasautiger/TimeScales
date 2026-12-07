/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.ConstantCoeff
public import TimeScales.Examples
public import TimeScales.Systems.Asymptotic.Transform

/-!
# Constant coefficient examples (Bohner & Peterson, §5.2, Examples 5.31, 5.33, 5.36 and
Exercises 5.34, 5.37)

## General tools

* `TimeScale.Systems.mExp_of_distinct`: if `(A - λ₁)(A - λ₂) = 0` with `λ₁ ≠ λ₂`, then
  `e_A = e_{λ₁} I + (e_{λ₂} - e_{λ₁}) / (λ₂ - λ₁) (A - λ₁ I)` (Putzer, two eigenvalues).
* `TimeScale.Systems.mExp_of_double`: if `(A - λ)² = 0`, then `e_A = e_λ (I + f (A - λ I))` with
  `f(t) = ∫_{t₀}^t Δs / (1 + λ μ(s))` (`TimeScale.Systems.putzerF`).
* `TimeScale.Systems.eq_sum_of_isVSolution`, `TimeScale.Systems.eq_sum_eigen`: `n` solutions with independent initial
  values (for example `e_{λ_k} ξ_k` for independent eigenvectors) give every solution.

## Examples

* Example 5.31 (`TimeScale.Systems.ex531`), Exercise 5.34 (`TimeScale.Systems.ex534_i`, …, `TimeScale.Systems.ex534_iv`): general
  solutions from eigenvectors.
* Example 5.33 (`TimeScale.Systems.ex533`): the real general solution, from the real and imaginary parts of
  `e_{2i}(t, t₀) (1, -3 + 2i)`.
* Example 5.36 (`TimeScale.Systems.ex536`, `TimeScale.Systems.putzerF_reals`, `TimeScale.Systems.putzerF_integers`) and
  Exercise 5.37 (`TimeScale.Systems.ex537_i`, `TimeScale.Systems.ex537_ii`, `TimeScale.Systems.ex537_iii`): `e_A` by Putzer's
  algorithm. On `ℝ` and `ℤ`: `TimeScale.Systems.ex536_reals`, `TimeScale.Systems.ex536_integers`, `TimeScale.Systems.ex537_i_reals`,
  …, `TimeScale.Systems.ex537_iii_integers`.

The matrices of (5.13) and (5.16) are lost in our copy of the text and are reconstructed from
the eigenvalues, eigenvectors and `P`-matrices that the text gives.
-/

@[expose] public section
open Set Filter Topology Matrix

namespace TimeScale.Systems

open TimeScale

variable {T : TimeScale} {n : Type*} [Fintype n] [DecidableEq n]

/-! ### General tools -/

/-- If `A` is annihilated by `(A - λ₁)(A - λ₂)` with `λ₁ ≠ λ₂`, then
`e_A(t, t₀) = e_{λ₁}(t, t₀) I + (e_{λ₂}(t, t₀) - e_{λ₁}(t, t₀)) / (λ₂ - λ₁) (A - λ₁ I)`
(the Putzer algorithm for two distinct eigenvalues). -/
theorem mExp_of_distinct {A : Matrix n n ℂ} (hA : IsMRegressive T (fun _ ↦ A)) {l₁ l₂ : ℂ}
    (hne : l₁ ≠ l₂) (hCH : (A - l₁ • 1) * (A - l₂ • 1) = 0)
    (h₁ : T.IsRegressive (fun _ ↦ l₁)) (h₂ : T.IsRegressive (fun _ ↦ l₂)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) : ∀ t ∈ T, mExp T (fun _ ↦ A) t t₀ =
      T.deltaExp (fun _ ↦ l₁) t t₀ • 1 +
        ((T.deltaExp (fun _ ↦ l₂) t t₀ - T.deltaExp (fun _ ↦ l₁) t t₀) / (l₂ - l₁)) •
          (A - l₁ • 1) := by
  set N := A - l₁ • (1 : Matrix n n ℂ)
  have hsub : l₂ - l₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hAN : A * N = l₂ • N := by
    have hcomm : Commute (A - l₂ • 1) N :=
      ((Commute.refl A).sub_right ((Commute.one_right A).smul_right l₁)).sub_left
        ((Commute.one_left N).smul_left l₂)
    have hc : (A - l₂ • 1) * N = (A - l₁ • 1) * (A - l₂ • 1) := hcomm.eq
    rw [hCH, sub_mul, smul_mul, Matrix.one_mul, sub_eq_zero] at hc
    exact hc
  set e₁ := fun t ↦ T.deltaExp (fun _ ↦ l₁) t t₀
  set e₂ := fun t ↦ T.deltaExp (fun _ ↦ l₂) t t₀
  let X : ℝ → Matrix n n ℂ := fun t ↦ e₁ t • 1 + ((e₂ t - e₁ t) / (l₂ - l₁)) • N
  have hX : IsMSolution T (fun _ ↦ A) X := by
    intro t ht i j
    have d₁ := T.hasDeltaDerivAt_deltaExp h₁ ht₀ (T.kappa_subset ht)
    have d₂ := T.hasDeltaDerivAt_deltaExp h₂ ht₀ (T.kappa_subset ht)
    have d := ((d₁.const_mul ((1 : Matrix n n ℂ) i j)).add
      (((d₂.sub d₁).const_mul ((l₂ - l₁)⁻¹)).const_mul (N i j)))
    convert d using 1
    · funext s
      simp only [X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e₁, e₂]
      ring
    · have hm : A * X t = (l₁ * e₁ t) • 1 + (e₁ t + l₂ * ((e₂ t - e₁ t) / (l₂ - l₁))) • N := by
        simp only [X, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hAN, smul_smul]
        rw [show A = N + l₁ • (1 : Matrix n n ℂ) by simp [N]]
        simp only [smul_add, add_smul, smul_smul, mul_comm]
        abel
      rw [hm]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e₁, e₂]
      field_simp
      ring
  intro t ht
  refine (eq_mExp hA hX ht₀ ?_ t ht).symm
  simp [X, e₁, e₂]

/-- `f(t) = ∫_{t₀}^t Δs / (1 + λ μ(s))`, the function in Example 5.36. -/
noncomputable def putzerF (T : TimeScale) (l : ℂ) (t₀ t : ℝ) : ℂ :=
  T.deltaIntegral (fun s ↦ (1 + (T.μ s : ℂ) * l)⁻¹) t₀ t

theorem isRdContinuous_inv_one_add {l : ℂ} (hl : T.IsRegressive (fun _ ↦ l)) :
    T.IsRdContinuous (fun s ↦ (1 + (T.μ s : ℂ) * l)⁻¹) := by
  exact (rd_inv_one_add_mu hl).congr fun s _ ↦ by rw [Complex.real_smul]

/-- If `(A - λ I)² = 0`, then `e_A(t, t₀) = e_λ(t, t₀) (I + f(t) (A - λ I))` with
`f(t) = ∫_{t₀}^t Δs / (1 + λ μ(s))` (the Putzer algorithm for a double eigenvalue). -/
theorem mExp_of_double {A : Matrix n n ℂ} (hA : IsMRegressive T (fun _ ↦ A)) {l : ℂ}
    (hN : (A - l • 1) * (A - l • 1) = 0) (hl : T.IsRegressive (fun _ ↦ l)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) : ∀ t ∈ T, mExp T (fun _ ↦ A) t t₀ =
      T.deltaExp (fun _ ↦ l) t t₀ • (1 + putzerF T l t₀ t • (A - l • 1)) := by
  set N := A - l • (1 : Matrix n n ℂ)
  have hAN : A * N = l • N := by
    have : A = N + l • (1 : Matrix n n ℂ) := by simp [N]
    rw [this, add_mul, hN, zero_add, smul_mul, Matrix.one_mul]
  set e := fun t ↦ T.deltaExp (fun _ ↦ l) t t₀
  let X : ℝ → Matrix n n ℂ := fun t ↦ e t • (1 + putzerF T l t₀ t • N)
  have hX : IsMSolution T (fun _ ↦ A) X := by
    intro t ht i j
    have tT := T.kappa_subset ht
    have de := T.hasDeltaDerivAt_deltaExp hl ht₀ tT
    have df := T.hasDeltaDerivAt_deltaIntegral (isRdContinuous_inv_one_add hl) ht₀ tT
    have hσ := T.deltaExp_sigma hl tT ht₀
    have hne : 1 + (T.μ t : ℂ) * l ≠ 0 := by
      have := hl.one_add_mu_smul_ne_zero tT
      rwa [Complex.real_smul] at this
    have d := (de.const_mul ((1 : Matrix n n ℂ) i j)).add
      ((de.mul df tT).const_mul (N i j))
    convert d using 1
    · funext s
      simp only [X, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, e, putzerF]
      ring
    · have hm : A * X t = (l * e t) • 1 + (e t + l * e t * putzerF T l t₀ t) • N := by
        simp only [X, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hAN, smul_smul]
        rw [show A = N + l • (1 : Matrix n n ℂ) by simp [N]]
        simp only [smul_add, add_smul, smul_smul]
        module
      have hne' : 1 + l * (T.μ t : ℂ) ≠ 0 := by rwa [mul_comm]
      rw [hm, hσ, Complex.real_smul]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e, putzerF]
      field_simp
      ring
  intro t ht
  refine (eq_mExp hA hX ht₀ ?_ t ht).symm
  simp [X, e, putzerF]

/-- `n` solutions whose values at `t₀` form an invertible matrix give every solution of
`x^Δ = A(t) x`: `x = ∑_k c_k Y_k`. -/
theorem eq_sum_of_isVSolution {𝕂 : Type*} [RCLike 𝕂] {A : ℝ → Matrix n n 𝕂}
    (hA : IsMRegressive T A) {Y : n → ℝ → n → 𝕂} (hY : ∀ k, IsVSolution T A 0 (Y k)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) (hdet : (Matrix.of fun i k ↦ Y k t₀ i).det ≠ 0) {x : ℝ → n → 𝕂}
    (hx : IsVSolution T A 0 x) : ∃ c : n → 𝕂, ∀ t ∈ T, x t = ∑ k, c k • Y k t := by
  set M : Matrix n n 𝕂 := Matrix.of fun i k ↦ Y k t₀ i
  refine ⟨M⁻¹ *ᵥ x t₀, IsVSolution.eq_of_eq hA (isRdContinuous_const T 0) hx ?_ ht₀ ?_⟩
  · intro t ht
    rw [hasDeltaDerivAt_pi]
    intro i
    have h := hasDeltaDerivAt_finset_sum (T := T) Finset.univ fun k _ ↦
      (hasDeltaDerivAt_pi.mp (hY k t ht) i).const_mul ((M⁻¹ *ᵥ x t₀) k)
    convert h using 1
    · funext s
      simp [Finset.sum_apply]
    · simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec_sum, Matrix.mulVec_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · have hM : M *ᵥ (M⁻¹ *ᵥ x t₀) = x t₀ := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    conv_lhs => rw [← hM]
    funext i
    simp [Matrix.mulVec, dotProduct, M, Finset.sum_apply, mul_comm]

/-- A constant matrix is regressive if `det(I + c A) = ∏ (1 + c λ_k)` and every `λ_k` is
regressive. -/
theorem isMRegressive_of_det {A : Matrix n n ℂ} {l : n → ℂ}
    (hdet : ∀ c : ℂ, (1 + c • A).det = ∏ k, (1 + c * l k))
    (hl : ∀ k, ∀ t ∈ T.kappa, 1 + (T.μ t : ℂ) * l k ≠ 0) : IsMRegressive T (fun _ ↦ A) :=
  ⟨isRdContinuous_const T _, fun t ht ↦ by
    rw [real_smul_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hl k t ht⟩

theorem one_add_mu_mul_ne_zero_of_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    1 + (T.μ t : ℂ) * a ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  nlinarith [T.mu_nonneg t]

theorem one_add_mu_mul_I_ne_zero (b : ℝ) (t : ℝ) : 1 + (T.μ t : ℂ) * (b * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- With `n` eigenpairs `(λ_k, ξ_k)` whose eigenvectors form an invertible matrix, every solution
of `x^Δ = A x` is `x(t) = ∑_k c_k e_{λ_k}(t, t₀) ξ_k`. -/
theorem eq_sum_eigen {A : Matrix n n ℂ} (hA : IsMRegressive T (fun _ ↦ A)) {l : n → ℂ}
    {ξ : n → n → ℂ} (heig : ∀ k, A *ᵥ ξ k = l k • ξ k)
    (hdet : (Matrix.of fun i k ↦ ξ k i).det ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {x : ℝ → n → ℂ}
    (hx : IsVSolution T (fun _ ↦ A) 0 x) :
    ∃ c : n → ℂ, ∀ t ∈ T, x t = ∑ k, c k • (T.deltaExp (fun _ ↦ l k) t t₀ • ξ k) := by
  have hξ : ∀ k, ξ k ≠ 0 := by
    intro k hk
    apply hdet
    refine Matrix.det_eq_zero_of_column_eq_zero k fun i ↦ ?_
    simp [hk]
  exact eq_sum_of_isVSolution hA (fun k ↦ eigen_isVSolution hA (hξ k) (heig k) ht₀) ht₀
    (by simpa [T.deltaExp_self] using hdet) hx

/-! ### Example 5.31 -/

/-- The coefficient matrix of (5.12). -/
def matEx531 : Matrix (Fin 2) (Fin 2) ℂ := !![-3, -2; 3, 4]

theorem isMRegressive_ex531 (h : T.IsRegressive (fun _ ↦ (-2 : ℂ))) :
    IsMRegressive T (fun _ ↦ matEx531) := by
  refine isMRegressive_of_det (l := ![-2, 3]) (fun c ↦ ?_) fun k t ht ↦ ?_
  · simp [matEx531, Matrix.det_fin_two, Fin.prod_univ_two]; ring
  · fin_cases k
    · simpa [Complex.real_smul] using h.regressive t ht
    · simpa using one_add_mu_mul_ne_zero_of_nonneg (T := T) (by norm_num : (0 : ℝ) ≤ 3) t

/-- **Example 5.31.** If `-2` is regressive, every solution of (5.12) is
`x(t) = c₁ e_{-2}(t, t₀) (2, -1) + c₂ e_3(t, t₀) (1, -3)`. -/
theorem ex531 (h : T.IsRegressive (fun _ ↦ (-2 : ℂ))) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {x : ℝ → Fin 2 → ℂ}
    (hx : IsVSolution T (fun _ ↦ matEx531) 0 x) :
    ∃ c : Fin 2 → ℂ, ∀ t ∈ T, x t = c 0 • (T.deltaExp (fun _ ↦ -2) t t₀ • ![2, -1]) +
      c 1 • (T.deltaExp (fun _ ↦ 3) t t₀ • ![1, -3]) := by
  obtain ⟨c, hc⟩ := eq_sum_eigen (isMRegressive_ex531 h) (l := ![-2, 3])
    (ξ := ![![2, -1], ![1, -3]])
    (fun k ↦ by fin_cases k <;> ext i <;> fin_cases i <;>
      simp [matEx531, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num)
    (by simp [Matrix.det_fin_two]; norm_num) ht₀ hx
  exact ⟨c, fun t ht ↦ by rw [hc t ht, Fin.sum_univ_two]; rfl⟩

/-! ### Exercise 5.34 -/

/-- Exercise 5.34 (i). -/
def matEx534_i : Matrix (Fin 2) (Fin 2) ℂ := !![3, -1; 5, -3]

theorem isMRegressive_ex534_i (h : T.IsRegressive (fun _ ↦ (-2 : ℂ))) :
    IsMRegressive T (fun _ ↦ matEx534_i) := by
  refine isMRegressive_of_det (l := ![2, -2]) (fun c ↦ ?_) fun k t ht ↦ ?_
  · simp [matEx534_i, Matrix.det_fin_two, Fin.prod_univ_two]; ring
  · fin_cases k
    · simpa using one_add_mu_mul_ne_zero_of_nonneg (T := T) (by norm_num : (0 : ℝ) ≤ 2) t
    · simpa [Complex.real_smul] using h.regressive t ht

/-- **Exercise 5.34 (i).** If `-2` is regressive, every solution of `x^Δ = (3, -1; 5, -3) x` is
`c₁ e_2(t, t₀) (1, 1) + c₂ e_{-2}(t, t₀) (1, 5)`. -/
theorem ex534_i (h : T.IsRegressive (fun _ ↦ (-2 : ℂ))) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    {x : ℝ → Fin 2 → ℂ} (hx : IsVSolution T (fun _ ↦ matEx534_i) 0 x) :
    ∃ c : Fin 2 → ℂ, ∀ t ∈ T, x t = c 0 • (T.deltaExp (fun _ ↦ 2) t t₀ • ![1, 1]) +
      c 1 • (T.deltaExp (fun _ ↦ -2) t t₀ • ![1, 5]) := by
  obtain ⟨c, hc⟩ := eq_sum_eigen (isMRegressive_ex534_i h) (l := ![2, -2])
    (ξ := ![![1, 1], ![1, 5]])
    (fun k ↦ by fin_cases k <;> ext i <;> fin_cases i <;>
      simp [matEx534_i, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num)
    (by simp [Matrix.det_fin_two]; norm_num) ht₀ hx
  exact ⟨c, fun t ht ↦ by rw [hc t ht, Fin.sum_univ_two]; rfl⟩

/-- Exercise 5.34 (ii). -/
def matEx534_ii : Matrix (Fin 2) (Fin 2) ℂ := !![2, 2; 3, -3]

theorem isMRegressive_ex534_ii (h : T.IsRegressive (fun _ ↦ (-4 : ℂ))) :
    IsMRegressive T (fun _ ↦ matEx534_ii) := by
  refine isMRegressive_of_det (l := ![3, -4]) (fun c ↦ ?_) fun k t ht ↦ ?_
  · simp [matEx534_ii, Matrix.det_fin_two, Fin.prod_univ_two]; ring
  · fin_cases k
    · simpa using one_add_mu_mul_ne_zero_of_nonneg (T := T) (by norm_num : (0 : ℝ) ≤ 3) t
    · simpa [Complex.real_smul] using h.regressive t ht

/-- **Exercise 5.34 (ii).** If `-4` is regressive, every solution of `x^Δ = (2, 2; 3, -3) x` is
`c₁ e_3(t, t₀) (2, 1) + c₂ e_{-4}(t, t₀) (1, -3)`. -/
theorem ex534_ii (h : T.IsRegressive (fun _ ↦ (-4 : ℂ))) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    {x : ℝ → Fin 2 → ℂ} (hx : IsVSolution T (fun _ ↦ matEx534_ii) 0 x) :
    ∃ c : Fin 2 → ℂ, ∀ t ∈ T, x t = c 0 • (T.deltaExp (fun _ ↦ 3) t t₀ • ![2, 1]) +
      c 1 • (T.deltaExp (fun _ ↦ -4) t t₀ • ![1, -3]) := by
  obtain ⟨c, hc⟩ := eq_sum_eigen (isMRegressive_ex534_ii h) (l := ![3, -4])
    (ξ := ![![2, 1], ![1, -3]])
    (fun k ↦ by fin_cases k <;> ext i <;> fin_cases i <;>
      simp [matEx534_ii, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num)
    (by simp [Matrix.det_fin_two]; norm_num) ht₀ hx
  exact ⟨c, fun t ht ↦ by rw [hc t ht, Fin.sum_univ_two]; rfl⟩

/-- Exercise 5.34 (iii). -/
def matEx534_iii : Matrix (Fin 2) (Fin 2) ℂ := !![1, -2; 5, -1]

theorem isMRegressive_ex534_iii :
    IsMRegressive T (fun _ ↦ matEx534_iii) := by
  refine isMRegressive_of_det (l := ![3 * Complex.I, -3 * Complex.I]) (fun c ↦ ?_) fun k t ht ↦ ?_
  · simp [matEx534_iii, Matrix.det_fin_two, Fin.prod_univ_two]; ring_nf; rw [Complex.I_sq]; ring
  · fin_cases k
    · simpa using one_add_mu_mul_I_ne_zero (T := T) (3) t
    · simpa using one_add_mu_mul_I_ne_zero (T := T) (-3) t

/-- **Exercise 5.34 (iii).** On every time scale, every solution of `x^Δ = (1, -2; 5, -1) x` is
`c₁ e_{3i}(t, t₀) (2, 1 - 3i) + c₂ e_{-3i}(t, t₀) (2, 1 + 3i)`. -/
theorem ex534_iii {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    {x : ℝ → Fin 2 → ℂ} (hx : IsVSolution T (fun _ ↦ matEx534_iii) 0 x) :
    ∃ c : Fin 2 → ℂ, ∀ t ∈ T,
      x t = c 0 • (T.deltaExp (fun _ ↦ 3 * Complex.I) t t₀ • ![2, 1 - 3 * Complex.I]) +
      c 1 • (T.deltaExp (fun _ ↦ -3 * Complex.I) t t₀ • ![2, 1 + 3 * Complex.I]) := by
  obtain ⟨c, hc⟩ := eq_sum_eigen isMRegressive_ex534_iii (l := ![3 * Complex.I, -3 * Complex.I])
    (ξ := ![![2, 1 - 3 * Complex.I], ![2, 1 + 3 * Complex.I]])
    (fun k ↦ by fin_cases k <;> ext i <;> fin_cases i <;>
      simp [matEx534_iii, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring)
    (by simp [Matrix.det_fin_two]; ring_nf; simp [Complex.ext_iff]) ht₀ hx
  exact ⟨c, fun t ht ↦ by rw [hc t ht, Fin.sum_univ_two]; rfl⟩

/-- Exercise 5.34 (iv). -/
def matEx534_iv : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 12, 4, -3]

theorem isMRegressive_ex534_iv (h₁ : T.IsRegressive (fun _ ↦ (-2 : ℂ)))
    (h₂ : T.IsRegressive (fun _ ↦ (-3 : ℂ))) : IsMRegressive T (fun _ ↦ matEx534_iv) := by
  refine isMRegressive_of_det (l := ![2, -2, -3]) (fun c ↦ ?_) fun k t ht ↦ ?_
  · simp [matEx534_iv, Matrix.det_fin_three, Fin.prod_univ_three]; ring
  · fin_cases k
    · simpa using one_add_mu_mul_ne_zero_of_nonneg (T := T) (by norm_num : (0 : ℝ) ≤ 2) t
    · simpa [Complex.real_smul] using h₁.regressive t ht
    · simpa [Complex.real_smul] using h₂.regressive t ht

/-- **Exercise 5.34 (iv).** If `-2` and `-3` are regressive, every solution of
`x^Δ = (0, 1, 0; 0, 0, 1; 12, 4, -3) x` is
`c₁ e_2(t, t₀) (1, 2, 4) + c₂ e_{-2}(t, t₀) (1, -2, 4) + c₃ e_{-3}(t, t₀) (1, -3, 9)`. -/
theorem ex534_iv (h₁ : T.IsRegressive (fun _ ↦ (-2 : ℂ))) (h₂ : T.IsRegressive (fun _ ↦ (-3 : ℂ)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {x : ℝ → Fin 3 → ℂ}
    (hx : IsVSolution T (fun _ ↦ matEx534_iv) 0 x) :
    ∃ c : Fin 3 → ℂ, ∀ t ∈ T, x t = c 0 • (T.deltaExp (fun _ ↦ 2) t t₀ • ![1, 2, 4]) +
      c 1 • (T.deltaExp (fun _ ↦ -2) t t₀ • ![1, -2, 4]) +
      c 2 • (T.deltaExp (fun _ ↦ -3) t t₀ • ![1, -3, 9]) := by
  obtain ⟨c, hc⟩ := eq_sum_eigen (isMRegressive_ex534_iv h₁ h₂) (l := ![2, -2, -3])
    (ξ := ![![1, 2, 4], ![1, -2, 4], ![1, -3, 9]])
    (fun k ↦ by fin_cases k <;> ext i <;> fin_cases i <;>
      simp [matEx534_iv, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num)
    (by simp [Matrix.det_fin_three]; norm_num) ht₀ hx
  exact ⟨c, fun t ht ↦ by rw [hc t ht, Fin.sum_univ_three]; rfl⟩

/-! ### Example 5.33 -/

/-- The coefficient matrix of (5.13), reconstructed (the display is lost in our copy): it has
eigenvalues `±2i` and eigenvector `(1, -3 + 2i)` for `2i`, as in the text. -/
def matEx533 : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; -13, -3]

theorem isMRegressive_ex533 : IsMRegressive T (fun _ ↦ matEx533) := by
  refine ⟨isRdContinuous_const T _, fun t _ ↦ ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp only [matEx533, Matrix.det_fin_two]
  simp
  nlinarith [sq_nonneg (T.μ t)]

theorem isMRegressive_ex533_complex :
    IsMRegressive T (fun _ ↦ matEx533.map ((↑) : ℝ → ℂ)) := by
  refine isMRegressive_of_det (l := ![2 * Complex.I, -2 * Complex.I]) (fun c ↦ ?_)
    fun k t _ ↦ ?_
  · simp [matEx533, Matrix.det_fin_two, Fin.prod_univ_two]; ring_nf; rw [Complex.I_sq]; ring
  · fin_cases k
    · simpa using one_add_mu_mul_I_ne_zero (T := T) 2 t
    · simpa using one_add_mu_mul_I_ne_zero (T := T) (-2) t

/-- The complex solution `e_{2i}(t, t₀) (1, -3 + 2i)` of (5.13) (Theorem 5.30). -/
theorem isVSolution_ex533_complex {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsVSolution T (fun _ ↦ matEx533.map ((↑) : ℝ → ℂ)) 0
      (fun t ↦ T.deltaExp (fun _ ↦ 2 * Complex.I) t t₀ • ![1, -3 + 2 * Complex.I]) :=
  eigen_isVSolution isMRegressive_ex533_complex (by simp [funext_iff, Fin.forall_fin_two])
    (by
      ext i; fin_cases i <;> simp [matEx533, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring_nf; simp [Complex.I_sq]; ring) ht₀

/-- **Example 5.33.** With `cos₂ = Re e_{2i}(·, t₀)` and `sin₂ = Im e_{2i}(·, t₀)`, every real
solution of (5.13) is
`c₁ (cos₂, -3 cos₂ - 2 sin₂) + c₂ (sin₂, 2 cos₂ - 3 sin₂)`. -/
theorem ex533 {t₀ : ℝ} (ht₀ : t₀ ∈ T) {x : ℝ → Fin 2 → ℝ}
    (hx : IsVSolution T (fun _ ↦ matEx533) 0 x) :
    ∃ c : Fin 2 → ℝ, ∀ t ∈ T, x t =
      c 0 • ![(T.deltaExp (fun _ ↦ 2 * Complex.I) t t₀).re,
        -3 * (T.deltaExp (fun _ ↦ 2 * Complex.I) t t₀).re -
          2 * (T.deltaExp (fun _ ↦ 2 * Complex.I) t t₀).im] +
      c 1 • ![(T.deltaExp (fun _ ↦ 2 * Complex.I) t t₀).im,
        2 * (T.deltaExp (fun _ ↦ 2 * Complex.I) t t₀).re -
          3 * (T.deltaExp (fun _ ↦ 2 * Complex.I) t t₀).im] := by
  have hz := isVSolution_ex533_complex (T := T) ht₀
  have hu := IsVSolution.re (A := fun _ ↦ matEx533) hz
  have hv := IsVSolution.im (A := fun _ ↦ matEx533) hz
  obtain ⟨c, hc⟩ := eq_sum_of_isVSolution isMRegressive_ex533
    (Y := ![_, _]) (fun k ↦ by fin_cases k; exacts [hu, hv]) ht₀
    (by simp [Matrix.det_fin_two]) hx
  refine ⟨c, fun t ht ↦ ?_⟩
  rw [hc t ht, Fin.sum_univ_two]
  ext i
  fin_cases i <;> simp
  ring

/-! ### Example 5.36 -/

/-- The coefficient matrix of (5.16), reconstructed (the display is lost in our copy): it has the
double eigenvalue `3` and `A - 3I = (-1, 1; -1, 1)`, as in the text. -/
def matEx536 : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; -1, 4]

theorem isRegressive_const_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    T.IsRegressive (fun _ ↦ (a : ℂ)) :=
  (isRegressive_const_iff T _).mpr fun t _ ↦ by
    rw [Complex.real_smul]; exact one_add_mu_mul_ne_zero_of_nonneg ha t

theorem isMRegressive_ex536 : IsMRegressive T (fun _ ↦ matEx536) := by
  refine isMRegressive_of_det (l := ![3, 3]) (fun c ↦ ?_) fun k t _ ↦ ?_
  · simp [matEx536, Matrix.det_fin_two, Fin.prod_univ_two]; ring
  · fin_cases k <;>
      simpa using one_add_mu_mul_ne_zero_of_nonneg (T := T) (by norm_num : (0 : ℝ) ≤ 3) t

/-- **Example 5.36.** On every time scale,
`e_A(t, t₀) = e_3(t, t₀) (I + f(t, t₀) (A - 3I))` with `f(t, t₀) = ∫_{t₀}^t Δs / (1 + 3μ(s))`. -/
theorem ex536 {t₀ : ℝ} (ht₀ : t₀ ∈ T) : ∀ t ∈ T, mExp T (fun _ ↦ matEx536) t t₀ =
    T.deltaExp (fun _ ↦ 3) t t₀ • (1 + putzerF T 3 t₀ t • !![-1, 1; -1, 1]) := by
  have h₃ : T.IsRegressive (fun _ ↦ (3 : ℂ)) := by
    simpa using isRegressive_const_of_nonneg (T := T) (by norm_num : (0 : ℝ) ≤ 3)
  intro t ht
  rw [mExp_of_double isMRegressive_ex536 (l := 3) ?_ h₃ ht₀ t ht]
  · congr 3
    ext i j; fin_cases i <;> fin_cases j <;> simp [matEx536] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matEx536, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **Example 5.36** on `ℝ`: `f(t, t₀) = t - t₀`. -/
theorem putzerF_reals (l : ℂ) (t₀ t : ℝ) : putzerF reals l t₀ t = t - t₀ := by
  rw [putzerF, reals.deltaIntegral_congr_on (g := fun _ ↦ (1 : ℂ)) (fun s _ ↦ by simp [mu_reals]),
    reals.deltaIntegral_const (mem_reals _) (mem_reals _), Complex.real_smul, mul_one]
  push_cast; ring

/-- **Example 5.36** on `ℤ`: `f(t, t₀) = (t - t₀) / 4`. -/
theorem putzerF_integers (m k : ℤ) : putzerF integers 3 m k = ((k : ℂ) - m) / 4 := by
  rw [putzerF, integers.deltaIntegral_congr_on (g := fun _ ↦ (4 : ℂ)⁻¹) (fun s hs ↦ by
      obtain ⟨j, rfl⟩ := hs
      rw [mu_integers]; norm_num),
    integers.deltaIntegral_const (intCast_mem_integers _) (intCast_mem_integers _),
    Complex.real_smul]
  push_cast; ring

/-! ### Exercise 5.37 -/

/-- Exercise 5.37, first matrix. -/
def matEx537_i : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -2, 3]
/-- Exercise 5.37, second matrix. -/
def matEx537_ii : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; -1, 3]
/-- Exercise 5.37, third matrix. -/
def matEx537_iii : Matrix (Fin 2) (Fin 2) ℂ := !![6, -2; -2, 9]

/-- **Exercise 5.37 (i).** `A = (0, 1; -2, 3)` has eigenvalues `1, 2`:
`e_A = e_1 I + (e_2 - e_1) (A - I)` on every time scale. -/
theorem ex537_i {t₀ : ℝ} (ht₀ : t₀ ∈ T) : ∀ t ∈ T, mExp T (fun _ ↦ matEx537_i) t t₀ =
    T.deltaExp (fun _ ↦ 1) t t₀ • 1 +
      (T.deltaExp (fun _ ↦ 2) t t₀ - T.deltaExp (fun _ ↦ 1) t t₀) • (matEx537_i - 1) := by
  have h₁ : T.IsRegressive (fun _ ↦ (1 : ℂ)) := by
    simpa using isRegressive_const_of_nonneg (T := T) (by norm_num : (0 : ℝ) ≤ 1)
  have h₂ : T.IsRegressive (fun _ ↦ (2 : ℂ)) := by
    simpa using isRegressive_const_of_nonneg (T := T) (by norm_num : (0 : ℝ) ≤ 2)
  have hA : IsMRegressive T (fun _ ↦ matEx537_i) := by
    refine isMRegressive_of_det (l := ![1, 2]) (fun c ↦ ?_) fun k t ht ↦ ?_
    · simp [matEx537_i, Matrix.det_fin_two, Fin.prod_univ_two]; ring
    · fin_cases k
      · simpa [Complex.real_smul] using h₁.regressive t ht
      · simpa [Complex.real_smul] using h₂.regressive t ht
  intro t ht
  rw [mExp_of_distinct hA (l₁ := 1) (l₂ := 2) (by norm_num) ?_ h₁ h₂ ht₀ t ht]
  · norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matEx537_i, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **Exercise 5.37 (ii).** `A = (1, 1; -1, 3)` has the double eigenvalue `2`:
`e_A = e_2 (I + f (A - 2I))` with `f(t) = ∫_{t₀}^t Δs / (1 + 2μ(s))`. -/
theorem ex537_ii {t₀ : ℝ} (ht₀ : t₀ ∈ T) : ∀ t ∈ T, mExp T (fun _ ↦ matEx537_ii) t t₀ =
    T.deltaExp (fun _ ↦ 2) t t₀ • (1 + putzerF T 2 t₀ t • (matEx537_ii - (2 : ℂ) • 1)) := by
  have h₂ : T.IsRegressive (fun _ ↦ (2 : ℂ)) := by
    simpa using isRegressive_const_of_nonneg (T := T) (by norm_num : (0 : ℝ) ≤ 2)
  have hA : IsMRegressive T (fun _ ↦ matEx537_ii) := by
    refine isMRegressive_of_det (l := ![2, 2]) (fun c ↦ ?_) fun k t ht ↦ ?_
    · simp [matEx537_ii, Matrix.det_fin_two, Fin.prod_univ_two]; ring
    · fin_cases k <;> simpa [Complex.real_smul] using h₂.regressive t ht
  intro t ht
  rw [mExp_of_double hA (l := 2) ?_ h₂ ht₀ t ht]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matEx537_ii, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **Exercise 5.37 (iii).** `A = (6, -2; -2, 9)` has eigenvalues `5, 10`:
`e_A = e_5 I + (e_{10} - e_5) / 5 (A - 5I)` on every time scale. -/
theorem ex537_iii {t₀ : ℝ} (ht₀ : t₀ ∈ T) : ∀ t ∈ T, mExp T (fun _ ↦ matEx537_iii) t t₀ =
    T.deltaExp (fun _ ↦ 5) t t₀ • 1 +
      ((T.deltaExp (fun _ ↦ 10) t t₀ - T.deltaExp (fun _ ↦ 5) t t₀) / 5) •
        (matEx537_iii - (5 : ℂ) • 1) := by
  have h₁ : T.IsRegressive (fun _ ↦ (5 : ℂ)) := by
    simpa using isRegressive_const_of_nonneg (T := T) (by norm_num : (0 : ℝ) ≤ 5)
  have h₂ : T.IsRegressive (fun _ ↦ (10 : ℂ)) := by
    simpa using isRegressive_const_of_nonneg (T := T) (by norm_num : (0 : ℝ) ≤ 10)
  have hA : IsMRegressive T (fun _ ↦ matEx537_iii) := by
    refine isMRegressive_of_det (l := ![5, 10]) (fun c ↦ ?_) fun k t ht ↦ ?_
    · simp [matEx537_iii, Matrix.det_fin_two, Fin.prod_univ_two]; ring
    · fin_cases k
      · simpa [Complex.real_smul] using h₁.regressive t ht
      · simpa [Complex.real_smul] using h₂.regressive t ht
  intro t ht
  rw [mExp_of_distinct hA (l₁ := 5) (l₂ := 10) (by norm_num) ?_ h₁ h₂ ht₀ t ht,
    show (10 : ℂ) - 5 = 5 by norm_num]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [matEx537_iii, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-! ### Examples 5.36 and 5.37 on `ℝ` and `ℤ` -/

/-- On `ℤ`, `f(t, t₀) = (t - t₀) / (1 + λ)`. -/
theorem putzerF_integers_eq (l : ℂ) (m k : ℤ) :
    putzerF integers l m k = ((k : ℂ) - m) / (1 + l) := by
  rw [putzerF, integers.deltaIntegral_congr_on (g := fun _ ↦ (1 + l)⁻¹) (fun s hs ↦ by
      obtain ⟨j, rfl⟩ := hs
      rw [mu_integers]; simp),
    integers.deltaIntegral_const (intCast_mem_integers _) (intCast_mem_integers _),
    Complex.real_smul]
  push_cast; ring

/-- **Example 5.36** on `ℝ`. -/
theorem ex536_reals (t₀ t : ℝ) : mExp reals (fun _ ↦ matEx536) t t₀ =
    Complex.exp (3 * ((t - t₀ : ℝ) : ℂ)) • (1 + ((t : ℂ) - t₀) • !![-1, 1; -1, 1]) := by
  rw [ex536 (mem_reals _) t (mem_reals _), reals_deltaExp_const, putzerF_reals]

/-- **Example 5.36** on `ℤ`. -/
theorem ex536_integers (m k : ℤ) : mExp integers (fun _ ↦ matEx536) k m =
    (4 : ℂ) ^ (k - m) • (1 + (((k : ℂ) - m) / 4) • !![-1, 1; -1, 1]) := by
  rw [ex536 (intCast_mem_integers _) _ (intCast_mem_integers _),
    integers_deltaExp_const_zpow (by norm_num), putzerF_integers]
  norm_num

/-- **Exercise 5.37** (i) on `ℝ`. -/
theorem ex537_i_reals (t₀ t : ℝ) : mExp reals (fun _ ↦ matEx537_i) t t₀ =
    Complex.exp ((t - t₀ : ℝ) : ℂ) • 1 + (Complex.exp (2 * ((t - t₀ : ℝ) : ℂ)) -
      Complex.exp ((t - t₀ : ℝ) : ℂ)) • (matEx537_i - 1) := by
  rw [ex537_i (mem_reals _) t (mem_reals _), reals_deltaExp_const, reals_deltaExp_const, one_mul]

/-- **Exercise 5.37** (i) on `ℤ`. -/
theorem ex537_i_integers (m k : ℤ) : mExp integers (fun _ ↦ matEx537_i) k m =
    (2 : ℂ) ^ (k - m) • 1 + ((3 : ℂ) ^ (k - m) - 2 ^ (k - m)) • (matEx537_i - 1) := by
  rw [ex537_i (intCast_mem_integers _) _ (intCast_mem_integers _),
    integers_deltaExp_const_zpow (by norm_num), integers_deltaExp_const_zpow (by norm_num)]
  norm_num

/-- **Exercise 5.37** (ii) on `ℝ`. -/
theorem ex537_ii_reals (t₀ t : ℝ) : mExp reals (fun _ ↦ matEx537_ii) t t₀ =
    Complex.exp (2 * ((t - t₀ : ℝ) : ℂ)) •
      (1 + ((t : ℂ) - t₀) • (matEx537_ii - (2 : ℂ) • 1)) := by
  rw [ex537_ii (mem_reals _) t (mem_reals _), reals_deltaExp_const, putzerF_reals]

/-- **Exercise 5.37** (ii) on `ℤ`. -/
theorem ex537_ii_integers (m k : ℤ) : mExp integers (fun _ ↦ matEx537_ii) k m =
    (3 : ℂ) ^ (k - m) • (1 + (((k : ℂ) - m) / 3) • (matEx537_ii - (2 : ℂ) • 1)) := by
  rw [ex537_ii (intCast_mem_integers _) _ (intCast_mem_integers _),
    integers_deltaExp_const_zpow (by norm_num), putzerF_integers_eq]
  norm_num

/-- **Exercise 5.37** (iii) on `ℝ`. -/
theorem ex537_iii_reals (t₀ t : ℝ) : mExp reals (fun _ ↦ matEx537_iii) t t₀ =
    Complex.exp (5 * ((t - t₀ : ℝ) : ℂ)) • 1 + ((Complex.exp (10 * ((t - t₀ : ℝ) : ℂ)) -
      Complex.exp (5 * ((t - t₀ : ℝ) : ℂ))) / 5) • (matEx537_iii - (5 : ℂ) • 1) := by
  rw [ex537_iii (mem_reals _) t (mem_reals _), reals_deltaExp_const, reals_deltaExp_const]

/-- **Exercise 5.37** (iii) on `ℤ`. -/
theorem ex537_iii_integers (m k : ℤ) : mExp integers (fun _ ↦ matEx537_iii) k m =
    (6 : ℂ) ^ (k - m) • 1 + (((11 : ℂ) ^ (k - m) - 6 ^ (k - m)) / 5) •
      (matEx537_iii - (5 : ℂ) • 1) := by
  rw [ex537_iii (intCast_mem_integers _) _ (intCast_mem_integers _),
    integers_deltaExp_const_zpow (by norm_num), integers_deltaExp_const_zpow (by norm_num)]
  norm_num

end TimeScale.Systems
