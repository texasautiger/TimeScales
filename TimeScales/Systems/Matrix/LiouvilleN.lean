/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Matrix.Liouville
public import TimeScales.Systems.Higher.Wronskian

/-!
# Liouville's formula for `n × n` matrices (Bohner & Peterson, Exercise 5.29)

For a regressive `A : T → 𝕂^{n×n}` and a solution `X` of `X^Δ = A(t) X`,
`(det X)^Δ = p det X` with
`p(t) = ∑_k det M_k(t)`, where `M_k` has rows `i < k` from `I + μ(t) A(t)`, row `k` from `A(t)`,
and rows `i > k` from `I`. Then `1 + μ p = det(I + μ A)`, so `p = tr A` where `μ = 0` and
`p = (det(I + μ A) - 1) / μ` where `μ > 0`; and `det X(t) = e_p(t, t₀) det X(t₀)`.
For `n = 2`, `p = tr A + μ det A` (Theorem 5.28).

## Main statements

* `TimeScale.Systems.one_add_smul_liouvilleCoeff`: `1 + c ∑_k det M_k = det(I + c B)`.
* `TimeScale.Systems.liouvilleCoeff_of_mu_eq_zero`: `p = tr A` where `μ = 0`.
* `TimeScale.Systems.hasDeltaDerivAt_det_of_isMSolution`: `(det X)^Δ = p det X`.
* `TimeScale.Systems.liouville_n` (any `RCLike` field, `TimeScale.Systems.sExp`) and `TimeScale.Systems.liouville_n_complex`
  (`TimeScale.deltaExp`).
* `TimeScale.Systems.liouvilleCoeff_fin_two`: for `n = 2`, `p = tr A + μ det A`.
-/

@[expose] public section
open Set Filter Topology Matrix

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {m : ℕ}

/-- `M_k`: rows `i < k` from `I + c B`, row `k` from `B`, rows `i > k` from `I`. -/
def liouvilleMat (B : Matrix (Fin m) (Fin m) 𝕂) (c : 𝕂) (k : ℕ) : Matrix (Fin m) (Fin m) 𝕂 :=
  Matrix.of fun i j ↦ if (i : ℕ) < k then (1 + c • B) i j else if (i : ℕ) = k then B i j
    else (1 : Matrix (Fin m) (Fin m) 𝕂) i j

/-- `N_k`: rows `i < k` from `I + c B`, the other rows from `I`. -/
def liouvilleAux (B : Matrix (Fin m) (Fin m) 𝕂) (c : 𝕂) (k : ℕ) : Matrix (Fin m) (Fin m) 𝕂 :=
  Matrix.of fun i j ↦ if (i : ℕ) < k then (1 + c • B) i j
    else (1 : Matrix (Fin m) (Fin m) 𝕂) i j

/-- The coefficient `p = ∑_{k<m} det M_k` of Liouville's formula. -/
def liouvilleSum (B : Matrix (Fin m) (Fin m) 𝕂) (c : 𝕂) : 𝕂 :=
  ∑ k ∈ Finset.range m, (liouvilleMat B c k).det

theorem det_liouvilleAux_succ (B : Matrix (Fin m) (Fin m) 𝕂) (c : 𝕂) {k : ℕ} (hk : k < m) :
    (liouvilleAux B c (k + 1)).det =
      (liouvilleAux B c k).det + c * (liouvilleMat B c k).det := by
  set kk : Fin m := ⟨k, hk⟩
  have h1 : liouvilleAux B c (k + 1) =
      (liouvilleAux B c k).updateRow kk ((1 : Matrix (Fin m) (Fin m) 𝕂) kk + c • B kk) := by
    ext i j
    by_cases hi : i = kk
    · subst hi
      simp [liouvilleAux, kk]
    · have : (i : ℕ) ≠ k := fun e ↦ hi (Fin.ext e)
      simp only [liouvilleAux, Matrix.of_apply, Matrix.updateRow_ne hi]
      by_cases hlt : (i : ℕ) < k
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · simp [hlt, show ¬(i : ℕ) < k + 1 by omega]
  have h2 : (liouvilleAux B c k).updateRow kk ((1 : Matrix (Fin m) (Fin m) 𝕂) kk) =
      liouvilleAux B c k := by
    ext i j
    by_cases hi : i = kk
    · subst hi
      simp [liouvilleAux, kk]
    · simp [Matrix.updateRow_ne hi]
  have h3 : (liouvilleAux B c k).updateRow kk (B kk) = liouvilleMat B c k := by
    ext i j
    by_cases hi : i = kk
    · subst hi
      simp [liouvilleMat, kk]
    · have : (i : ℕ) ≠ k := fun e ↦ hi (Fin.ext e)
      simp [Matrix.updateRow_ne hi, liouvilleAux, liouvilleMat, this]
  rw [h1, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, h2, h3]

/-- `1 + c ∑_k det M_k = det(I + c B)`. -/
theorem one_add_smul_liouvilleCoeff (B : Matrix (Fin m) (Fin m) 𝕂) (c : 𝕂) :
    1 + c * liouvilleSum B c = (1 + c • B).det := by
  have h0 : liouvilleAux B c 0 = 1 := by ext i j; simp [liouvilleAux]
  have hm : liouvilleAux B c m = 1 + c • B := by ext i j; simp [liouvilleAux]
  have := Finset.sum_range_sub (fun k ↦ (liouvilleAux B c k).det) m
  rw [hm, h0, Matrix.det_one] at this
  have hs : ∑ k ∈ Finset.range m, ((liouvilleAux B c (k + 1)).det - (liouvilleAux B c k).det) =
      c * liouvilleSum B c := by
    rw [liouvilleSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [det_liouvilleAux_succ B c (Finset.mem_range.mp hk)]
    ring
  linear_combination this - hs

/-- With `c = 0`, `∑_k det M_k = tr B`. -/
theorem liouvilleSum_zero (B : Matrix (Fin m) (Fin m) 𝕂) : liouvilleSum B 0 = B.trace := by
  rw [liouvilleSum, Matrix.trace, ← Fin.sum_univ_eq_sum_range (fun k ↦ (liouvilleMat B 0 k).det)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have : liouvilleMat B 0 k = (1 : Matrix (Fin m) (Fin m) 𝕂).updateRow k (B k) := by
    ext i j
    by_cases hi : i = k
    · subst hi; simp [liouvilleMat]
    · have : (i : ℕ) ≠ k := fun e ↦ hi (Fin.ext e)
      simp [liouvilleMat, Matrix.updateRow_ne hi, this]
  have hrow : B k = ∑ l, B k l • (1 : Matrix (Fin m) (Fin m) 𝕂) l := by
    funext j
    simp [Finset.sum_apply, Matrix.one_apply]
  rw [this, hrow, Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one, Matrix.diag]

/-- For `2 × 2` matrices, `∑_k det M_k = tr B + c det B`. -/
theorem liouvilleSum_fin_two (B : Matrix (Fin 2) (Fin 2) 𝕂) (c : 𝕂) :
    liouvilleSum B c = B.trace + c * B.det := by
  simp [liouvilleSum, liouvilleMat, Finset.sum_range_succ, Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

variable {T : TimeScale}

/-- The coefficient `p(t)` of Liouville's formula for `X^Δ = A(t) X`. -/
noncomputable def liouvilleCoeff (T : TimeScale) (A : ℝ → Matrix (Fin m) (Fin m) 𝕂) (t : ℝ) : 𝕂 :=
  liouvilleSum (A t) (T.μ t : 𝕂)

/-- `p = tr A` where `μ = 0`. -/
theorem liouvilleCoeff_of_mu_eq_zero (A : ℝ → Matrix (Fin m) (Fin m) 𝕂) {t : ℝ}
    (h : T.μ t = 0) : liouvilleCoeff T A t = (A t).trace := by
  rw [liouvilleCoeff, h, RCLike.ofReal_zero, liouvilleSum_zero]

/-- `p = (det(I + μ A) - 1) / μ` where `μ > 0`. -/
theorem liouvilleCoeff_of_mu_ne_zero (A : ℝ → Matrix (Fin m) (Fin m) 𝕂) {t : ℝ}
    (h : T.μ t ≠ 0) :
    liouvilleCoeff T A t = ((1 + (T.μ t : 𝕂) • A t).det - 1) / (T.μ t : 𝕂) := by
  have h' : (T.μ t : 𝕂) ≠ 0 := RCLike.ofReal_ne_zero.mpr h
  rw [← one_add_smul_liouvilleCoeff, liouvilleCoeff]
  field_simp
  ring

/-- `(det X)^Δ = p det X` for a solution of `X^Δ = A(t) X`. -/
theorem hasDeltaDerivAt_det_of_isMSolution {A : ℝ → Matrix (Fin m) (Fin m) 𝕂}
    {X : ℝ → Matrix (Fin m) (Fin m) 𝕂} (hX : IsMSolution T A X) {t : ℝ} (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (fun s ↦ (X s).det) (liouvilleCoeff T A t * (X t).det) t := by
  have htT := T.kappa_subset ht
  have hd := hX t ht
  have hσ : X (T.σ t) = (1 + (T.μ t : 𝕂) • A t) * X t := by
    rw [hd.sigma htT, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, real_smul_eq]
  have key : ∀ k : Fin m,
      detRowMat T X (A t * X t) t k = liouvilleMat (A t) (T.μ t : 𝕂) k * X t := by
    intro k
    ext i j
    simp only [detRowMat, liouvilleMat, Matrix.of_apply, Matrix.mul_apply, Fin.lt_def]
    by_cases h1 : (i : ℕ) < k
    · simp only [h1, ↓reduceIte, hσ, Matrix.mul_apply]
    · by_cases h2 : i = k
      · subst h2
        simp
      · have h2' : (i : ℕ) ≠ k := fun e ↦ h2 (Fin.ext e)
        simp only [h1, h2, h2', ↓reduceIte, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ]
  have h := hasDeltaDerivAt_det hd htT
  convert h using 1
  simp only [key, Matrix.det_mul, ← Finset.sum_mul, liouvilleCoeff, liouvilleSum]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (liouvilleMat (A t) (T.μ t : 𝕂) k).det)]

/-- `p` is regressive when `A` is. -/
theorem IsMRegressive.liouvilleCoeff {A : ℝ → Matrix (Fin m) (Fin m) 𝕂}
    (hA : IsMRegressive T A) : T.IsRegressive (liouvilleCoeff T A) where
  rdContinuous := by
    have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → 𝕂), (∀ k ∈ s, T.IsRdContinuous (f k)) →
        T.IsRdContinuous (fun t ↦ ∑ k ∈ s, f k t) := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simpa using isRdContinuous_const T (0 : 𝕂)
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
    unfold TimeScale.Systems.liouvilleCoeff liouvilleSum
    refine hsum _ _ fun k _ ↦ ?_
    have hM : T.IsRdContinuous fun s ↦ liouvilleMat (A s) (T.μ s : 𝕂) k := by
      rw [isRdContinuous_matrix_iff]
      intro i j
      have hA' := isRdContinuous_matrix_iff.mp hA.rdContinuous i j
      have hμ : T.IsRdContinuous fun s ↦ (T.μ s : 𝕂) :=
        T.isRdContinuous_mu.comp_continuous RCLike.continuous_ofReal
      by_cases h1 : (i : ℕ) < k
      · simp only [liouvilleMat, Matrix.of_apply, h1, ↓reduceIte, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        exact (isRdContinuous_const T _).add (hμ.mul hA')
      · by_cases h2 : (i : ℕ) = k
        · have e : (fun s ↦ liouvilleMat (A s) (T.μ s : 𝕂) k i j) = fun s ↦ A s i j := by
            funext s
            simp only [liouvilleMat, Matrix.of_apply, h1, ↓reduceIte]
            simp only [h2, ↓reduceIte]
          rw [e]
          exact hA'
        · simp only [liouvilleMat, Matrix.of_apply, h1, h2, ↓reduceIte]
          exact isRdContinuous_const T _
    exact hM.comp_continuous (continuous_id.matrix_det)
  regressive t ht := by
    rw [RCLike.real_smul_eq_coe_mul, TimeScale.Systems.liouvilleCoeff, one_add_smul_liouvilleCoeff,
      ← real_smul_eq]
    have := hA.isUnit t ht
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at this
    exact this

/-- **Exercise 5.29 (Liouville's formula, `n × n`).** For a regressive `A` and a solution `X` of
`X^Δ = A(t) X`, `det X(t) = e_p(t, t₀) det X(t₀)`, where `p = tr A` at right-dense points and
`p = (det(I + μ A) - 1) / μ` at right-scattered points. -/
theorem liouville_n {A : ℝ → Matrix (Fin m) (Fin m) 𝕂} (hA : IsMRegressive T A)
    {X : ℝ → Matrix (Fin m) (Fin m) 𝕂} (hX : IsMSolution T A X) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ∀ t ∈ T, (X t).det = sExp T (liouvilleCoeff T A) t t₀ * (X t₀).det :=
  eq_sExp_mul hA.liouvilleCoeff (fun _ hs ↦ hasDeltaDerivAt_det_of_isMSolution hX hs) ht₀

/-- **Exercise 5.29** for complex matrices, with the exponential `e_p(t, t₀)` of Chapter 2. -/
theorem liouville_n_complex {A : ℝ → Matrix (Fin m) (Fin m) ℂ} (hA : IsMRegressive T A)
    {X : ℝ → Matrix (Fin m) (Fin m) ℂ} (hX : IsMSolution T A X) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ∀ t ∈ T, (X t).det = T.deltaExp (liouvilleCoeff T A) t t₀ * (X t₀).det := by
  intro t ht
  rw [T.eq_mul_deltaExp_of_hasDeltaDerivAt hA.liouvilleCoeff
    (fun s hs ↦ hasDeltaDerivAt_det_of_isMSolution hX hs) ht ht₀, mul_comm]

/-- For `n = 2`, the coefficient is Theorem 5.28's `tr A + μ det A`. -/
theorem liouvilleCoeff_fin_two (A : ℝ → Matrix (Fin 2) (Fin 2) 𝕂) (t : ℝ) :
    liouvilleCoeff T A t = (A t).trace + (T.μ t : 𝕂) * (A t).det :=
  liouvilleSum_fin_two _ _

end TimeScale.Systems
