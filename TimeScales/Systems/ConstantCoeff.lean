/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Matrix.Liouville

/-!
# Constant coefficients (Bohner & Peterson, §5.2)

We study `x^Δ = A x` (5.11) with a constant regressive matrix `A`.

## Main statements

* `TimeScale.Systems.eigen_isVSolution` (Theorem 5.30): if `(λ₀, ξ)` is an eigenpair of `A`, then
  `x(t) = e_{λ₀}(t, t₀) ξ` solves (5.11).
* `TimeScale.Systems.IsVSolution.re`, `TimeScale.Systems.IsVSolution.im` (Theorem 5.32): real and imaginary parts of
  complex solutions of real systems are solutions.
* `TimeScale.Systems.putzer` (Theorem 5.35, the Putzer algorithm):
  `e_A(t, t₀) = ∑_{i=0}^{n-1} r_{i+1}(t) P_i`.
* `TimeScale.Systems.exists_putzer_r`: the initial value problem (5.15) for `r` has a solution.

## Implementation notes

In the Putzer algorithm the eigenvalues `λ₁, …, λₙ` (with multiplicity) are given as
`l : Fin n → ℂ` with `charpoly A = ∏ (X - λᵢ)`, and the `P`-matrices are indexed from `0`:
`P₀ = I`, `P_{k+1} = (A - λ_{k+1} I) P_k` (`TimeScale.Systems.putzerP`, with the eigenvalues indexed from
`0`). The numerical Examples 5.31, 5.33, 5.36 and Exercises 5.34, 5.37 are in
`TimeScale.Systems/ConstantCoeffExamples.lean`.
-/

@[expose] public section
open Set Filter Topology Matrix Polynomial

namespace TimeScale.Systems

open TimeScale

variable {T : TimeScale} {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Eigenpairs -/

/-- An eigenvalue of a regressive constant matrix is regressive. -/
theorem isRegressive_of_eigen {A : Matrix n n ℂ} (hA : IsMRegressive T (fun _ ↦ A)) {l : ℂ}
    {ξ : n → ℂ} (hξ : ξ ≠ 0) (heig : A *ᵥ ξ = l • ξ) : T.IsRegressive (fun _ ↦ l) where
  rdContinuous := isRdContinuous_const T l
  regressive t ht := by
    have hl : Module.End.HasEigenvalue (Matrix.toLin' A) l :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact heig), hξ⟩
    have := (isUnit_one_add_smul_iff _ _).mp (hA.2 t ht) l hl
    rw [RCLike.real_smul_eq_coe_mul]; exact this

/-- **Theorem 5.30.** If `(λ₀, ξ)` is an eigenpair of the constant regressive matrix `A`, then
`x(t) = e_{λ₀}(t, t₀) ξ` solves `x^Δ = A x`. -/
theorem eigen_isVSolution {A : Matrix n n ℂ} (hA : IsMRegressive T (fun _ ↦ A)) {l : ℂ}
    {ξ : n → ℂ} (hξ : ξ ≠ 0) (heig : A *ᵥ ξ = l • ξ) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsVSolution T (fun _ ↦ A) 0 (fun t ↦ T.deltaExp (fun _ ↦ l) t t₀ • ξ) := by
  have hl := isRegressive_of_eigen hA hξ heig
  intro t ht
  rw [hasDeltaDerivAt_pi]
  intro i
  have h := (T.hasDeltaDerivAt_deltaExp hl ht₀ (T.kappa_subset ht)).mul
    (hasDeltaDerivAt_const T (ξ i) t) (T.kappa_subset ht)
  convert h using 1
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, mul_zero, Matrix.mulVec_smul, heig,
    Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Real and imaginary parts -/

/-- **Theorem 5.32.** If `x = u + i v` is a complex solution of `x^Δ = A(t) x` with `A` real,
then `u` solves `x^Δ = A(t) x`. -/
theorem IsVSolution.re {A : ℝ → Matrix n n ℝ} {x : ℝ → n → ℂ}
    (hx : IsVSolution T (fun t ↦ (A t).map (↑)) 0 x) :
    IsVSolution T A 0 (fun t i ↦ (x t i).re) := by
  intro t ht
  rw [hasDeltaDerivAt_pi]
  intro i
  have h := ((hasDeltaDerivAt_pi.mp (hx t ht)) i).clm_comp Complex.reCLM
  convert h using 1 <;> simp [Matrix.mulVec, dotProduct]

/-- **Theorem 5.32.** If `x = u + i v` is a complex solution of `x^Δ = A(t) x` with `A` real,
then `v` solves `x^Δ = A(t) x`. -/
theorem IsVSolution.im {A : ℝ → Matrix n n ℝ} {x : ℝ → n → ℂ}
    (hx : IsVSolution T (fun t ↦ (A t).map (↑)) 0 x) :
    IsVSolution T A 0 (fun t i ↦ (x t i).im) := by
  intro t ht
  rw [hasDeltaDerivAt_pi]
  intro i
  have h := ((hasDeltaDerivAt_pi.mp (hx t ht)) i).clm_comp Complex.imCLM
  convert h using 1 <;> simp [Matrix.mulVec, dotProduct]

/-! ### The Putzer algorithm -/

section Putzer

variable {N : ℕ}

/-- The eigenvalues extended by `0` to all of `ℕ`. -/
def extendFin (l : Fin N → ℂ) (k : ℕ) : ℂ := if h : k < N then l ⟨k, h⟩ else 0

/-- The `P`-matrices of Theorem 5.35: `P₀ = I`, `P_{k+1} = (A - λ_{k+1} I) P_k`. -/
def putzerP (A : Matrix (Fin N) (Fin N) ℂ) (l : Fin N → ℂ) : ℕ → Matrix (Fin N) (Fin N) ℂ
  | 0 => 1
  | k + 1 => (A - extendFin l k • 1) * putzerP A l k

/-- The coefficient matrix of (5.15): `λᵢ` on the diagonal, `1` below it. -/
def putzerB (l : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j ↦ if i = j then l i else if (i : ℕ) = j + 1 then 1 else 0

/-- The initial value `(1, 0, …, 0)` of (5.15). -/
def putzerE (N : ℕ) : Fin N → ℂ := fun i ↦ if (i : ℕ) = 0 then 1 else 0

theorem putzerP_eq_aeval (A : Matrix (Fin N) (Fin N) ℂ) (l : Fin N → ℂ) (k : ℕ) :
    putzerP A l k = aeval A (∏ j ∈ Finset.range k, (X - C (extendFin l j))) := by
  induction k with
  | zero => simp [putzerP]
  | succ k ih =>
    rw [putzerP, ih, Finset.prod_range_succ, mul_comm, map_mul]
    congr 1
    simp [Algebra.algebraMap_eq_smul_one]

/-- By the Cayley–Hamilton theorem, `P_n = 0`. -/
theorem putzerP_N (A : Matrix (Fin N) (Fin N) ℂ) (l : Fin N → ℂ)
    (hl : A.charpoly = ∏ i, (X - C (l i))) : putzerP A l N = 0 := by
  rw [putzerP_eq_aeval]
  have : ∏ j ∈ Finset.range N, (X - C (extendFin l j)) = ∏ i, (X - C (l i)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    simp [extendFin]
  rw [this, ← hl, Matrix.aeval_self_charpoly]

/-- `A P_k = P_{k+1} + λ_{k+1} P_k`. -/
theorem mul_putzerP (A : Matrix (Fin N) (Fin N) ℂ) (l : Fin N → ℂ) (k : ℕ) :
    A * putzerP A l k = putzerP A l (k + 1) + extendFin l k • putzerP A l k := by
  rw [putzerP, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  abel

/-- `(B r)_i = λᵢ rᵢ + r_{i-1}` (with `r_{-1} = 0`). -/
theorem putzerB_mulVec (l : Fin N → ℂ) (r : Fin N → ℂ) (i : Fin N) :
    (putzerB l *ᵥ r) i =
      l i * r i + if h : 0 < (i : ℕ) then r ⟨i - 1, by omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, putzerB]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [if_pos rfl]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (⟨i - 1, by omega⟩ : Fin N)]
    · have hne : i ≠ ⟨i - 1, by omega⟩ := fun e ↦ by
        have := congrArg Fin.val e; simp at this; omega
      rw [if_neg hne, if_pos (by simp only [Fin.val_mk]; omega), one_mul]
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro e; have := congrArg Fin.val e; simp at this; omega
    · intro j hj hj'
      have hij : i ≠ j := fun e ↦ by simp [e] at hj
      have : (i : ℕ) ≠ j + 1 := fun e ↦ hj' (Fin.ext (by simp; omega))
      simp [hij, this]
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i ≠ j := fun e ↦ by simp [e] at hj
    have : (i : ℕ) ≠ j + 1 := by omega
    simp [hij, this]

/-- **Theorem 5.35 (Putzer Algorithm).** Let `A` be a constant regressive `n × n`-matrix with
eigenvalues `λ₁, …, λₙ` (`charpoly A = ∏ (X - λᵢ)`), and let `r` solve (5.15):
`r^Δ = B r`, `r(t₀) = (1, 0, …, 0)`. Then `e_A(t, t₀) = ∑_{i=0}^{n-1} r_{i+1}(t) P_i`. -/
theorem putzer {A : Matrix (Fin N) (Fin N) ℂ} (hA : IsMRegressive T (fun _ ↦ A))
    {l : Fin N → ℂ} (hl : A.charpoly = ∏ i, (X - C (l i))) {r : ℝ → Fin N → ℂ}
    (hr : IsVSolution T (fun _ ↦ putzerB l) 0 r) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hr₀ : r t₀ = putzerE N) :
    ∀ t ∈ T, mExp T (fun _ ↦ A) t t₀ = ∑ i : Fin N, r t i • putzerP A l i := by
  refine fun t ht ↦ (eq_mExp hA (Y := fun s ↦ ∑ i : Fin N, r s i • putzerP A l i)
    (fun s hs ↦ ?_) ht₀ ?_ t ht).symm
  · -- The derivative of `X = ∑ rᵢ Pᵢ` is `∑ (B r)ᵢ Pᵢ = A X`.
    have hd : HasMDerivAt T (fun s ↦ ∑ i : Fin N, r s i • putzerP A l i)
        (∑ i : Fin N, (putzerB l *ᵥ r s) i • putzerP A l i) s := by
      intro a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine hasDeltaDerivAt_finset_sum _ fun i _ ↦ ?_
      have hri := (hasDeltaDerivAt_pi.mp (hr s hs)) i
      simp only [Pi.add_apply, Pi.zero_apply, add_zero] at hri
      simpa [mul_comm] using hri.const_mul (putzerP A l i a b)
    convert hd using 1
    -- Compare coefficients, using `A Pᵢ = P_{i+1} + λᵢ Pᵢ` and `P_n = 0`.
    set R : ℕ → ℂ := fun k ↦ if h : k < N then r s ⟨k, h⟩ else 0 with hR
    have hsum : ∀ g : ℕ → Matrix (Fin N) (Fin N) ℂ,
        ∑ i : Fin N, r s i • g i = ∑ k ∈ Finset.range N, R k • g k := fun g ↦ by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [hR]
    simp only [Finset.mul_sum, Matrix.mul_smul, mul_putzerP, smul_add, Finset.sum_add_distrib,
      putzerB_mulVec, add_smul]
    rw [hsum (fun k ↦ putzerP A l (k + 1)), hsum (fun k ↦ extendFin l k • putzerP A l k)]
    have e1 : ∑ i : Fin N, (l i * r s i) • putzerP A l i =
        ∑ k ∈ Finset.range N, R k • extendFin l k • putzerP A l k := by
      rw [← hsum (fun k ↦ extendFin l k • putzerP A l k)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [extendFin, smul_smul, mul_comm]
    have e2 : ∑ i : Fin N, (if h : 0 < (i : ℕ) then r s ⟨i - 1, by omega⟩ else 0) •
        putzerP A l i = ∑ k ∈ Finset.range N, R k • putzerP A l (k + 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ R k • putzerP A l (k + 1))]
      cases N with
      | zero => simp
      | succ N =>
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_smul, zero_add,
          Fin.val_succ, Fin.val_castSucc, Fin.val_last]
        have hlast : R N • putzerP A l (N + 1) = 0 := by
          rw [putzerP_N A l hl, smul_zero]
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dif_pos (Nat.succ_pos _), hR]
        simp only [dif_pos (Nat.lt_succ_of_lt i.isLt)]
        rfl
    rw [e1, e2]
    abel
  · rw [hr₀]
    cases N with
    | zero => exact Subsingleton.elim _ _
    | succ N =>
      rw [Fin.sum_univ_succ]
      simp [putzerE, putzerP]

/-- The coefficient matrix of (5.15) is lower triangular with diagonal `λᵢ`. -/
theorem det_one_add_smul_putzerB (c : ℂ) (l : Fin N → ℂ) :
    (1 + c • putzerB l).det = ∏ i, (1 + c * l i) := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [putzerB]
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    have h1 : i ≠ j := fun e ↦ by simp [e] at hij'
    have h2 : (i : ℕ) ≠ j + 1 := by omega
    simp [putzerB, h1, h2, Matrix.one_apply_ne h1]

/-- The initial value problem (5.15) has a solution. -/
theorem exists_putzer_r {A : Matrix (Fin N) (Fin N) ℂ} (hA : IsMRegressive T (fun _ ↦ A))
    {l : Fin N → ℂ} (hl : A.charpoly = ∏ i, (X - C (l i))) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ∃ r, IsVSolution T (fun _ ↦ putzerB l) 0 r ∧ r t₀ = putzerE N := by
  have hB : IsMRegressive T (fun _ ↦ putzerB l) := by
    refine ⟨isRdContinuous_const T _, fun t ht ↦ ?_⟩
    rw [real_smul_eq, Matrix.isUnit_iff_isUnit_det, det_one_add_smul_putzerB,
      isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    -- Each `λᵢ` is an eigenvalue of `A`.
    have hroot : (A.charpoly).IsRoot (l i) := by
      rw [hl, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      exact ⟨i, Finset.mem_univ _, by simp⟩
    have hev : Module.End.HasEigenvalue (Matrix.toLin' A) (l i) := by
      rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
        Matrix.mem_spectrum_iff_isRoot_charpoly]
      exact hroot
    exact (isUnit_one_add_smul_iff _ _).mp (hA.2 t ht) _ hev
  exact (existsUnique_vSolution hB (isRdContinuous_const T 0) ht₀ (putzerE N)).1

end Putzer

end TimeScale.Systems
