/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Asymptotic.Transform

/-!
# Higher order linear dynamic equations (Bohner & Peterson, §5.5, first part)

We study the `n`-th order equation (5.85)

  `L y = y^{Δ^n} + ∑_{i=1}^n p_i(t) y^{Δ^{n-i}} = 0`.

## Conventions

* The coefficients are indexed by the order of the derivative they multiply: `a j = p_{n-j}`,
  so `L y = y^{Δ^n} + ∑_{j<n} a_j y^{Δ^j}` (`TimeScale.Systems.lOp`).
* A function together with its derivatives is a sequence `D : ℕ → ℝ → 𝕂` with `D 0 = y`
  and `D (k+1) = (D k)^Δ` on `T^κ` for `k < m` (`TimeScale.Systems.IsDeltaChain`).
* Similarly, (5.89) is `y^{Δ^n} + ∑_{j<n} b_j (y^{Δ^j})^σ = 0` with `b_j = q_{n-j}`.

## Main statements

* Lemma 5.88: `TimeScale.Systems.IsHSolution.isVSolution`, `TimeScale.Systems.IsVSolution.isHSolution`.
* Definition 5.89: `TimeScale.Systems.IsHRegressive`.
* Corollary 5.90: `TimeScale.Systems.exists_isHSolution`, `TimeScale.Systems.IsHSolution.eq_of_eq`.
* Theorem 5.91: `TimeScale.Systems.det_one_add_smul_companion`, `TimeScale.Systems.isHRegressive_iff`.
* Theorem 5.97: `TimeScale.Systems.isQSolution_iff`, `TimeScale.Systems.isHRegressive_pOfQ`.
* Theorem 5.99: `TimeScale.Systems.isHSolution_iff_isQSolution`, `TimeScale.Systems.IsHRegressive.isRegressive_qOfP`.
-/

@[expose] public section
open Set Filter Topology Matrix

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale} {n : ℕ}

/-! ### Algebraic identities -/

section Algebra

theorem sum_pow_succ_sub (x : 𝕂) (f : ℕ → 𝕂) (n : ℕ) :
    ∑ j ∈ Finset.range n, x ^ (n + 1 - j) * f j = x * ∑ j ∈ Finset.range n, x ^ (n - j) * f j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]
  ring

/-- `B_j = ∑_{l ≤ j} (-x)^{j-l} a_l`, defined by `B_0 = a_0`, `B_{j+1} = a_{j+1} - x B_j`. -/
def bRec (x : ℝ) (a : ℕ → 𝕂) : ℕ → 𝕂
  | 0 => a 0
  | j + 1 => a (j + 1) - x • bRec x a j

/-- The regressivity expression `1 + ∑_{i=1}^n (-x)^i p_i` of (5.87), with `p_i = a_{n-i}`. -/
def regSum (n : ℕ) (x : ℝ) (a : ℕ → 𝕂) : 𝕂 :=
  1 + ∑ j ∈ Finset.range n, (-(x : 𝕂)) ^ (n - j) * a j

theorem regSum_eq_bRec (x : ℝ) (a : ℕ → 𝕂) (n : ℕ) :
    regSum (n + 1) x a = 1 - x • bRec x a n := by
  have key : ∀ n, ∑ j ∈ Finset.range (n + 1), (-(x : 𝕂)) ^ (n + 1 - j) * a j =
      -(x : 𝕂) * bRec x a n := by
    intro n
    induction n with
    | zero => simp [bRec]
    | succ n ih =>
      rw [Finset.sum_range_succ, sum_pow_succ_sub, ih]
      simp only [bRec, RCLike.real_smul_eq_coe_mul, pow_one,
        show n + 1 + 1 - (n + 1) = 1 by omega]
      ring
  rw [regSum, key, RCLike.real_smul_eq_coe_mul]
  ring

/-- The telescoping identity behind Theorem 5.99. -/
theorem sum_bRec_mul (x : ℝ) (a d : ℕ → 𝕂) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), bRec x a j * (d j + x • d (j + 1)) =
      ∑ j ∈ Finset.range (n + 1), a j * d j + x • (bRec x a n * d (n + 1)) := by
  induction n with
  | zero => simp [bRec, mul_add]
  | succ n ih =>
    rw [Finset.sum_range_succ (fun j ↦ bRec x a j * _) (n + 1), ih,
      Finset.sum_range_succ (fun j ↦ a j * d j) (n + 1)]
    simp only [bRec, RCLike.real_smul_eq_coe_mul]
    ring

/-- The identity behind Theorem 5.97. -/
theorem sum_mul_sigma (x : ℝ) (b d : ℕ → 𝕂) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), b j * (d j + x • d (j + 1)) =
      ∑ j ∈ Finset.range (n + 1), (b j + (if j = 0 then 0 else x • b (j - 1))) * d j +
        x • (b n * d (n + 1)) := by
  induction n with
  | zero => simp [mul_add]
  | succ n ih =>
    rw [Finset.sum_range_succ (fun j ↦ b j * _) (n + 1), ih,
      Finset.sum_range_succ (fun j ↦ (b j + _) * d j) (n + 1)]
    simp only [RCLike.real_smul_eq_coe_mul, Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte]
    ring

theorem regSum_sigma (x : ℝ) (b : ℕ → 𝕂) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (-(x : 𝕂)) ^ (n + 1 - j) *
        (b j + (if j = 0 then 0 else x • b (j - 1))) = -(x : 𝕂) * b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, sum_pow_succ_sub, ih]
    simp only [RCLike.real_smul_eq_coe_mul, Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte,
      show n + 1 + 1 - (n + 1) = 1 by omega, pow_one]
    ring

end Algebra

/-! ### Chains of derivatives and the equation (5.85) -/

section Chain

/-- `D k = y^{Δ^k}` for `k ≤ m`: `D (k + 1)` is the `Δ`-derivative of `D k` on `T^κ`. -/
def IsDeltaChain (T : TimeScale) (D : ℕ → ℝ → 𝕂) (m : ℕ) : Prop :=
  ∀ k < m, ∀ t ∈ T.kappa, T.HasDeltaDerivAt (D k) (D (k + 1) t) t

theorem IsDeltaChain.sigma {D : ℕ → ℝ → 𝕂} {m : ℕ} (h : IsDeltaChain T D m) {k : ℕ} (hk : k < m)
    {t : ℝ} (ht : t ∈ T.kappa) : D k (T.σ t) = D k t + T.μ t • D (k + 1) t :=
  (h k hk t ht).apply_sigma (T.kappa_subset ht)

/-- The operator `L y = y^{Δ^n} + ∑_{j<n} a_j y^{Δ^j}` of (5.85), where `a_j = p_{n-j}`. -/
def lOp (n : ℕ) (a : ℕ → ℝ → 𝕂) (D : ℕ → ℝ → 𝕂) (t : ℝ) : 𝕂 :=
  D n t + ∑ j ∈ Finset.range n, a j t * D j t

/-- `D 0 = y` solves (5.85): `y` is `n` times differentiable with `L y = 0` on `T^κ`. -/
def IsHSolution (T : TimeScale) (n : ℕ) (a : ℕ → ℝ → 𝕂) (D : ℕ → ℝ → 𝕂) : Prop :=
  IsDeltaChain T D n ∧ ∀ t ∈ T.kappa, lOp n a D t = 0

/-- The companion matrix `A(t)` of (5.86). -/
def companion (n : ℕ) (a : ℕ → ℝ → 𝕂) (t : ℝ) : Matrix (Fin n) (Fin n) 𝕂 :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = n then -a j t else if (j : ℕ) = i + 1 then 1 else 0

theorem companion_mulVec_of_eq (a : ℕ → ℝ → 𝕂) (t : ℝ) (v : Fin n → 𝕂) {i : Fin n}
    (hi : (i : ℕ) + 1 = n) : (companion n a t *ᵥ v) i = -∑ j : Fin n, a j t * v j := by
  simp [companion, Matrix.mulVec, dotProduct, hi]

theorem companion_mulVec_of_lt (a : ℕ → ℝ → 𝕂) (t : ℝ) (v : Fin n → 𝕂) {i : Fin n}
    (hi : (i : ℕ) + 1 < n) : (companion n a t *ᵥ v) i = v ⟨i + 1, hi⟩ := by
  simp only [companion, Matrix.mulVec, dotProduct, Matrix.of_apply, hi.ne, ↓reduceIte, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨i + 1, hi⟩
    (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- The vector `(y, y^Δ, …, y^{Δ^{n-1}})`. -/
def chainVec (n : ℕ) (D : ℕ → ℝ → 𝕂) (t : ℝ) : Fin n → 𝕂 := fun k ↦ D k t

/-- **Lemma 5.88** (second part). If `y` solves (5.85), then `z = (y, …, y^{Δ^{n-1}})` solves
(5.86). -/
theorem IsHSolution.isVSolution {a D : ℕ → ℝ → 𝕂} (h : IsHSolution T n a D) :
    IsVSolution T (companion n a) 0 (chainVec n D) := by
  intro t ht
  rw [hasDeltaDerivAt_pi]
  intro i
  simp only [Pi.add_apply, Pi.zero_apply, add_zero]
  have hd : T.HasDeltaDerivAt (D i) (D (i + 1) t) t := h.1 i i.2 t ht
  by_cases hi : (i : ℕ) + 1 < n
  · rw [companion_mulVec_of_lt a t _ hi]
    exact hd
  · have hi : (i : ℕ) + 1 = n := by omega
    rw [companion_mulVec_of_eq a t _ hi]
    have hL := h.2 t ht
    rw [lOp, ← Fin.sum_univ_eq_sum_range (fun j ↦ a j t * D j t)] at hL
    rw [show D (i + 1) t = -∑ j : Fin n, a j t * D j t by
      rw [hi]; exact eq_neg_of_add_eq_zero_left hL] at hd
    exact hd

/-- The chain `y^{Δ^k}` recovered from a solution `z` of (5.86). -/
def chainOf (n : ℕ) (a : ℕ → ℝ → 𝕂) (z : ℝ → Fin n → 𝕂) (k : ℕ) (t : ℝ) : 𝕂 :=
  if h : k < n then z t ⟨k, h⟩ else -∑ j : Fin n, a j t * z t j

/-- **Lemma 5.88.** If `z` solves (5.86), then `y = z₁` solves (5.85), with derivatives
`y^{Δ^k} = z_{k+1}`. -/
theorem IsVSolution.isHSolution {a : ℕ → ℝ → 𝕂} {z : ℝ → Fin n → 𝕂}
    (hz : IsVSolution T (companion n a) 0 z) : IsHSolution T n a (chainOf n a z) := by
  refine ⟨fun k hk t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hd := (hasDeltaDerivAt_pi.mp (hz t ht)) ⟨k, hk⟩
    simp only [Pi.add_apply, Pi.zero_apply, add_zero] at hd
    have hfun : chainOf n a z k = fun s ↦ z s ⟨k, hk⟩ := by
      funext s; simp [chainOf, hk]
    rw [hfun]
    by_cases hi : k + 1 < n
    · rw [companion_mulVec_of_lt a t _ (i := ⟨k, hk⟩) hi] at hd
      simpa [chainOf, hi] using hd
    · have hi' : k + 1 = n := by omega
      rw [companion_mulVec_of_eq a t _ (i := ⟨k, hk⟩) hi'] at hd
      simpa [chainOf, hi] using hd
  · simp only [lOp, chainOf, lt_irrefl, dite_false]
    rw [Finset.sum_range (fun j ↦ a j t * (if h : j < n then z t ⟨j, h⟩ else _))]
    simp

theorem chainOf_of_lt {a : ℕ → ℝ → 𝕂} {z : ℝ → Fin n → 𝕂} {k : ℕ} (hk : k < n) (t : ℝ) :
    chainOf n a z k t = z t ⟨k, hk⟩ := by
  simp [chainOf, hk]

/-- **Definition 5.89.** Equation (5.85) is regressive if the system (5.86) is. -/
def IsHRegressive (T : TimeScale) (n : ℕ) (a : ℕ → ℝ → 𝕂) : Prop :=
  IsMRegressive T (companion n a)

/-- **Corollary 5.90** (existence). A regressive equation (5.85) has a solution with
`y^{Δ^k}(t₀) = α_k`, `0 ≤ k ≤ n - 1`. -/
theorem exists_isHSolution {a : ℕ → ℝ → 𝕂} (hreg : IsHRegressive T n a) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (α : Fin n → 𝕂) : ∃ D, IsHSolution T n a D ∧ ∀ k : Fin n, D k t₀ = α k := by
  obtain ⟨⟨z, hz, hz0⟩, -⟩ := existsUnique_vSolution hreg (isRdContinuous_const T 0) ht₀ α
  exact ⟨chainOf n a z, hz.isHSolution, fun k ↦ by rw [chainOf_of_lt k.2, hz0]⟩

/-- **Corollary 5.90** (uniqueness). Two solutions of a regressive equation (5.85) with the same
initial values `y^{Δ^k}(t₀)`, `0 ≤ k ≤ n - 1`, agree (with their first `n - 1` derivatives) on
`T`. -/
theorem IsHSolution.eq_of_eq {a D E : ℕ → ℝ → 𝕂} (hreg : IsHRegressive T n a)
    (hD : IsHSolution T n a D) (hE : IsHSolution T n a E) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (h : ∀ k < n, D k t₀ = E k t₀) : ∀ k < n, ∀ t ∈ T, D k t = E k t := by
  have := IsVSolution.eq_of_eq hreg (isRdContinuous_const T 0) hD.isVSolution hE.isVSolution ht₀
    (funext fun k ↦ h k k.2)
  exact fun k hk t ht ↦ congrFun (this t ht) ⟨k, hk⟩

end Chain

/-! ### Regressivity (Theorem 5.91) -/

section Regressive

/-- `det (I + c A) = 1 + ∑_{i=1}^n (-c)^i p_i` for the companion matrix `A` of (5.86). -/
theorem det_one_add_smul_companion (a : ℕ → ℝ → 𝕂) (c : ℝ) (t : ℝ) :
    (1 + c • companion n a t).det = regSum n c (fun j ↦ a j t) := by
  cases n with
  | zero => simp [regSum]
  | succ m =>
  set M : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕂 := 1 + c • companion (m + 1) a t with hM
  have hMapp : ∀ i k, M i k =
      (if i = k then 1 else 0) + (c : 𝕂) * companion (m + 1) a t i k := by
    intro i k
    simp [hM, Matrix.one_apply, RCLike.real_smul_eq_coe_mul]
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕂 := Matrix.of fun i j ↦
    if j = Fin.last m then (-(c : 𝕂)) ^ (m - (i : ℕ)) else if i = j then 1 else 0
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      simp only [U, Matrix.of_apply]
      split_ifs with h
      · subst h; simp
      · rfl
    · intro i j hij
      have h1 : j ≠ Fin.last m := ne_of_lt (lt_of_lt_of_le hij (Fin.le_last i))
      have h2 : i ≠ j := (ne_of_lt hij).symm
      simp [U, h1, h2]
  have hNlast : ∀ i, (M * U) i (Fin.last m) =
      if i = Fin.last m then regSum (m + 1) c (fun j ↦ a j t) else 0 := by
    intro i
    simp only [Matrix.mul_apply, U, Matrix.of_apply, ↓reduceIte, hMapp, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    split_ifs with hi
    · subst hi
      simp only [companion, Matrix.of_apply, Fin.val_last, ↓reduceIte, Nat.sub_self, pow_zero,
        regSum]
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (-(c : 𝕂)) ^ (m + 1 - j) * a j t)]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show m + 1 - (k : ℕ) = (m - k) + 1 by have := k.is_le; omega, pow_succ]
      ring
    · have him : (i : ℕ) < m := lt_of_le_of_ne (Fin.le_last i) (fun h ↦ hi (Fin.ext h))
      simp only [companion, Matrix.of_apply, show (i : ℕ) + 1 ≠ m + 1 by omega, ↓reduceIte,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_eq_single ⟨i + 1, by omega⟩
        (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
      rw [show m - (i : ℕ) = (m - (i + 1)) + 1 by omega, pow_succ]
      ring
  have hsub : ((M * U).submatrix (Fin.last m).succAbove (Fin.last m).succAbove).det = 1 := by
    have hent : ∀ i j : Fin m, (M * U).submatrix (Fin.last m).succAbove (Fin.last m).succAbove i j
        = (if i = j then 1 else 0) + (c : 𝕂) * (if (j : ℕ) = i + 1 then 1 else 0) := by
      intro i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.mul_apply, U,
        Matrix.of_apply, Fin.castSucc_ne_last, ↓reduceIte, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, hMapp, Fin.castSucc_inj, companion,
        Fin.val_castSucc, show (i : ℕ) + 1 ≠ m + 1 by omega]
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [hent]
      simp
    · intro i j hij
      rw [hent]
      have h1 : i ≠ j := (ne_of_lt hij).symm
      have h2 : (j : ℕ) ≠ i + 1 := by have : (j : ℕ) < i := hij; omega
      simp [h1, h2]
  rw [← mul_one M.det, ← hU, ← Matrix.det_mul, Matrix.det_succ_column _ (Fin.last m),
    Finset.sum_eq_single (Fin.last m)]
  · rw [hNlast, hsub]
    simp [← two_mul, pow_mul]
  · intro i _ hi
    rw [hNlast]
    simp [hi]
  · simp

theorem isRdContinuous_companion {a : ℕ → ℝ → 𝕂} (ha : ∀ j, T.IsRdContinuous (a j)) :
    T.IsRdContinuous (companion n a) := by
  rw [isRdContinuous_matrix_iff]
  intro i j
  simp only [companion, Matrix.of_apply]
  split_ifs
  · exact (ha j).neg
  · exact isRdContinuous_const T 1
  · exact isRdContinuous_const T 0

/-- **Theorem 5.91.** With rd-continuous coefficients, (5.85) is regressive iff (5.87)
`1 + ∑_{i=1}^n (-μ(t))^i p_i(t) ≠ 0` holds on `T^κ`. -/
theorem isHRegressive_iff {a : ℕ → ℝ → 𝕂} (ha : ∀ j, T.IsRdContinuous (a j)) :
    IsHRegressive T n a ↔ ∀ t ∈ T.kappa, regSum n (T.μ t) (fun j ↦ a j t) ≠ 0 := by
  refine ⟨fun h t ht ↦ ?_, fun h ↦ ⟨isRdContinuous_companion ha, fun t ht ↦ ?_⟩⟩
  · have := h.isUnit t ht
    rwa [Matrix.isUnit_iff_isUnit_det, det_one_add_smul_companion, isUnit_iff_ne_zero] at this
  · rw [Matrix.isUnit_iff_isUnit_det, det_one_add_smul_companion, isUnit_iff_ne_zero]
    exact h t ht

end Regressive

/-! ### The form (5.89) (Theorems 5.97 and 5.99) -/

section QForm

/-- `D 0 = y` solves (5.89): `y^{Δ^n} + ∑_{j<n} b_j (y^{Δ^j})^σ = 0` on `T^κ`, where
`b_j = q_{n-j}`. -/
def IsQSolution (T : TimeScale) (n : ℕ) (b : ℕ → ℝ → 𝕂) (D : ℕ → ℝ → 𝕂) : Prop :=
  IsDeltaChain T D n ∧ ∀ t ∈ T.kappa, D n t + ∑ j ∈ Finset.range n, b j t * D j (T.σ t) = 0

/-- The coefficients of (5.85) obtained from (5.89): `p_k = (q_k + μ q_{k+1}) / (1 + μ q_1)`. -/
noncomputable def pOfQ (T : TimeScale) (n : ℕ) (b : ℕ → ℝ → 𝕂) (j : ℕ) (t : ℝ) : 𝕂 :=
  (b j t + (if j = 0 then 0 else T.μ t • b (j - 1) t)) * (1 + T.μ t • b (n - 1) t)⁻¹

theorem qform_eq {b D : ℕ → ℝ → 𝕂} (hD : IsDeltaChain T D (n + 1)) {t : ℝ} (ht : t ∈ T.kappa)
    (hb : 1 + T.μ t • b n t ≠ 0) :
    D (n + 1) t + ∑ j ∈ Finset.range (n + 1), b j t * D j (T.σ t) =
      (1 + T.μ t • b n t) * lOp (n + 1) (pOfQ T (n + 1) b) D t := by
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hD.sigma (Finset.mem_range.mp hj) ht],
    sum_mul_sigma (T.μ t) (fun j ↦ b j t) (fun j ↦ D j t) n]
  simp only [lOp, pOfQ, Nat.add_sub_cancel]
  rw [mul_add, Finset.mul_sum]
  have key : ∀ j, (1 + T.μ t • b n t) * ((b j t + (if j = 0 then 0 else T.μ t • b (j - 1) t)) *
      (1 + T.μ t • b n t)⁻¹ * D j t) =
      (b j t + (if j = 0 then 0 else T.μ t • b (j - 1) t)) * D j t := fun j ↦ by
    field_simp
  rw [Finset.sum_congr rfl fun j _ ↦ key j]
  simp only [RCLike.real_smul_eq_coe_mul]
  ring

/-- **Theorem 5.97** (solutions). If `1 + μ q₁ ≠ 0`, then `y` solves (5.89) iff it solves (5.85)
with `p_k = (q_k + μ q_{k+1}) / (1 + μ q₁)`. -/
theorem isQSolution_iff {b D : ℕ → ℝ → 𝕂} (hb : ∀ t ∈ T.kappa, 1 + T.μ t • b n t ≠ 0) :
    IsQSolution T (n + 1) b D ↔ IsHSolution T (n + 1) (pOfQ T (n + 1) b) D := by
  refine ⟨fun h ↦ ⟨h.1, fun t ht ↦ ?_⟩, fun h ↦ ⟨h.1, fun t ht ↦ ?_⟩⟩
  · have := h.2 t ht
    rw [qform_eq h.1 ht (hb t ht)] at this
    exact (mul_eq_zero.mp this).resolve_left (hb t ht)
  · rw [qform_eq h.1 ht (hb t ht), h.2 t ht, mul_zero]

theorem regSum_pOfQ {b : ℕ → ℝ → 𝕂} {t : ℝ} (hb : 1 + T.μ t • b n t ≠ 0) :
    regSum (n + 1) (T.μ t) (fun j ↦ pOfQ T (n + 1) b j t) = (1 + T.μ t • b n t)⁻¹ := by
  have h := regSum_sigma (T.μ t) (fun j ↦ b j t) n
  simp only [regSum, pOfQ, Nat.add_sub_cancel, ← mul_assoc]
  rw [← Finset.sum_mul, h]
  simp only [RCLike.real_smul_eq_coe_mul] at hb ⊢
  field_simp
  ring

theorem isRdContinuous_pOfQ {b : ℕ → ℝ → 𝕂} (hb : ∀ j, T.IsRdContinuous (b j))
    (hb1 : T.IsRegressive (b n)) (j : ℕ) : T.IsRdContinuous (pOfQ T (n + 1) b j) := by
  have hite : T.IsRdContinuous (fun t ↦ if j = 0 then (0 : 𝕂) else T.μ t • b (j - 1) t) := by
    by_cases hj : j = 0
    · simpa [hj] using isRdContinuous_const T (0 : 𝕂)
    · simpa [hj] using T.isRdContinuous_mu.smul (hb (j - 1))
  have := ((hb j).add hite).mul (rd_inv_one_add_mu hb1)
  unfold pOfQ
  simpa only [Nat.add_sub_cancel] using this

/-- **Theorem 5.97** (regressivity). If all `q_k` are rd-continuous and `q₁` is regressive (5.90),
then (5.89) is regressive. -/
theorem isHRegressive_pOfQ {b : ℕ → ℝ → 𝕂} (hb : ∀ j, T.IsRdContinuous (b j))
    (hb1 : T.IsRegressive (b n)) : IsHRegressive T (n + 1) (pOfQ T (n + 1) b) :=
  (isHRegressive_iff (isRdContinuous_pOfQ hb hb1)).mpr fun t ht ↦ by
    rw [regSum_pOfQ (hb1.regressive t ht)]
    exact inv_ne_zero (hb1.regressive t ht)

/-- The coefficients of (5.89) obtained from (5.85) in Theorem 5.99:
`q_k = ∑_{i=k}^n (-μ)^{i-k} p_i / (1 + ∑_{i=1}^n (-μ)^i p_i)`. -/
noncomputable def qOfP (T : TimeScale) (n : ℕ) (a : ℕ → ℝ → 𝕂) (j : ℕ) (t : ℝ) : 𝕂 :=
  bRec (T.μ t) (fun k ↦ a k t) j * (regSum n (T.μ t) (fun k ↦ a k t))⁻¹

theorem pform_eq {a D : ℕ → ℝ → 𝕂} (hD : IsDeltaChain T D (n + 1)) {t : ℝ} (ht : t ∈ T.kappa)
    (hc : regSum (n + 1) (T.μ t) (fun k ↦ a k t) ≠ 0) :
    D (n + 1) t + ∑ j ∈ Finset.range (n + 1), qOfP T (n + 1) a j t * D j (T.σ t) =
      (regSum (n + 1) (T.μ t) (fun k ↦ a k t))⁻¹ * lOp (n + 1) a D t := by
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hD.sigma (Finset.mem_range.mp hj) ht]]
  simp only [qOfP]
  have h1 := sum_bRec_mul (T.μ t) (fun k ↦ a k t) (fun k ↦ D k t) n
  rw [Finset.sum_congr rfl fun j _ ↦ mul_right_comm _ _ _, ← Finset.sum_mul, h1]
  rw [regSum_eq_bRec] at hc ⊢
  simp only [lOp, RCLike.real_smul_eq_coe_mul] at hc ⊢
  field_simp
  ring

/-- **Theorem 5.99** (solutions). If (5.87) holds, then `y` solves (5.85) iff it solves (5.89)
with `q_k = ∑_{i=k}^n (-μ)^{i-k} p_i / (1 + ∑_{i=1}^n (-μ)^i p_i)`. -/
theorem isHSolution_iff_isQSolution {a D : ℕ → ℝ → 𝕂}
    (hc : ∀ t ∈ T.kappa, regSum (n + 1) (T.μ t) (fun k ↦ a k t) ≠ 0) :
    IsHSolution T (n + 1) a D ↔ IsQSolution T (n + 1) (qOfP T (n + 1) a) D := by
  refine ⟨fun h ↦ ⟨h.1, fun t ht ↦ ?_⟩, fun h ↦ ⟨h.1, fun t ht ↦ ?_⟩⟩
  · rw [pform_eq h.1 ht (hc t ht), h.2 t ht, mul_zero]
  · have := h.2 t ht
    rw [pform_eq h.1 ht (hc t ht)] at this
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero (hc t ht))

theorem isRdContinuous_bRec {a : ℕ → ℝ → 𝕂} (ha : ∀ j, T.IsRdContinuous (a j)) (j : ℕ) :
    T.IsRdContinuous (fun t ↦ bRec (T.μ t) (fun k ↦ a k t) j) := by
  induction j with
  | zero => exact ha 0
  | succ j ih => exact (ha (j + 1)).sub (T.isRdContinuous_mu.smul ih)

/-- For a regressive equation (5.85), `-∑_{i=1}^n (-μ)^{i-1} p_i` is regressive: `1 + μ` times it
is the expression (5.87). -/
theorem IsHRegressive.isRegressive_neg_bRec {a : ℕ → ℝ → 𝕂} (ha : ∀ j, T.IsRdContinuous (a j))
    (hreg : IsHRegressive T (n + 1) a) :
    T.IsRegressive (fun t ↦ -bRec (T.μ t) (fun k ↦ a k t) n) where
  rdContinuous := (isRdContinuous_bRec ha n).neg
  regressive t ht := by
    have := (isHRegressive_iff ha).mp hreg t ht
    rwa [regSum_eq_bRec, sub_eq_add_neg, ← smul_neg] at this

theorem isRdContinuous_qOfP {a : ℕ → ℝ → 𝕂} (ha : ∀ j, T.IsRdContinuous (a j))
    (hreg : IsHRegressive T (n + 1) a) (j : ℕ) : T.IsRdContinuous (qOfP T (n + 1) a j) := by
  refine ((isRdContinuous_bRec ha j).mul
    (rd_inv_one_add_mu (hreg.isRegressive_neg_bRec ha))).congr fun t _ ↦ ?_
  simp only [qOfP, regSum_eq_bRec, smul_neg, sub_eq_add_neg]

/-- **Theorem 5.99.** If (5.85) is regressive, then the coefficients `q_k` of the equivalent
form (5.89) are rd-continuous and `q₁` is regressive (5.90). -/
theorem IsHRegressive.isRegressive_qOfP {a : ℕ → ℝ → 𝕂} (ha : ∀ j, T.IsRdContinuous (a j))
    (hreg : IsHRegressive T (n + 1) a) : T.IsRegressive (qOfP T (n + 1) a n) where
  rdContinuous := isRdContinuous_qOfP ha hreg n
  regressive t ht := by
    have hc := (isHRegressive_iff ha).mp hreg t ht
    have h : 1 + T.μ t • qOfP T (n + 1) a n t = (regSum (n + 1) (T.μ t) (fun k ↦ a k t))⁻¹ := by
      simp only [qOfP]
      rw [regSum_eq_bRec] at hc ⊢
      simp only [RCLike.real_smul_eq_coe_mul] at hc ⊢
      field_simp
      ring
    rw [h]
    exact inv_ne_zero hc

end QForm

end TimeScale.Systems
