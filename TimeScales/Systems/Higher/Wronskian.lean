/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Higher.Basic

/-!
# Wronskians and Abel's formula (Bohner & Peterson, §5.5, second part)

## Main statements

* Definition 5.100: `TimeScale.Systems.wronskMat`, `TimeScale.Systems.wronskian`.
* Theorem 5.101: `TimeScale.Systems.wronskian_eq_det_sigma`.
* Theorem 5.103: `TimeScale.Systems.IsFundamentalSystem.existsUnique_repr`.
* Definition 5.104: `TimeScale.Systems.IsFundamentalSystem`.
* Theorem 5.105: `TimeScale.Systems.hasDeltaDerivAt_det`.
* Corollary 5.107: `TimeScale.Systems.hasDeltaDerivAt_wronskian`.
* Theorem 5.108: `TimeScale.Systems.hasDeltaDerivAt_wronskian_qform`.
* Theorem 5.109: `TimeScale.Systems.abel_qform`.
* Corollary 5.110: `TimeScale.Systems.abel`.
* Corollary 5.111: `TimeScale.Systems.IsFundamentalSystem.wronskian_ne_zero`,
  `TimeScale.Systems.isFundamentalSystem_iff`.
-/

@[expose] public section
open Set Filter Topology Matrix

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale} {m n : ℕ}

/-! ### The Wronski matrix -/

section Wronski

/-- **Definition 5.100.** The Wronski matrix `V(y₁, …, y_m)`, whose `(i, j)` entry is
`y_j^{Δ^i}` (rows and columns indexed from `0`). Each `Y j` is the chain of derivatives of `y_j`. -/
def wronskMat (m : ℕ) (Y : Fin m → ℕ → ℝ → 𝕂) (t : ℝ) : Matrix (Fin m) (Fin m) 𝕂 :=
  Matrix.of fun i j ↦ Y j i t

/-- **Definition 5.100.** The Wronski determinant `W(y₁, …, y_m) = det V(y₁, …, y_m)`. -/
def wronskian (m : ℕ) (Y : Fin m → ℕ → ℝ → 𝕂) (t : ℝ) : 𝕂 :=
  (wronskMat m Y t).det

/-- The shift matrix `S` with ones on the superdiagonal. -/
def shiftMat (m : ℕ) : Matrix (Fin m) (Fin m) 𝕂 :=
  Matrix.of fun i k ↦ if (k : ℕ) = i + 1 then 1 else 0

theorem shiftMat_mul_apply (M : Matrix (Fin m) (Fin m) 𝕂) (i j : Fin m) :
    ((shiftMat m : Matrix (Fin m) (Fin m) 𝕂) * M) i j =
      if h : (i : ℕ) + 1 < m then M ⟨i + 1, h⟩ j else 0 := by
  simp only [shiftMat, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i + 1, h⟩
      (fun k _ hk ↦ ite_eq_right_iff.mpr fun e ↦ absurd (Fin.ext e) hk)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun e ↦ absurd (e ▸ k.2) h

theorem det_one_add_smul_shiftMat (c : 𝕂) :
    (1 + c • (shiftMat m : Matrix (Fin m) (Fin m) 𝕂)).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [shiftMat]
  · intro i j hij
    have h1 : i ≠ j := (ne_of_lt hij).symm
    have h2 : (j : ℕ) ≠ i + 1 := by have : (j : ℕ) < i := hij; omega
    simp [shiftMat, h1, h2]

/-- **Theorem 5.101.** `W(y₁, …, y_m)` is the determinant of the matrix whose first `m - 1` rows
are `(y_j^{Δ^i})^σ` and whose last row is `y_j^{Δ^{m-1}}`. -/
theorem wronskian_eq_det_sigma {Y : Fin m → ℕ → ℝ → 𝕂} (hY : ∀ j, IsDeltaChain T (Y j) (m - 1))
    {t : ℝ} (ht : t ∈ T.kappa) :
    wronskian m Y t =
      (Matrix.of fun i j : Fin m ↦ if (i : ℕ) + 1 < m then Y j i (T.σ t) else Y j i t).det := by
  have h : (Matrix.of fun i j : Fin m ↦ if (i : ℕ) + 1 < m then Y j i (T.σ t) else Y j i t) =
      (1 + (T.μ t : 𝕂) • shiftMat m) * wronskMat m Y t := by
    ext i j
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
      shiftMat_mul_apply]
    simp only [Matrix.of_apply, wronskMat]
    split_ifs with h
    · rw [(hY j).sigma (by omega) ht, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
    · simp
  rw [h, Matrix.det_mul, det_one_add_smul_shiftMat, one_mul, wronskian]

end Wronski

/-! ### Fundamental systems -/

section Fundamental

/-- The Wronski matrix of `n` solutions of (5.85) solves the system (5.86). -/
theorem isMSolution_wronskMat {a : ℕ → ℝ → 𝕂} {Y : Fin n → ℕ → ℝ → 𝕂}
    (hY : ∀ j, IsHSolution T n a (Y j)) : IsMSolution T (companion n a) (wronskMat n Y) := by
  intro t ht i j
  have h := (hasDeltaDerivAt_pi.mp ((hY j).isVSolution t ht)) i
  simpa [wronskMat, chainVec, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- `W(t) = det e_A(t, s) W(s)` for `n` solutions of a regressive equation (5.85). -/
theorem wronskian_eq_det_mExp_mul {a : ℕ → ℝ → 𝕂} (hreg : IsHRegressive T n a)
    {Y : Fin n → ℕ → ℝ → 𝕂} (hY : ∀ j, IsHSolution T n a (Y j)) {s : ℝ} (hs : s ∈ T) :
    ∀ t ∈ T, wronskian n Y t = (mExp T (companion n a) t s).det * wronskian n Y s := by
  intro t ht
  rw [wronskian, wronskian, eq_mExp_mul hreg (isMSolution_wronskMat hY) hs t ht, Matrix.det_mul]

/-- **Definition 5.104.** `{y₁, …, y_n}` is a fundamental system of (5.85) if each `y_j` is a
solution and `W(y₁, …, y_n)(t₀) ≠ 0` for some `t₀ ∈ T`. -/
def IsFundamentalSystem (T : TimeScale) (n : ℕ) (a : ℕ → ℝ → 𝕂) (Y : Fin n → ℕ → ℝ → 𝕂) :
    Prop :=
  (∀ j, IsHSolution T n a (Y j)) ∧ ∃ t₀ ∈ T, wronskian n Y t₀ ≠ 0

/-- **Corollary 5.111.** The Wronskian of a fundamental system of a regressive equation (5.85)
never vanishes on `T`. -/
theorem IsFundamentalSystem.wronskian_ne_zero {a : ℕ → ℝ → 𝕂} (hreg : IsHRegressive T n a)
    {Y : Fin n → ℕ → ℝ → 𝕂} (hF : IsFundamentalSystem T n a Y) :
    ∀ t ∈ T, wronskian n Y t ≠ 0 := by
  obtain ⟨hY, t₀, ht₀, hW⟩ := hF
  intro t ht
  rw [wronskian_eq_det_mExp_mul hreg hY ht₀ t ht]
  refine mul_ne_zero ?_ hW
  have := isUnit_mExp hreg ht₀ ht
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at this
  exact this

/-- **Corollary 5.111.** Solutions `y₁, …, y_n` of a regressive equation (5.85) on a nonempty
time scale form a fundamental system iff their Wronskian never vanishes on `T`. -/
theorem isFundamentalSystem_iff {a : ℕ → ℝ → 𝕂} (hreg : IsHRegressive T n a)
    {Y : Fin n → ℕ → ℝ → 𝕂} (hY : ∀ j, IsHSolution T n a (Y j)) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsFundamentalSystem T n a Y ↔ ∀ t ∈ T, wronskian n Y t ≠ 0 :=
  ⟨fun h ↦ h.wronskian_ne_zero hreg, fun h ↦ ⟨hY, t₀, ht₀, h t₀ ht₀⟩⟩

/-- **Theorem 5.103.** If `{y₁, …, y_n}` is a fundamental system of a regressive equation (5.85),
then every solution is `y = ∑ α_k y_k` (with its derivatives) for unique constants `α_k`. -/
theorem IsFundamentalSystem.existsUnique_repr {a : ℕ → ℝ → 𝕂} (hreg : IsHRegressive T n a)
    {Y : Fin n → ℕ → ℝ → 𝕂} (hF : IsFundamentalSystem T n a Y) {D : ℕ → ℝ → 𝕂}
    (hD : IsHSolution T n a D) :
    ∃! α : Fin n → 𝕂, ∀ k < n, ∀ t ∈ T, D k t = ∑ j, α j * Y j k t := by
  obtain ⟨hY, t₀, ht₀, hW⟩ := hF
  have hU : IsUnit (wronskMat n Y t₀) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact hW
  have hsol := (isMSolution_wronskMat hY).mulVec
  have key : ∀ β : Fin n → 𝕂, (∀ k < n, ∀ t ∈ T, D k t = ∑ j, β j * Y j k t) ↔
      wronskMat n Y t₀ *ᵥ β = chainVec n D t₀ := by
    intro β
    constructor
    · intro h
      funext k
      change _ = D k t₀
      rw [h k k.2 t₀ ht₀]
      simp [wronskMat, Matrix.mulVec, dotProduct, mul_comm]
    · intro h k hk t ht
      have := IsVSolution.eq_of_eq hreg (isRdContinuous_const T 0) (hsol β) hD.isVSolution ht₀
        h t ht
      have := congrFun this ⟨k, hk⟩
      simp only [wronskMat, chainVec, Matrix.mulVec, dotProduct, Matrix.of_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  refine ⟨(wronskMat n Y t₀)⁻¹ *ᵥ chainVec n D t₀, (key _).mpr ?_, fun β hβ ↦ ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.one_mulVec]
  · rw [← (key β).mp hβ, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.one_mulVec]

end Fundamental

/-! ### Derivatives of determinants (Theorem 5.105) -/

section DetDeriv

/-- The product rule for `∏_{i<m} f_i`: the `k`-th term has `f_i^σ` for `i < k`, `f_k^Δ`, and
`f_i` for `i > k`. -/
theorem hasDeltaDerivAt_prod_fin {f : Fin m → ℝ → 𝕂} {f' : Fin m → 𝕂} {t : ℝ} (ht : t ∈ T)
    (h : ∀ i, T.HasDeltaDerivAt (f i) (f' i) t) :
    T.HasDeltaDerivAt (fun s ↦ ∏ i, f i s)
      (∑ k, ∏ i, if i < k then f i (T.σ t) else if i = k then f' i else f i t) t := by
  induction m with
  | zero => simpa using hasDeltaDerivAt_const T (1 : 𝕂) t
  | succ m ih =>
    simp only [Fin.prod_univ_succ]
    have := (h 0).mul (ih (f := fun i ↦ f i.succ) (f' := fun i ↦ f' i.succ)
      (fun i ↦ h i.succ)) ht
    convert this using 1
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    simp [Fin.succ_lt_succ_iff, Fin.succ_pos]

/-- The matrix `B^{(k)}` of Theorem 5.105: rows `i < k` of `A^σ`, row `k` of `A^Δ`, and rows
`i > k` of `A`. -/
noncomputable def detRowMat (T : TimeScale) (A : ℝ → Matrix (Fin m) (Fin m) 𝕂)
    (A' : Matrix (Fin m) (Fin m) 𝕂)
    (t : ℝ) (k : Fin m) : Matrix (Fin m) (Fin m) 𝕂 :=
  Matrix.of fun i j ↦ if i < k then A (T.σ t) i j else if i = k then A' i j else A t i j

theorem det_eq_sum_perm (M : Matrix (Fin m) (Fin m) 𝕂) :
    M.det = ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : 𝕂) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- **Theorem 5.105 (Derivative of Determinants).** `(det A)^Δ = ∑_k det B^{(k)}`. -/
theorem hasDeltaDerivAt_det {A : ℝ → Matrix (Fin m) (Fin m) 𝕂} {A' : Matrix (Fin m) (Fin m) 𝕂}
    {t : ℝ} (hA : HasMDerivAt T A A' t) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ (A s).det) (∑ k, (detRowMat T A A' t k).det) t := by
  simp only [det_eq_sum_perm]
  rw [Finset.sum_comm]
  refine hasDeltaDerivAt_finset_sum _ fun σ _ ↦ ?_
  rw [← Finset.mul_sum]
  exact (hasDeltaDerivAt_prod_fin ht fun i ↦ hA i (σ i)).const_mul _

end DetDeriv

/-! ### Abel's formula -/

section Abel

/-- **Corollary 5.107.** `W^Δ` is the determinant of the matrix with rows `(y_j^{Δ^i})^σ` for
`i < m - 1` and last row `y_j^{Δ^m}`. -/
theorem hasDeltaDerivAt_wronskian {Y : Fin (m + 1) → ℕ → ℝ → 𝕂}
    (hY : ∀ j, IsDeltaChain T (Y j) (m + 1)) {t : ℝ} (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (wronskian (m + 1) Y)
      ((wronskMat (m + 1) Y (T.σ t)).updateRow (Fin.last m) (fun j ↦ Y j (m + 1) t)).det t := by
  have hA : HasMDerivAt T (wronskMat (m + 1) Y) (Matrix.of fun i j ↦ Y j (i + 1) t) t :=
    fun i j ↦ hY j i i.2 t ht
  have h := hasDeltaDerivAt_det hA (T.kappa_subset ht)
  rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add] at h
  · have hM : (wronskMat (m + 1) Y (T.σ t)).updateRow (Fin.last m) (fun j ↦ Y j (m + 1) t) =
        detRowMat T (wronskMat (m + 1) Y) (Matrix.of fun i j ↦ Y j (i + 1) t) t (Fin.last m) := by
      ext i j
      by_cases hi : i = Fin.last m
      · subst hi
        simp [detRowMat, wronskMat]
      · simp [detRowMat, wronskMat, hi, Fin.lt_last_iff_ne_last.mpr hi]
    rw [hM]
    exact h
  · intro k _
    have hk : k.castSucc < k.succ := Fin.castSucc_lt_succ
    refine Matrix.det_zero_of_row_eq (i := k.castSucc) (j := k.succ) hk.ne ?_
    funext j
    simp [detRowMat, wronskMat, hk.not_gt, hk.ne', Fin.val_succ]

/-- The operator `L y = y^{Δ^n} + ∑_{j<n} b_j (y^{Δ^j})^σ` of (5.89), where `b_j = q_{n-j}`. -/
noncomputable def lqOp (T : TimeScale) (n : ℕ) (b : ℕ → ℝ → 𝕂) (D : ℕ → ℝ → 𝕂) (t : ℝ) : 𝕂 :=
  D n t + ∑ j ∈ Finset.range n, b j t * D j (T.σ t)

/-- **Theorem 5.108.** `W^Δ = det(…) - q₁ W^σ`, where the matrix has rows `(y_j^{Δ^i})^σ` for
`i < n - 1` and last row `L y_j`, with `L` the operator of (5.89). -/
theorem hasDeltaDerivAt_wronskian_qform (b : ℕ → ℝ → 𝕂) {Y : Fin (n + 1) → ℕ → ℝ → 𝕂}
    (hY : ∀ j, IsDeltaChain T (Y j) (n + 1)) {t : ℝ} (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (wronskian (n + 1) Y)
      (((wronskMat (n + 1) Y (T.σ t)).updateRow (Fin.last n)
          (fun j ↦ lqOp T (n + 1) b (Y j) t)).det -
        b n t * wronskian (n + 1) Y (T.σ t)) t := by
  convert hasDeltaDerivAt_wronskian hY ht using 1
  set A := wronskMat (n + 1) Y (T.σ t)
  have hrow : (fun j ↦ Y j (n + 1) t) =
      (fun j ↦ lqOp T (n + 1) b (Y j) t) + ∑ l : Fin (n + 1), (-b l t) • A l := by
    funext j
    simp only [lqOp, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A, wronskMat,
      Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ b l t * Y j l (T.σ t))]
    ring
  rw [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_sum, wronskian]
  simp only [Fin.val_last, smul_eq_mul, neg_mul, sub_eq_add_neg]
  rfl

/-- Solutions of `w^Δ = p(t) w` are multiples of `e_p(·, s)`. -/
theorem eq_sExp_mul {p w : ℝ → 𝕂} (hp : T.IsRegressive p)
    (hw : ∀ t ∈ T.kappa, T.HasDeltaDerivAt w (p t * w t) t) {s : ℝ} (hs : s ∈ T) :
    ∀ t ∈ T, w t = sExp T p t s * w s := by
  intro t ht
  have hY : IsMSolution T (unitMat p) (fun r ↦ Matrix.of fun (_ _ : Unit) ↦ w r) :=
    fun r hr _ _ ↦ by simpa [unitMat, Matrix.mul_apply] using hw r hr
  have := congrFun (congrFun (eq_mExp_mul hp.isMRegressive_unitMat hY hs t ht) ()) ()
  simpa [Matrix.mul_apply, sExp] using this

/-- `W^Δ = -q₁ W^σ` and `W^σ = W + μ W^Δ` give `W^Δ = (⊖q₁) W`. -/
theorem hasDeltaDerivAt_circleMinus {w : ℝ → 𝕂} {c : 𝕂} {t : ℝ} (ht : t ∈ T)
    (hc : 1 + T.μ t • c ≠ 0) {w' : 𝕂} (hw : T.HasDeltaDerivAt w w' t)
    (heq : w' = -c * w (T.σ t)) : w' = -c / (1 + T.μ t • c) * w t := by
  rw [hw.apply_sigma ht] at heq
  simp only [RCLike.real_smul_eq_coe_mul] at heq hc ⊢
  rw [div_mul_eq_mul_div, eq_div_iff hc]
  linear_combination heq

/-- **Theorem 5.109 (Abel's Formula for (5.89)).** For `n` solutions of a regressive equation
(5.89), `W^Δ = -q₁ W^σ = (⊖q₁) W`, so `W(t) = e_{⊖q₁}(t, t₀) W(t₀)`. -/
theorem abel_qform {b : ℕ → ℝ → 𝕂} (hb : T.IsRegressive (b n)) {Y : Fin (n + 1) → ℕ → ℝ → 𝕂}
    (hY : ∀ j, IsQSolution T (n + 1) b (Y j)) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    (∀ t ∈ T.kappa, T.HasDeltaDerivAt (wronskian (n + 1) Y)
      (T.circleMinus (b n) t * wronskian (n + 1) Y t) t) ∧
    ∀ t ∈ T, wronskian (n + 1) Y t =
      sExp T (T.circleMinus (b n)) t t₀ * wronskian (n + 1) Y t₀ := by
  have hd : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (wronskian (n + 1) Y)
      (T.circleMinus (b n) t * wronskian (n + 1) Y t) t := by
    intro t ht
    have h := hasDeltaDerivAt_wronskian_qform b (fun j ↦ (hY j).1) ht
    have hz : (fun j ↦ lqOp T (n + 1) b (Y j) t) = 0 := funext fun j ↦ (hY j).2 t ht
    rw [hz, Matrix.det_eq_zero_of_row_eq_zero (Fin.last n) (fun j ↦ by simp), zero_sub] at h
    convert h using 1
    rw [hasDeltaDerivAt_circleMinus (T.kappa_subset ht) (hb.regressive t ht) h
      (by rw [neg_mul])]
    rfl
  exact ⟨hd, eq_sExp_mul hb.circleMinus hd ht₀⟩

/-- **Corollary 5.110 (Abel's Formula for (5.85)).** For `n` solutions of a regressive equation
(5.85), `W^Δ = -(∑_{i=1}^n (-μ)^{i-1} p_i) W`, so
`W(t) = e_{-∑ (-μ)^{i-1} p_i}(t, t₀) W(t₀)`. -/
theorem abel {a : ℕ → ℝ → 𝕂} (ha : ∀ j, T.IsRdContinuous (a j))
    (hreg : IsHRegressive T (n + 1) a) {Y : Fin (n + 1) → ℕ → ℝ → 𝕂}
    (hY : ∀ j, IsHSolution T (n + 1) a (Y j)) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    (∀ t ∈ T.kappa, T.HasDeltaDerivAt (wronskian (n + 1) Y)
      (-bRec (T.μ t) (fun k ↦ a k t) n * wronskian (n + 1) Y t) t) ∧
    ∀ t ∈ T, wronskian (n + 1) Y t =
      sExp T (fun t ↦ -bRec (T.μ t) (fun k ↦ a k t) n) t t₀ * wronskian (n + 1) Y t₀ := by
  have hc := (isHRegressive_iff ha).mp hreg
  have hQ : ∀ j, IsQSolution T (n + 1) (qOfP T (n + 1) a) (Y j) := fun j ↦
    (isHSolution_iff_isQSolution hc).mp (hY j)
  have hq := hreg.isRegressive_qOfP ha
  have hd : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (wronskian (n + 1) Y)
      (-bRec (T.μ t) (fun k ↦ a k t) n * wronskian (n + 1) Y t) t := by
    intro t ht
    have h := (abel_qform hq hQ ht₀).1 t ht
    convert h using 2
    have hct := hc t ht
    simp only [circleMinus, qOfP]
    rw [regSum_eq_bRec] at hct ⊢
    simp only [RCLike.real_smul_eq_coe_mul] at hct ⊢
    set B := bRec (T.μ t) (fun k ↦ a k t) n
    have h1 : 1 + (T.μ t : 𝕂) * (B * (1 - (T.μ t : 𝕂) * B)⁻¹) = (1 - (T.μ t : 𝕂) * B)⁻¹ := by
      field_simp
      ring
    rw [h1, div_inv_eq_mul, neg_mul, inv_mul_cancel_right₀ hct]
  exact ⟨hd, eq_sExp_mul (hreg.isRegressive_neg_bRec ha) hd ht₀⟩

end Abel

end TimeScale.Systems
