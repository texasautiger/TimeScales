/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Matrix.Eigenvalues

/-!
# Weyl's inequality (Bohner & Peterson, §5.3, (5.25))

The book quotes Weyl's theorem [Horn–Johnson, Theorem 4.3.1]: for Hermitian `A`, `B` and every
`k`, `λ_k(A) + λ_min(B) ≤ λ_k(A + B) ≤ λ_k(A) + λ_max(B)`. As for `λ_max` and `λ_min`
(`TimeScale.Systems/Matrix/Eigenvalues.lean`), `λ_k(M)` is the `k`-th largest eigenvalue of the Hermitian part
of `M` (`TimeScale.Systems.lamK`, indexed from `0`), so the statements hold for all square matrices.

## Main statements

* `TimeScale.Systems.lamK_antitone`, `TimeScale.Systems.lamK_zero` (`λ_0 = λ_max`), `TimeScale.Systems.lamK_last`
  (`λ_{n-1} = λ_min`).
* `TimeScale.Systems.lamK_add_le_of_forall`: if `Re v* A v + c |v|² ≤ Re v* B v` for all `v`, then
  `λ_k(A) + c ≤ λ_k(B)` for every `k` (monotonicity, from a dimension count).
* `TimeScale.Systems.lamK_mono`: `A ≤ B` in the quadratic-form sense gives `λ_k(A) ≤ λ_k(B)`.
* `TimeScale.Systems.lamK_add_lamMin_le`, `TimeScale.Systems.lamK_add_le_lamMax` (**Weyl's inequality (5.25)**).
* `TimeScale.Systems.lamK_add_le_add`: the general Weyl inequality `λ_{i+j}(A + B) ≤ λ_i(A) + λ_j(B)`.

Both proofs pick a nonzero `v` in the intersection of eigenvector spans: fewer than `n`
homogeneous linear conditions on `v ∈ 𝕂ⁿ` always have a nonzero solution.
-/

@[expose] public section
open Matrix
open scoped ComplexOrder

namespace TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n]

/-- The identification `Fin (card n) ≃ n` along which `Matrix.IsHermitian.eigenvalues` is sorted. -/
noncomputable abbrev eigEquiv (n : Type*) [Fintype n] : Fin (Fintype.card n) ≃ n :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

/-- `λ_k(M)`: the `k`-th largest eigenvalue of the Hermitian part of `M` (`k = 0` is the
largest). -/
noncomputable def lamK (M : Matrix n n 𝕂) (k : Fin (Fintype.card n)) : ℝ :=
  (isHermitian_hermPart M).eigenvalues₀ k

theorem lamK_antitone (M : Matrix n n 𝕂) : Antitone (lamK M) :=
  (isHermitian_hermPart M).eigenvalues₀_antitone

theorem _root_.Matrix.IsHermitian.eigenvalues_eq_eigenvalues₀ {A : Matrix n n 𝕂}
    (hA : A.IsHermitian) (j : n) : hA.eigenvalues j = hA.eigenvalues₀ ((eigEquiv n).symm j) :=
  rfl

/-- Lower Rayleigh bound on the span of the first `k + 1` eigenvectors. -/
theorem _root_.Matrix.IsHermitian.eigenvalues₀_mul_le {A : Matrix n n 𝕂} (hA : A.IsHermitian)
    (k : Fin (Fintype.card n)) (v : n → 𝕂)
    (hv : ∀ j, k < (eigEquiv n).symm j →
      (star (hA.eigenvectorUnitary : Matrix n n 𝕂) *ᵥ v) j = 0) :
    hA.eigenvalues₀ k * RCLike.re (star v ⬝ᵥ v) ≤ RCLike.re (star v ⬝ᵥ A *ᵥ v) := by
  rw [hA.re_dotProduct_eq_sum, hA.re_dotProduct_self_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : k < (eigEquiv n).symm j
  · simp [hv j hj]
  · rw [hA.eigenvalues_eq_eigenvalues₀]
    exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (not_lt.mp hj)) (by positivity)

/-- Upper Rayleigh bound on the span of the eigenvectors from the `k`-th on. -/
theorem _root_.Matrix.IsHermitian.le_eigenvalues₀_mul {A : Matrix n n 𝕂} (hA : A.IsHermitian)
    (k : Fin (Fintype.card n)) (v : n → 𝕂)
    (hv : ∀ j, (eigEquiv n).symm j < k →
      (star (hA.eigenvectorUnitary : Matrix n n 𝕂) *ᵥ v) j = 0) :
    RCLike.re (star v ⬝ᵥ A *ᵥ v) ≤ hA.eigenvalues₀ k * RCLike.re (star v ⬝ᵥ v) := by
  rw [hA.re_dotProduct_eq_sum, hA.re_dotProduct_self_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : (eigEquiv n).symm j < k
  · simp [hv j hj]
  · rw [hA.eigenvalues_eq_eigenvalues₀]
    exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (not_lt.mp hj)) (by positivity)

omit [DecidableEq n] in
/-- `(N - 1 - k) + k < N` constraints: the index sets `{j > k}` and `{j < k}` together miss `k`. -/
theorem card_gt_add_card_lt (k : Fin (Fintype.card n)) :
    Fintype.card {j : n // k < (eigEquiv n).symm j} +
      Fintype.card {j : n // (eigEquiv n).symm j < k} < Fintype.card n := by
  rw [Fintype.card_congr ((eigEquiv n).symm.subtypeEquiv (p := fun j ↦ k < (eigEquiv n).symm j)
      (q := fun m ↦ k < m) fun _ ↦ Iff.rfl),
    Fintype.card_congr ((eigEquiv n).symm.subtypeEquiv (p := fun j ↦ (eigEquiv n).symm j < k)
      (q := fun m ↦ m < k) fun _ ↦ Iff.rfl),
    Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h h' ↦ lt_asymm h h')]
  calc _ ≤ (Finset.univ.erase k).card := Finset.card_le_card fun m hm ↦ by
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          rcases hm with h | h
          · exact (ne_of_lt h).symm
          · exact ne_of_lt h
    _ < Fintype.card n := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨eigEquiv n k⟩) one_pos

/-- **Monotonicity of `λ_k`.** If `Re v* A v + c |v|² ≤ Re v* B v` for all `v`, then
`λ_k(A) + c ≤ λ_k(B)`. -/
theorem lamK_add_le_of_forall {A B : Matrix n n 𝕂} {c : ℝ}
    (h : ∀ v : n → 𝕂, RCLike.re (star v ⬝ᵥ A *ᵥ v) + c * RCLike.re (star v ⬝ᵥ v) ≤
      RCLike.re (star v ⬝ᵥ B *ᵥ v)) (k : Fin (Fintype.card n)) :
    lamK A k + c ≤ lamK B k := by
  set hA := isHermitian_hermPart A
  set hB := isHermitian_hermPart B
  -- Homogeneous constraints: fewer equations than unknowns.
  let ι := {j : n // k < (eigEquiv n).symm j} ⊕ {j : n // (eigEquiv n).symm j < k}
  let M : Matrix ι n 𝕂 := Matrix.of fun i ↦ Sum.elim
    (fun a ↦ (star (hA.eigenvectorUnitary : Matrix n n 𝕂)) a.1)
    (fun b ↦ (star (hB.eigenvectorUnitary : Matrix n n 𝕂)) b.1) i
  have hlt : Module.finrank 𝕂 (ι → 𝕂) < Module.finrank 𝕂 (n → 𝕂) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, ι]
    exact card_gt_add_card_lt k
  obtain ⟨v, hvk, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) hlt)
  have hMv : M *ᵥ v = 0 := hvk
  have h1 : ∀ j, k < (eigEquiv n).symm j →
      (star (hA.eigenvectorUnitary : Matrix n n 𝕂) *ᵥ v) j = 0 := fun j hj ↦
    congrFun hMv (Sum.inl ⟨j, hj⟩)
  have h2 : ∀ j, (eigEquiv n).symm j < k →
      (star (hB.eigenvectorUnitary : Matrix n n 𝕂) *ᵥ v) j = 0 := fun j hj ↦
    congrFun hMv (Sum.inr ⟨j, hj⟩)
  have lo := hA.eigenvalues₀_mul_le k v h1
  have up := hB.le_eigenvalues₀_mul k v h2
  rw [re_dotProduct_hermPart] at lo up
  have hpos : 0 < RCLike.re (star v ⬝ᵥ v) :=
    (RCLike.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv0)).1
  have := h v
  have key : (lamK A k + c) * RCLike.re (star v ⬝ᵥ v) ≤ lamK B k * RCLike.re (star v ⬝ᵥ v) := by
    unfold lamK; linarith
  exact le_of_mul_le_mul_right key hpos

/-- `λ_k` is monotone for the quadratic-form order. -/
theorem lamK_mono {A B : Matrix n n 𝕂}
    (h : ∀ v : n → 𝕂, RCLike.re (star v ⬝ᵥ A *ᵥ v) ≤ RCLike.re (star v ⬝ᵥ B *ᵥ v))
    (k : Fin (Fintype.card n)) : lamK A k ≤ lamK B k := by
  simpa using lamK_add_le_of_forall (c := 0) (fun v ↦ by simpa using h v) k

omit [DecidableEq n] in
theorem card_val_lt_le (a : ℕ) :
    Fintype.card {x : n // ((eigEquiv n).symm x : ℕ) < a} ≤ a := by
  rw [Fintype.card_congr ((eigEquiv n).symm.subtypeEquiv
    (p := fun x ↦ ((eigEquiv n).symm x : ℕ) < a)
    (q := fun m : Fin (Fintype.card n) ↦ (m : ℕ) < a) fun _ ↦ Iff.rfl)]
  simpa using Fintype.card_le_of_injective (β := Fin a) (fun m ↦ ⟨m.1, m.2⟩)
    fun m m' h ↦ Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))

omit [DecidableEq n] in
theorem card_lt_val_le (b : ℕ) :
    Fintype.card {x : n // b < ((eigEquiv n).symm x : ℕ)} ≤ Fintype.card n - 1 - b := by
  rw [Fintype.card_congr ((eigEquiv n).symm.subtypeEquiv
    (p := fun x ↦ b < ((eigEquiv n).symm x : ℕ))
    (q := fun m : Fin (Fintype.card n) ↦ b < (m : ℕ)) fun _ ↦ Iff.rfl)]
  simpa using Fintype.card_le_of_injective (β := Fin (Fintype.card n - 1 - b))
    (fun m ↦ ⟨m.1 - b - 1, by have := m.1.isLt; have := m.2; omega⟩)
    fun m m' h ↦ Subtype.ext (Fin.ext (by
      have := m.2; have := m'.2; have := congrArg Fin.val h; simp only at this; omega))

/-- **Weyl's inequality** (general form). For `i + j < n`,
`λ_{i+j}(A + B) ≤ λ_i(A) + λ_j(B)` (eigenvalues in decreasing order, indexed from `0`). -/
theorem lamK_add_le_add (A B : Matrix n n 𝕂) {i j : ℕ} (hij : i + j < Fintype.card n) :
    lamK (A + B) ⟨i + j, hij⟩ ≤ lamK A ⟨i, by omega⟩ + lamK B ⟨j, by omega⟩ := by
  set hA := isHermitian_hermPart A
  set hB := isHermitian_hermPart B
  set hC := isHermitian_hermPart (A + B)
  let ι := {x : n // ((eigEquiv n).symm x : ℕ) < i} ⊕ ({x : n // ((eigEquiv n).symm x : ℕ) < j} ⊕
    {x : n // i + j < ((eigEquiv n).symm x : ℕ)})
  let M : Matrix ι n 𝕂 := Matrix.of fun r ↦ Sum.elim
    (fun a ↦ (star (hA.eigenvectorUnitary : Matrix n n 𝕂)) a.1)
    (Sum.elim (fun b ↦ (star (hB.eigenvectorUnitary : Matrix n n 𝕂)) b.1)
      (fun c ↦ (star (hC.eigenvectorUnitary : Matrix n n 𝕂)) c.1)) r
  have hlt : Module.finrank 𝕂 (ι → 𝕂) < Module.finrank 𝕂 (n → 𝕂) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, ι]
    have := card_val_lt_le (n := n) i
    have := card_val_lt_le (n := n) j
    have := card_lt_val_le (n := n) (i + j)
    omega
  obtain ⟨v, hvk, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) hlt)
  have hMv : M *ᵥ v = 0 := hvk
  have upA := hA.le_eigenvalues₀_mul ⟨i, by omega⟩ v fun x hx ↦
    congrFun hMv (Sum.inl ⟨x, Fin.lt_def.mp hx⟩)
  have upB := hB.le_eigenvalues₀_mul ⟨j, by omega⟩ v fun x hx ↦
    congrFun hMv (Sum.inr (Sum.inl ⟨x, Fin.lt_def.mp hx⟩))
  have loC := hC.eigenvalues₀_mul_le ⟨i + j, hij⟩ v fun x hx ↦
    congrFun hMv (Sum.inr (Sum.inr ⟨x, Fin.lt_def.mp hx⟩))
  rw [re_dotProduct_hermPart] at upA upB loC
  rw [add_mulVec, dotProduct_add, map_add] at loC
  have hpos : 0 < RCLike.re (star v ⬝ᵥ v) :=
    (RCLike.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv0)).1
  have key : lamK (A + B) ⟨i + j, hij⟩ * RCLike.re (star v ⬝ᵥ v) ≤
      (lamK A ⟨i, by omega⟩ + lamK B ⟨j, by omega⟩) * RCLike.re (star v ⬝ᵥ v) := by
    unfold lamK; linarith
  exact le_of_mul_le_mul_right key hpos

section Extreme

variable [Nonempty n]

/-- `λ_0 = λ_max`. -/
theorem lamK_zero (M : Matrix n n 𝕂) :
    lamK M ⟨0, Fintype.card_pos⟩ = lamMax M := by
  have h := isHermitian_hermPart M
  unfold lamK lamMax
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ ?_)
  · have := Finset.le_sup' h.eigenvalues (Finset.mem_univ (eigEquiv n ⟨0, Fintype.card_pos⟩))
    rwa [h.eigenvalues_eq_eigenvalues₀, Equiv.symm_apply_apply] at this
  · rw [h.eigenvalues_eq_eigenvalues₀]
    exact h.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))

/-- `λ_{n-1} = λ_min`. -/
theorem lamK_last (M : Matrix n n 𝕂) :
    lamK M ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = lamMin M := by
  have h := isHermitian_hermPart M
  unfold lamK lamMin
  refine le_antisymm (Finset.le_inf' _ _ fun j _ ↦ ?_) ?_
  · rw [h.eigenvalues_eq_eigenvalues₀]
    have := ((eigEquiv n).symm j).isLt
    exact h.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (by simp only; omega))
  · have := Finset.inf'_le h.eigenvalues
      (Finset.mem_univ (eigEquiv n ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩))
    rwa [h.eigenvalues_eq_eigenvalues₀, Equiv.symm_apply_apply] at this

/-- **Weyl's inequality (5.25), lower bound.** `λ_k(A) + λ_min(B) ≤ λ_k(A + B)`. -/
theorem lamK_add_lamMin_le (A B : Matrix n n 𝕂) (k : Fin (Fintype.card n)) :
    lamK A k + lamMin B ≤ lamK (A + B) k :=
  lamK_add_le_of_forall (fun v ↦ by
    have := lamMin_le_re_dotProduct B v
    rw [add_mulVec, dotProduct_add, map_add]; linarith) k

/-- **Weyl's inequality (5.25), upper bound.** `λ_k(A + B) ≤ λ_k(A) + λ_max(B)`. -/
theorem lamK_add_le_lamMax (A B : Matrix n n 𝕂) (k : Fin (Fintype.card n)) :
    lamK (A + B) k ≤ lamK A k + lamMax B := by
  have := lamK_add_le_of_forall (A := A + B) (B := A) (c := -lamMax B) (fun v ↦ by
    have := re_dotProduct_le_lamMax B v
    rw [add_mulVec, dotProduct_add, map_add]; linarith) k
  linarith

end Extreme

end TimeScale.Systems
