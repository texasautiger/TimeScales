/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Higher.Wronskian

/-!
# The Cauchy function and variation of constants (Bohner & Peterson, §5.5, third part)

## Main statements

* Theorem 5.95: `TimeScale.Systems.hasDeltaDerivAt_lOp`, `TimeScale.Systems.IsHRegressive.deriv`.
* Definition 5.114: `TimeScale.Systems.cauchyChain`, `TimeScale.Systems.isCauchyChain`.
* Theorem 5.116: `TimeScale.Systems.cauchyChain_eq`.
* Theorem 5.119: `TimeScale.Systems.variationOfConstants_higher`, `TimeScale.Systems.IsHSolutionF.eq_of_eq`.
-/

@[expose] public section
open Set Filter Topology Matrix

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale} {n : ℕ}

/-! ### Differentiating the equation (Theorem 5.95) -/

section Deriv

/-- The coefficients of `(L y)^Δ`: `â_k = a_k^Δ + a_{k-1}^σ` for `k ≤ n` (with `a_n^Δ = 0` and
`a_{-1} = 0`). -/
noncomputable def derivCoeff (T : TimeScale) (n : ℕ) (a a' : ℕ → ℝ → 𝕂) (k : ℕ) (t : ℝ) : 𝕂 :=
  (if k < n then a' k t else 0) + (if 0 < k ∧ k ≤ n then a (k - 1) (T.σ t) else 0)

theorem sum_derivCoeff (c : ℕ → 𝕂) (a a' : ℕ → ℝ → 𝕂) (t : ℝ) :
    ∑ k ∈ Finset.range (n + 1), c k * derivCoeff T n a a' k t =
      ∑ k ∈ Finset.range n, (c k * a' k t + c (k + 1) * a k (T.σ t)) := by
  simp only [derivCoeff, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun k ↦ c k * (if k < n then a' k t else 0)),
    Finset.sum_range_succ' (fun k ↦ c k * (if 0 < k ∧ k ≤ n then a (k - 1) (T.σ t) else 0))]
  simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero, false_and]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [Finset.mem_range.mp hk]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := Finset.mem_range.mp hk
    simp [show k + 1 ≤ n by omega]

/-- `(L y)^Δ = y^{Δ^{n+1}} + ∑_{k ≤ n} â_k y^{Δ^k}`. -/
theorem hasDeltaDerivAt_lOp {a a' D : ℕ → ℝ → 𝕂} {t : ℝ} (ht : t ∈ T.kappa)
    (ha : ∀ j < n, T.HasDeltaDerivAt (a j) (a' j t) t) (hD : IsDeltaChain T D (n + 1)) :
    T.HasDeltaDerivAt (lOp n a D) (lOp (n + 1) (derivCoeff T n a a') D t) t := by
  have htT := T.kappa_subset ht
  have h := (hD n n.lt_succ_self t ht).add (hasDeltaDerivAt_finset_sum (Finset.range n)
    fun j hj ↦ (ha j (Finset.mem_range.mp hj)).mul (hD j (by
      have := Finset.mem_range.mp hj; omega) t ht) htT)
  have e : lOp (n + 1) (derivCoeff T n a a') D t =
      D (n + 1) t + ∑ j ∈ Finset.range n, (a' j t * D j t + a j (T.σ t) * D (j + 1) t) := by
    rw [lOp, Finset.sum_congr rfl fun k _ ↦ mul_comm _ _, sum_derivCoeff]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [e]
  exact h

/-- `1 + ∑ (-μ)^k â_k = 1 + ∑ (-μ)^k a_k` (the computation in the proof of Theorem 5.95). -/
theorem regSum_derivCoeff {a a' : ℕ → ℝ → 𝕂} {t : ℝ} (ht : t ∈ T.kappa)
    (ha : ∀ j < n, T.HasDeltaDerivAt (a j) (a' j t) t) :
    regSum (n + 1) (T.μ t) (fun k ↦ derivCoeff T n a a' k t) =
      regSum n (T.μ t) (fun k ↦ a k t) := by
  simp only [regSum]
  rw [sum_derivCoeff]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk := Finset.mem_range.mp hk
  rw [(ha k hk).apply_sigma (T.kappa_subset ht), RCLike.real_smul_eq_coe_mul,
    show n + 1 - (k + 1) = n - k by omega, show n + 1 - k = (n - k) + 1 by omega, pow_succ]
  ring

/-- **Theorem 5.95.** If `p_i^Δ` exist and are rd-continuous and (5.85) is regressive, then
`(L y)^Δ = 0` is regressive. -/
theorem IsHRegressive.deriv {a a' : ℕ → ℝ → 𝕂} (ha' : ∀ j, T.IsRdContinuous (a' j))
    (ha : ∀ j < n, ∀ t ∈ T.kappa, T.HasDeltaDerivAt (a j) (a' j t) t)
    (hrd : ∀ j, T.IsRdContinuous (a j)) (hreg : IsHRegressive T n a) :
    IsHRegressive T (n + 1) (derivCoeff T n a a') := by
  have hcont : ∀ j < n, T.IsRdContinuous (a j) := fun j hj ↦
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt (ha j hj))
  have hrdc : ∀ k, T.IsRdContinuous (derivCoeff T n a a' k) := by
    intro k
    unfold derivCoeff
    refine IsRdContinuous.add ?_ ?_
    · by_cases hk : k < n
      · simpa [hk] using ha' k
      · simpa [hk] using isRdContinuous_const T (0 : 𝕂)
    · by_cases hk : 0 < k ∧ k ≤ n
      · simp only [hk, and_self, ↓reduceIte]
        exact (hcont (k - 1) (by omega)).sigmaComp
      · simp only [hk, ↓reduceIte]
        exact isRdContinuous_const T (0 : 𝕂)
  refine (isHRegressive_iff hrdc).mpr fun t ht ↦ ?_
  rw [regSum_derivCoeff ht fun j hj ↦ ha j hj t ht]
  exact (isHRegressive_iff hrd).mp hreg t ht

end Deriv

/-! ### Linear combinations of solutions -/

section Linear

theorem lOp_sum {ι : Type*} (s : Finset ι) (c : ι → 𝕂) (a : ℕ → ℝ → 𝕂) (Y : ι → ℕ → ℝ → 𝕂)
    (t : ℝ) : lOp n a (fun k t ↦ ∑ j ∈ s, c j * Y j k t) t = ∑ j ∈ s, c j * lOp n a (Y j) t := by
  simp only [lOp, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- A linear combination of solutions of (5.85) is a solution. -/
theorem isHSolution_sum {ι : Type*} (s : Finset ι) (c : ι → 𝕂) {a : ℕ → ℝ → 𝕂}
    {Y : ι → ℕ → ℝ → 𝕂} (hY : ∀ j ∈ s, IsHSolution T n a (Y j)) :
    IsHSolution T n a (fun k t ↦ ∑ j ∈ s, c j * Y j k t) := by
  refine ⟨fun k hk t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact hasDeltaDerivAt_finset_sum s fun j hj ↦ ((hY j hj).1 k hk t ht).const_mul (c j)
  · rw [lOp_sum]
    exact Finset.sum_eq_zero fun j hj ↦ by rw [(hY j hj).2 t ht, mul_zero]

end Linear

/-! ### The Cauchy function -/

section CauchyFn

/-- **Definition 5.114.** The Cauchy function `y(t, s)` of (5.85) (order `n + 1`), with its
derivatives in `t`: the solution of `L y = 0` with `y^{Δ^i}(σ(s), s) = 0` for `i < n` and
`y^{Δ^n}(σ(s), s) = 1`, given by the last column of `e_A(t, σ(s))`. -/
noncomputable def cauchyChain (T : TimeScale) (n : ℕ) (a : ℕ → ℝ → 𝕂) (s : ℝ) : ℕ → ℝ → 𝕂 :=
  chainOf (n + 1) a fun t ↦ mExp T (companion (n + 1) a) t (T.σ s) *ᵥ Pi.single (Fin.last n) 1

/-- **Definition 5.114.** `y(·, s)` solves (5.85) with the initial conditions of the Cauchy
function at `σ(s)`. -/
theorem isCauchyChain {a : ℕ → ℝ → 𝕂} (hreg : IsHRegressive T (n + 1) a) {s : ℝ} (hs : s ∈ T) :
    IsHSolution T (n + 1) a (cauchyChain T n a s) ∧
      ∀ k < n + 1, cauchyChain T n a s k (T.σ s) = if k = n then 1 else 0 := by
  refine ⟨((isMSolution_mExp hreg (T.sigma_mem hs)).mulVec _).isHSolution, fun k hk ↦ ?_⟩
  rw [cauchyChain, chainOf_of_lt hk, mExp_self hreg (T.sigma_mem hs), Matrix.one_mulVec]
  by_cases h : k = n
  · subst h
    have : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [this]
    simp
  · rw [Pi.single_eq_of_ne (fun e ↦ h (congrArg Fin.val e))]
    simp [h]

/-- Expanding `det` along the last row: `det (M with last row v) = ∑_j v_j C_j`. -/
theorem det_updateRow_last (M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) (v : Fin (n + 1) → 𝕂) :
    (M.updateRow (Fin.last n) v).det = ∑ j, v j * ((-1) ^ (n + (j : ℕ)) *
      (M.submatrix (Fin.last n).succAbove j.succAbove).det) := by
  rw [Matrix.det_succ_row _ (Fin.last n)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (M.updateRow (Fin.last n) v).submatrix (Fin.last n).succAbove j.succAbove =
      M.submatrix (Fin.last n).succAbove j.succAbove := by
    ext i k
    simp
  rw [hsub, Matrix.updateRow_self, Fin.val_last]
  ring

/-- **Theorem 5.116.** For a fundamental system `{y₁, …, y_{n+1}}` of a regressive equation
(5.85), the Cauchy function is `y(t, s) = W(σ(s), t) / W(σ(s))`, where `W(σ(s), t)` is the Wronskian
at `σ(s)` with last row replaced by `(y₁(t), …, y_{n+1}(t))` (and similarly for the derivatives
in `t`). -/
theorem cauchyChain_eq {a : ℕ → ℝ → 𝕂} (hreg : IsHRegressive T (n + 1) a)
    {Y : Fin (n + 1) → ℕ → ℝ → 𝕂} (hF : IsFundamentalSystem T (n + 1) a Y) {s : ℝ} (hs : s ∈ T) :
    ∀ k < n + 1, ∀ t ∈ T, cauchyChain T n a s k t =
      ((wronskMat (n + 1) Y (T.σ s)).updateRow (Fin.last n) (fun j ↦ Y j k t)).det /
        wronskian (n + 1) Y (T.σ s) := by
  have hσ := T.sigma_mem hs
  have hW := hF.wronskian_ne_zero hreg _ hσ
  set M := wronskMat (n + 1) Y (T.σ s)
  set c : Fin (n + 1) → 𝕂 := fun j ↦ (-1) ^ (n + (j : ℕ)) *
    (M.submatrix (Fin.last n).succAbove j.succAbove).det / wronskian (n + 1) Y (T.σ s)
  have hK : ∀ k t, ((M.updateRow (Fin.last n) (fun j ↦ Y j k t)).det /
      wronskian (n + 1) Y (T.σ s)) = ∑ j, c j * Y j k t := by
    intro k t
    rw [det_updateRow_last, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [c]; ring
  have hsol := isHSolution_sum Finset.univ c (fun j _ ↦ hF.1 j)
  have hinit : ∀ k < n + 1, cauchyChain T n a s k (T.σ s) = ∑ j, c j * Y j k (T.σ s) := by
    intro k hk
    rw [(isCauchyChain hreg hs).2 k hk, ← hK]
    by_cases h : k = n
    · subst h
      have : M.updateRow (Fin.last k) (fun j ↦ Y j k (T.σ s)) = M := by
        ext i j
        by_cases hi : i = Fin.last k
        · subst hi; simp [M, wronskMat]
        · simp [Matrix.updateRow_ne hi]
      rw [this]
      simp only [↓reduceIte]
      exact (div_self hW).symm
    · simp only [h, ↓reduceIte]
      rw [Matrix.det_zero_of_row_eq (i := ⟨k, hk⟩) (j := Fin.last n)
        (fun e ↦ h (congrArg Fin.val e)), zero_div]
      rw [Matrix.updateRow_self, Matrix.updateRow_ne (fun e ↦ h (congrArg Fin.val e))]
      rfl
  intro k hk t ht
  rw [hK]
  exact (isCauchyChain hreg hs).1.eq_of_eq hreg hsol hσ hinit k hk t ht

end CauchyFn

/-! ### Variation of constants (Theorem 5.119) -/

section VOC

/-- The `Δ`-integral of a vector-valued function, componentwise. -/
theorem deltaIntegral_apply {m : Type*} [Fintype m] {g : ℝ → m → 𝕂} (hg : T.IsRdContinuous g)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (i : m) :
    T.deltaIntegral g a b i = T.deltaIntegral (fun r ↦ g r i) a b := by
  let : MeasurableSpace (m → 𝕂) := borel _
  have : BorelSpace (m → 𝕂) := ⟨rfl⟩
  let L : (m → 𝕂) →L[ℝ] 𝕂 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ 𝕂) i
  have key : ∀ {c d : ℝ}, c ∈ T → d ∈ T →
      (∫ r in Ico c d, g r ∂T.deltaMeasure) i = ∫ r in Ico c d, g r i ∂T.deltaMeasure :=
    fun hc hd ↦ (L.integral_comp_comm (hg.integrableOn_Ico hc hd)).symm
  rcases le_total a b with hab | hba
  · rw [T.deltaIntegral_of_le _ hab, T.deltaIntegral_of_le _ hab, key ha hb]
  · rw [T.deltaIntegral_symm _ b a, T.deltaIntegral_symm (fun r ↦ g r i) b a,
      T.deltaIntegral_of_le _ hba, T.deltaIntegral_of_le _ hba, Pi.neg_apply, key hb ha]

/-- `y` solves the nonhomogeneous equation (5.92) `L y = f(t)` on `T^κ`. -/
def IsHSolutionF (T : TimeScale) (n : ℕ) (a : ℕ → ℝ → 𝕂) (f : ℝ → 𝕂) (D : ℕ → ℝ → 𝕂) : Prop :=
  IsDeltaChain T D n ∧ ∀ t ∈ T.kappa, lOp n a D t = f t

/-- The forcing term `b = (0, …, 0, f)` of the system form of (5.92). -/
def forcing (n : ℕ) (f : ℝ → 𝕂) (t : ℝ) : Fin (n + 1) → 𝕂 := f t • Pi.single (Fin.last n) 1

/-- The chain recovered from a solution `z` of `z^Δ = A z + (0, …, 0, f)`. -/
def chainOfF (n : ℕ) (a : ℕ → ℝ → 𝕂) (f : ℝ → 𝕂) (z : ℝ → Fin n → 𝕂) (k : ℕ) (t : ℝ) : 𝕂 :=
  if h : k < n then z t ⟨k, h⟩ else f t - ∑ j : Fin n, a j t * z t j

theorem IsVSolution.isHSolutionF {a : ℕ → ℝ → 𝕂} {f : ℝ → 𝕂} {z : ℝ → Fin (n + 1) → 𝕂}
    (hz : IsVSolution T (companion (n + 1) a) (forcing n f) z) :
    IsHSolutionF T (n + 1) a f (chainOfF (n + 1) a f z) := by
  refine ⟨fun k hk t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hd := (hasDeltaDerivAt_pi.mp (hz t ht)) ⟨k, hk⟩
    have hfun : chainOfF (n + 1) a f z k = fun s ↦ z s ⟨k, hk⟩ := by
      funext s; simp [chainOfF, hk]
    rw [hfun]
    by_cases hi : k + 1 < n + 1
    · rw [Pi.add_apply, companion_mulVec_of_lt a t _ (i := ⟨k, hk⟩) hi] at hd
      have hne : (⟨k, hk⟩ : Fin (n + 1)) ≠ Fin.last n := fun e ↦ by
        have := congrArg Fin.val e; simp at this; omega
      simpa [chainOfF, hi, forcing, Pi.single_eq_of_ne hne] using hd
    · have hi' : k + 1 = n + 1 := by omega
      have hl : (⟨k, hk⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
      rw [Pi.add_apply, companion_mulVec_of_eq a t _ (i := ⟨k, hk⟩) hi'] at hd
      rw [hl] at hd
      rw [hl]
      simpa [chainOfF, hi, forcing, sub_eq_add_neg, add_comm] using hd
  · simp only [lOp, chainOfF, lt_irrefl, dite_false]
    rw [Finset.sum_range (fun j ↦ a j t * (if h : j < n + 1 then z t ⟨j, h⟩ else _))]
    simp [Fin.is_le]

theorem IsHSolutionF.isVSolution {a : ℕ → ℝ → 𝕂} {f : ℝ → 𝕂} {D : ℕ → ℝ → 𝕂}
    (h : IsHSolutionF T (n + 1) a f D) :
    IsVSolution T (companion (n + 1) a) (forcing n f) (chainVec (n + 1) D) := by
  intro t ht
  rw [hasDeltaDerivAt_pi]
  intro i
  have hd : T.HasDeltaDerivAt (D i) (D (i + 1) t) t := h.1 i i.2 t ht
  by_cases hi : (i : ℕ) + 1 < n + 1
  · have hne : i ≠ Fin.last n := fun e ↦ by rw [e] at hi; simp at hi
    simp only [Pi.add_apply, companion_mulVec_of_lt a t _ hi, forcing, Pi.smul_apply,
      Pi.single_eq_of_ne hne, smul_zero, add_zero]
    exact hd
  · have hi' : (i : ℕ) + 1 = n + 1 := by omega
    have hl : i = Fin.last n := Fin.ext (by simp; omega)
    have hL := h.2 t ht
    rw [lOp, ← Fin.sum_univ_eq_sum_range (fun j ↦ a j t * D j t)] at hL
    have hfo : forcing n f t i = f t := by simp [forcing, hl]
    rw [Pi.add_apply, companion_mulVec_of_eq a t _ hi', hfo]
    rw [show D (i + 1) t = -∑ j : Fin (n + 1), a j t * D j t + f t by
      rw [hi', ← hL]; ring] at hd
    simpa [chainVec] using hd

theorem isRdContinuous_forcing {f : ℝ → 𝕂} (hf : T.IsRdContinuous f) :
    T.IsRdContinuous (forcing n f) :=
  hf.smul (isRdContinuous_const T _)

/-- **Theorem 5.119 (Variation of Constants).** For a regressive equation (5.85) of order
`n + 1` and rd-continuous `f`, the initial value problem `L y = f(t)`, `y^{Δ^i}(t₀) = 0`
(`0 ≤ i ≤ n`) has the solution `y(t) = ∫_{t₀}^t y(t, s) f(s) Δs`, where `y(t, s)` is the Cauchy
function. -/
theorem variationOfConstants_higher {a : ℕ → ℝ → 𝕂} (hreg : IsHRegressive T (n + 1) a)
    {f : ℝ → 𝕂} (hf : T.IsRdContinuous f) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ∃ D, IsHSolutionF T (n + 1) a f D ∧ (∀ k < n + 1, D k t₀ = 0) ∧
      ∀ t ∈ T, D 0 t = T.deltaIntegral (fun s ↦ cauchyChain T n a s 0 t * f s) t₀ t := by
  obtain ⟨hz, hz0⟩ := variationOfConstants_isVSolution hreg (isRdContinuous_forcing hf) ht₀ 0
  refine ⟨_, hz.isHSolutionF, fun k hk ↦ ?_, fun t ht ↦ ?_⟩
  · simp [chainOfF, hk, hz0]
  · have hrd := rd_mExp_sigma_mulVec hreg (isRdContinuous_forcing (n := n) hf) ht
    simp only [chainOfF, Nat.zero_lt_succ, dite_true, variationOfConstants, Matrix.mulVec_zero,
      zero_add]
    rw [deltaIntegral_apply hrd ht₀ ht]
    congr 1
    funext τ
    simp only [cauchyChain, chainOf_of_lt (Nat.zero_lt_succ n), forcing, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul]
    ring

/-- **Corollary 5.90** for (5.92): two solutions of `L y = f(t)` with the same initial values
agree on `T`. Together with `TimeScale.Systems.variationOfConstants_higher`, the solution of the initial value
problem in Theorem 5.119 is unique. -/
theorem IsHSolutionF.eq_of_eq {a : ℕ → ℝ → 𝕂} (hreg : IsHRegressive T (n + 1) a) {f : ℝ → 𝕂}
    (hf : T.IsRdContinuous f) {D E : ℕ → ℝ → 𝕂} (hD : IsHSolutionF T (n + 1) a f D)
    (hE : IsHSolutionF T (n + 1) a f E) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (h : ∀ k < n + 1, D k t₀ = E k t₀) : ∀ k < n + 1, ∀ t ∈ T, D k t = E k t := by
  have := IsVSolution.eq_of_eq hreg (isRdContinuous_forcing hf) hD.isVSolution hE.isVSolution ht₀
    (funext fun k ↦ h k k.2)
  exact fun k hk t ht ↦ congrFun (this t ht) ⟨k, hk⟩

end VOC

end TimeScale.Systems
