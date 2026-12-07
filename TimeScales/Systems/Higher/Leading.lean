/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Higher.Cauchy

/-!
# Equations with a leading coefficient (Bohner & Peterson, §5.5, Definition 5.94 through
Corollary 5.96)

With coefficients indexed by derivative order, `∑_{i=0}^n p_i y^{Δ^{n-i}} = 0` is written
`∑_{j=0}^n c_j y^{Δ^j} = 0` with `c_j = p_{n-j}`, so `c_n = p₀` is the leading coefficient.

## Main statements

* Definition 5.94: `TimeScale.Systems.IsPRegressive`, with the criterion `TimeScale.Systems.isPRegressive_iff`:
  `p₀ + ∑_{i=1}^n (-μ)^i p_i ≠ 0` on `T^κ`.
* Theorem 5.95 for equations with a leading coefficient: `TimeScale.Systems.IsPRegressive.deriv`.
* Corollary 5.96: `TimeScale.Systems.isPRegressive_iterate`.
-/

@[expose] public section
open Set Filter Topology

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale} {n : ℕ}

/-- `∑_{j=0}^n (-x)^{n-j} c_j`, i.e. `p₀ + ∑_{i=1}^n (-x)^i p_i` with `c_j = p_{n-j}`. -/
def pSum (n : ℕ) (x : ℝ) (c : ℕ → 𝕂) : 𝕂 :=
  ∑ j ∈ Finset.range (n + 1), (-(x : 𝕂)) ^ (n - j) * c j

/-- The coefficients `p_i / p₀` of the normalized equation. -/
noncomputable def normCoeff (n : ℕ) (c : ℕ → ℝ → 𝕂) (j : ℕ) (t : ℝ) : 𝕂 :=
  if j < n then c j t / c n t else 0

theorem regSum_normCoeff (c : ℕ → ℝ → 𝕂) (x : ℝ) {t : ℝ} (hc : c n t ≠ 0) :
    regSum n x (fun j ↦ normCoeff n c j t) = pSum n x (fun j ↦ c j t) / c n t := by
  rw [eq_div_iff hc, regSum, pSum, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
    add_mul, one_mul, Finset.sum_mul, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [normCoeff, Finset.mem_range.mp hj, ↓reduceIte]
  field_simp

/-- **Definition 5.94.** `∑_{i=0}^n p_i y^{Δ^{n-i}} = 0` with `p₀ ≠ 0` is regressive if the
normalized equation `y^{Δ^n} + ∑_{i=1}^n (p_i / p₀) y^{Δ^{n-i}} = 0` is. We require `p₀ ≠ 0` on
all of `T`. -/
def IsPRegressive (T : TimeScale) (n : ℕ) (c : ℕ → ℝ → 𝕂) : Prop :=
  (∀ t ∈ T, c n t ≠ 0) ∧ IsHRegressive T n (normCoeff n c)

/-- Regressivity only depends on the coefficients on `T`. -/
theorem IsHRegressive.congr {a b : ℕ → ℝ → 𝕂} (h : IsHRegressive T n a)
    (he : ∀ j < n, ∀ t ∈ T, a j t = b j t) : IsHRegressive T n b := by
  have hA : ∀ t ∈ T, companion n a t = companion n b t := fun t ht ↦ by
    ext i j
    simp only [companion, Matrix.of_apply, he j j.2 t ht]
  exact ⟨h.rdContinuous.congr hA, fun t ht ↦ by
    rw [← hA t (T.kappa_subset ht)]; exact h.isUnit t ht⟩

/-- A criterion for Definition 5.94: `p₀ + ∑_{i=1}^n (-μ)^i p_i ≠ 0` on `T^κ`. -/
theorem isPRegressive_iff {c : ℕ → ℝ → 𝕂} (hc : ∀ j < n, T.IsRdContinuous (c j))
    (hinv : T.IsRdContinuous fun t ↦ (c n t)⁻¹) (hcn : ∀ t ∈ T, c n t ≠ 0) :
    IsPRegressive T n c ↔ ∀ t ∈ T.kappa, pSum n (T.μ t) (fun j ↦ c j t) ≠ 0 := by
  have hrd : ∀ j, T.IsRdContinuous (normCoeff n c j) := by
    intro j
    by_cases hj : j < n
    · have e : normCoeff n c j = fun t ↦ c j t * (c n t)⁻¹ := by
        funext t; simp [normCoeff, hj, div_eq_mul_inv]
      rw [e]; exact (hc j hj).mul hinv
    · have e : normCoeff n c j = fun _ ↦ 0 := by funext t; simp [normCoeff, hj]
      rw [e]; exact isRdContinuous_const T (0 : 𝕂)
  unfold IsPRegressive
  rw [isHRegressive_iff hrd]
  refine ⟨fun h t ht ↦ ?_, fun h ↦ ⟨hcn, fun t ht ↦ ?_⟩⟩
  · have := h.2 t ht
    rw [regSum_normCoeff c _ (hcn t (T.kappa_subset ht))] at this
    exact fun h0 ↦ this (by rw [h0, zero_div])
  · rw [regSum_normCoeff c _ (hcn t (T.kappa_subset ht))]
    exact div_ne_zero (h t ht) (hcn t (T.kappa_subset ht))

/-- The computation in the proof of Theorem 5.95, for a leading coefficient:
`∑_{k=0}^{n+1} (-μ)^{n+1-k} ĉ_k = ∑_{j=0}^n (-μ)^{n-j} c_j`, where `ĉ_k = c_k^Δ + c_{k-1}^σ`. -/
theorem pSum_derivCoeff {c c' : ℕ → ℝ → 𝕂} {t : ℝ} (ht : t ∈ T.kappa)
    (hc : ∀ j ≤ n, T.HasDeltaDerivAt (c j) (c' j t) t) :
    pSum (n + 1) (T.μ t) (fun k ↦ derivCoeff T (n + 1) c c' k t) =
      pSum n (T.μ t) (fun k ↦ c k t) := by
  simp only [pSum]
  rw [sum_derivCoeff]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk := Finset.mem_range.mp hk
  rw [(hc k (by omega)).apply_sigma (T.kappa_subset ht), RCLike.real_smul_eq_coe_mul,
    show n + 1 - (k + 1) = n - k by omega, show n + 1 - k = (n - k) + 1 by omega, pow_succ]
  ring

/-- **Theorem 5.95** (with a leading coefficient). If the `p_i` have rd-continuous derivatives
and `∑ p_i y^{Δ^{n-i}} = 0` is regressive, then so is `(L y)^Δ = 0`, whose coefficients are
`ĉ_k = c_k^Δ + c_{k-1}^σ` (`TimeScale.Systems.derivCoeff`). -/
theorem IsPRegressive.deriv {c c' : ℕ → ℝ → 𝕂} (hc' : ∀ j ≤ n, T.IsRdContinuous (c' j))
    (hc : ∀ j ≤ n, ∀ t ∈ T.kappa, T.HasDeltaDerivAt (c j) (c' j t) t)
    (hreg : IsPRegressive T n c) : IsPRegressive T (n + 1) (derivCoeff T (n + 1) c c') := by
  have hcont : ∀ j ≤ n, ContinuousOn (c j) T := fun j hj ↦
    T.continuousOn_of_hasDeltaDerivAt (hc j hj)
  have hinv : T.IsRdContinuous fun t ↦ (c n t)⁻¹ :=
    .of_continuousOn ((hcont n le_rfl).inv₀ hreg.1)
  have hlead : ∀ t, derivCoeff T (n + 1) c c' (n + 1) t = c n (T.σ t) := fun t ↦ by
    simp [derivCoeff]
  have hlead' : ∀ t ∈ T, derivCoeff T (n + 1) c c' (n + 1) t ≠ 0 := fun t ht ↦ by
    rw [hlead]; exact hreg.1 _ (T.sigma_mem ht)
  have hrdk : ∀ k < n + 1, T.IsRdContinuous (derivCoeff T (n + 1) c c' k) := by
    intro k hk
    unfold derivCoeff
    refine IsRdContinuous.add ?_ ?_
    · simpa [hk] using hc' k (by omega)
    · by_cases hk0 : 0 < k
      · have h := (IsRdContinuous.of_continuousOn (hcont (k - 1) (by omega))).sigmaComp
        simp only [hk0, show k ≤ n + 1 by omega, and_self, ↓reduceIte]
        exact h
      · simpa [hk0] using isRdContinuous_const T (0 : 𝕂)
  have hinv' : T.IsRdContinuous fun t ↦ (derivCoeff T (n + 1) c c' (n + 1) t)⁻¹ := by
    simp only [hlead]
    exact hinv.sigmaComp
  refine (isPRegressive_iff hrdk hinv' hlead').mpr fun t ht ↦ ?_
  rw [pSum_derivCoeff ht fun j hj ↦ hc j hj t ht]
  exact (isPRegressive_iff (fun j hj ↦ .of_continuousOn (hcont j hj.le)) hinv hreg.1).mp hreg t ht

/-- Multiplying an equation by a nonvanishing function does not change regressivity. -/
theorem IsPRegressive.mul_left {c : ℕ → ℝ → 𝕂} (hreg : IsPRegressive T n c) {u : ℝ → 𝕂}
    (hu : ∀ t ∈ T, u t ≠ 0) : IsPRegressive T n (fun j t ↦ u t * c j t) :=
  ⟨fun t ht ↦ mul_ne_zero (hu t ht) (hreg.1 t ht), hreg.2.congr fun j hj t ht ↦ by
    simp only [normCoeff, hj, ↓reduceIte]
    rw [mul_div_mul_left _ _ (hu t ht)]⟩

/-- An equation of order `0`, `p₀ y = 0` with `p₀ ≠ 0`, is regressive. -/
theorem isPRegressive_zero {c : ℕ → ℝ → 𝕂} (hc : ∀ t ∈ T, c 0 t ≠ 0) : IsPRegressive T 0 c := by
  refine ⟨hc, (isHRegressive_iff fun j ↦ ?_).mpr fun t _ ↦ by simp [regSum]⟩
  have e : normCoeff 0 c j = fun _ ↦ 0 := by funext t; simp [normCoeff]
  rw [e]; exact isRdContinuous_const T (0 : 𝕂)

/-- **Corollary 5.96.** Let `u₁, u₂, … ≠ 0` and `L₁ y = u₁ y`, `L_{i+1} y = u_{i+1} (L_i y)^Δ`.
Here `C i` are the coefficients of `L_{i+1}` (an operator of order `i`) and `C' i` their
derivatives. If the coefficients of `L_1, …, L_n` have rd-continuous derivatives, then
`L_{n+1} y = 0` is regressive. -/
theorem isPRegressive_iterate {u : ℕ → ℝ → 𝕂} {C C' : ℕ → ℕ → ℝ → 𝕂} (n : ℕ)
    (hu : ∀ i ≤ n, ∀ t ∈ T, u i t ≠ 0) (hC0 : ∀ t, C 0 0 t = u 0 t)
    (hC : ∀ i < n, C (i + 1) = fun k t ↦ u (i + 1) t * derivCoeff T (i + 1) (C i) (C' i) k t)
    (hC' : ∀ i < n, ∀ j ≤ i, T.IsRdContinuous (C' i j))
    (hCd : ∀ i < n, ∀ j ≤ i, ∀ t ∈ T.kappa, T.HasDeltaDerivAt (C i j) (C' i j t) t) :
    IsPRegressive T n (C n) := by
  induction n with
  | zero => exact isPRegressive_zero fun t ht ↦ by rw [hC0]; exact hu 0 le_rfl t ht
  | succ n ih =>
    have h := ih (fun i hi ↦ hu i (by omega)) (fun i hi ↦ hC i (by omega))
      (fun i hi ↦ hC' i (by omega)) (fun i hi ↦ hCd i (by omega))
    rw [hC n n.lt_succ_self]
    exact (h.deriv (hC' n n.lt_succ_self) (hCd n n.lt_succ_self)).mul_left (hu (n + 1) le_rfl)

end TimeScale.Systems
