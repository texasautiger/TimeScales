/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Asymptotic.Transform

/-!
# The explicit `Q` of Theorem 5.83 solves (5.74) (Bohner & Peterson, §5.4)

For `i ≠ j` let `w_ji = e_{λ_i ⊖ λ_j}(·, t₀)` (`TimeScale.Systems.levW T lam t₀ j i`) and
`g_ij(τ) = v_ij(τ) / ((1 + μ(τ) λ_j(τ)) w_ji(σ(τ)))`. The book defines
`q_ij(t) = w_ji(t) ∫_{t₀}^t g_ij(τ) Δτ` in case (5.71) and
`q_ij(t) = -w_ji(t) ∫_t^∞ g_ij(τ) Δτ` in case (5.72), and `q_ii = 0`.

## Main statements

* `TimeScale.Systems.hasDeltaDerivAt_levW_mul`: the product-rule computation in the proof of Theorem 5.83,
  `(w_ji F)^Δ = v_ij + λ_i q_ij - λ_j q_ij^σ` whenever `F^Δ = g_ij`.
* `TimeScale.Systems.hasDeltaDerivAt_qEntry_Ico`, `TimeScale.Systems.hasDeltaDerivAt_qEntry_Ici`: the two cases.
* `TimeScale.Systems.hasMDerivAt_qMat`: `Q` solves (5.74), `Q^Δ = V - diag V + Λ Q - Q^σ Λ`.
-/

@[expose] public section
open Set Filter Topology MeasureTheory Matrix

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n]
variable {T : TimeScale} {lam : n → ℝ → 𝕂} {t₀ : ℝ}

/-- The integrand `g_ij(τ) = v_ij(τ) / ((1 + μ(τ) λ_j(τ)) w_ji(σ(τ)))` of Theorem 5.83. -/
noncomputable def qKernel (T : TimeScale) (lam : n → ℝ → 𝕂) (t₀ : ℝ) (V : ℝ → Matrix n n 𝕂)
    (i j : n) (τ : ℝ) : 𝕂 :=
  V τ i j / ((1 + T.μ τ • lam j τ) * levW T lam t₀ j i (T.σ τ))

omit [Fintype n] [DecidableEq n] in
theorem levW_ne_zero (hlam : ∀ k, T.IsRegressive (lam k)) (ht₀ : t₀ ∈ T) (i j : n) {t : ℝ}
    (ht : t ∈ T) : levW T lam t₀ j i t ≠ 0 :=
  sExp_ne_zero ((hlam i).circleSub (hlam j)) ht₀ ht

omit [Fintype n] [DecidableEq n] in
theorem continuousOn_levW (hlam : ∀ k, T.IsRegressive (lam k)) (ht₀ : t₀ ∈ T) (i j : n) :
    ContinuousOn (levW T lam t₀ j i) T :=
  T.continuousOn_of_hasDeltaDerivAt fun _ ht ↦
    hasDeltaDerivAt_sExp ((hlam i).circleSub (hlam j)) ht₀ ht

omit [DecidableEq n] in
theorem isRdContinuous_qKernel (hlam : ∀ k, T.IsRegressive (lam k)) (ht₀ : t₀ ∈ T)
    {V : ℝ → Matrix n n 𝕂} (hV : T.IsRdContinuous V) (i j : n) :
    T.IsRdContinuous (qKernel T lam t₀ V i j) := by
  have hw : T.IsRdContinuous fun τ ↦ (levW T lam t₀ j i τ)⁻¹ :=
    .of_continuousOn ((continuousOn_levW hlam ht₀ i j).inv₀ fun t ht ↦
      levW_ne_zero hlam ht₀ i j ht)
  refine (((isRdContinuous_matrix_iff.mp hV i j).mul (rd_inv_one_add_mu (hlam j))).mul
    hw.sigmaComp).congr fun τ hτ ↦ ?_
  simp only [qKernel, TimeScale.sigmaComp, div_eq_mul_inv, mul_inv, mul_assoc]

omit [Fintype n] [DecidableEq n] in
/-- **The product-rule step of Theorem 5.83.** If `F^Δ(t) = g_ij(t)`, then `q = w_ji F` satisfies
`q^Δ(t) = v_ij(t) + λ_i(t) q(t) - λ_j(t) q(σ(t))`. -/
theorem hasDeltaDerivAt_levW_mul (hlam : ∀ k, T.IsRegressive (lam k)) (ht₀ : t₀ ∈ T)
    {V : ℝ → Matrix n n 𝕂} (i j : n) {F : ℝ → 𝕂} {t : ℝ} (ht : t ∈ T.kappa)
    (hF : T.HasDeltaDerivAt F (qKernel T lam t₀ V i j t) t) :
    T.HasDeltaDerivAt (fun s ↦ levW T lam t₀ j i s * F s)
      (V t i j + lam i t * (levW T lam t₀ j i t * F t) -
        lam j t * (levW T lam t₀ j i (T.σ t) * F (T.σ t))) t := by
  have htT := T.kappa_subset ht
  have hp := (hlam i).circleSub (hlam j)
  have hw := hasDeltaDerivAt_sExp hp ht₀ ht
  have hq := hw.mul hF htT
  have hb := (hlam j).one_add_mu_smul_ne_zero htT
  have hwσ := levW_ne_zero hlam ht₀ i j (T.sigma_mem htT)
  have hFσ := hF.apply_sigma htT
  have hwσ' := sExp_sigma hp ht₀ htT
  suffices hD : V t i j + lam i t * (levW T lam t₀ j i t * F t) -
      lam j t * (levW T lam t₀ j i (T.σ t) * F (T.σ t)) =
      T.circleSub (lam i) (lam j) t * sExp T (T.circleSub (lam i) (lam j)) t t₀ * F t +
        sExp T (T.circleSub (lam i) (lam j)) (T.σ t) t₀ * qKernel T lam t₀ V i j t by
    rw [hD]; exact hq
  change sExp T (T.circleSub (lam i) (lam j)) (T.σ t) t₀ ≠ 0 at hwσ
  simp only [levW]
  rw [hFσ]
  simp only [qKernel, levW]
  rw [hwσ'] at hwσ ⊢
  rw [T.circleSub_apply _ _ hb] at hwσ ⊢
  generalize sExp T (T.circleSub (lam i) (lam j)) t t₀ = W at hwσ ⊢
  simp only [RCLike.real_smul_eq_coe_mul] at hb hwσ ⊢
  rw [show 1 + (T.μ t : 𝕂) * ((lam i t - lam j t) / (1 + (T.μ t : 𝕂) * lam j t)) =
    (1 + (T.μ t : 𝕂) * lam i t) / (1 + (T.μ t : 𝕂) * lam j t) by field_simp; ring] at hwσ ⊢
  have hW : W ≠ 0 := right_ne_zero_of_mul hwσ
  have hd : 1 + (T.μ t : 𝕂) * lam i t ≠ 0 := by
    intro h; apply hwσ; rw [h, zero_div, zero_mul]
  generalize (T.μ t : 𝕂) = m at *
  generalize lam i t = a at *
  generalize lam j t = b at *
  generalize V t i j = v
  generalize F t = f
  rw [div_mul_eq_mul_div, mul_div_assoc] at *
  have hd' : 1 + a * m ≠ 0 := by rwa [mul_comm]
  have hb' : 1 + b * m ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

omit [DecidableEq n] in
/-- **Theorem 5.83, case (5.71).** `q_ij(t) = w_ji(t) ∫_{t₀}^t g_ij(τ) Δτ` satisfies
`q_ij^Δ = v_ij + λ_i q_ij - λ_j q_ij^σ`. -/
theorem hasDeltaDerivAt_qEntry_Ico (hlam : ∀ k, T.IsRegressive (lam k)) (ht₀ : t₀ ∈ T)
    {V : ℝ → Matrix n n 𝕂} (hV : T.IsRdContinuous V) (i j : n) {t : ℝ} (ht : t ∈ T.kappa) :
    let q := fun s ↦ levW T lam t₀ j i s * T.deltaIntegral (qKernel T lam t₀ V i j) t₀ s
    T.HasDeltaDerivAt q (V t i j + lam i t * q t - lam j t * q (T.σ t)) t :=
  hasDeltaDerivAt_levW_mul hlam ht₀ i j ht
    (T.hasDeltaDerivAt_deltaIntegral (isRdContinuous_qKernel hlam ht₀ hV i j) ht₀
      (T.kappa_subset ht))

omit [DecidableEq n] in
/-- **Theorem 5.83, case (5.72).** If `g_ij` is integrable on `[t₀, ∞)`, then
`q_ij(t) = -w_ji(t) ∫_t^∞ g_ij(τ) Δτ` satisfies `q_ij^Δ = v_ij + λ_i q_ij - λ_j q_ij^σ`. -/
theorem hasDeltaDerivAt_qEntry_Ici (hlam : ∀ k, T.IsRegressive (lam k)) (ht₀ : t₀ ∈ T)
    {V : ℝ → Matrix n n 𝕂} (hV : T.IsRdContinuous V) (i j : n)
    (hi : IntegrableOn (qKernel T lam t₀ V i j) (Ici t₀) T.deltaMeasure) {t : ℝ}
    (ht : t ∈ T.kappa) :
    let q := fun s ↦ levW T lam t₀ j i s * -T.deltaIntegralIci (qKernel T lam t₀ V i j) s
    T.HasDeltaDerivAt q (V t i j + lam i t * q t - lam j t * q (T.σ t)) t := by
  have h := (hasDeltaDerivAt_deltaIntegralIci (isRdContinuous_qKernel hlam ht₀ hV i j) ht₀
    (T.kappa_subset ht) hi).neg
  rw [neg_neg] at h
  exact hasDeltaDerivAt_levW_mul hlam ht₀ i j ht h

/-- The matrix `Q` with `q_ii = 0` and `q_ij = w_ji F_ij` for `i ≠ j`. -/
noncomputable def qMat (T : TimeScale) (lam : n → ℝ → 𝕂) (t₀ : ℝ) (F : n → n → ℝ → 𝕂)
    (t : ℝ) : Matrix n n 𝕂 :=
  Matrix.of fun i j ↦ if i = j then 0 else levW T lam t₀ j i t * F i j t

/-- **(5.74) for the explicit `Q` of Theorem 5.83.** If `F_ij^Δ = g_ij` for every `i ≠ j` (with
`F_ij = ∫_{t₀}^t g_ij` in case (5.71) and `F_ij = -∫_t^∞ g_ij` in case (5.72)), then
`Q^Δ = V - diag V + Λ Q - Q^σ Λ`. -/
theorem hasMDerivAt_qMat (hlam : ∀ k, T.IsRegressive (lam k)) (ht₀ : t₀ ∈ T)
    {V : ℝ → Matrix n n 𝕂} {F : n → n → ℝ → 𝕂} {t : ℝ} (ht : t ∈ T.kappa)
    (hF : ∀ i j, i ≠ j → T.HasDeltaDerivAt (F i j) (qKernel T lam t₀ V i j t) t) :
    HasMDerivAt T (qMat T lam t₀ F) (V t - diagonal (fun k ↦ V t k k) +
      diagonal (fun k ↦ lam k t) * qMat T lam t₀ F t -
      qMat T lam t₀ F (T.σ t) * diagonal (fun k ↦ lam k t)) t := by
  intro i j
  by_cases hij : i = j
  · subst hij
    simpa [qMat] using T.hasDeltaDerivAt_const (0 : 𝕂) t
  · simpa [qMat, hij, diagonal_mul, mul_diagonal, diagonal_apply_ne _ hij, mul_comm] using
      hasDeltaDerivAt_levW_mul hlam ht₀ i j ht (hF i j hij)

/-! ### Theorem 5.83 -/

section Assembly

variable {p q : ℝ}

/-- The kernel `K(t, τ) = w_ji(t) / w_ji(σ(τ))` of the Hölder estimates in Theorem 5.83. -/
noncomputable def qHolderKernel (T : TimeScale) (lam : n → ℝ → 𝕂) (t₀ : ℝ) (i j : n)
    (t τ : ℝ) : 𝕂 :=
  levW T lam t₀ j i t / levW T lam t₀ j i (T.σ τ)

omit [Fintype n] [DecidableEq n] in
theorem mul_qKernel (V : ℝ → Matrix n n 𝕂) (i j : n) (t τ : ℝ) :
    levW T lam t₀ j i t * qKernel T lam t₀ V i j τ =
      qHolderKernel T lam t₀ i j t τ * (V τ i j / (1 + T.μ τ • lam j τ)) := by
  simp only [qKernel, qHolderKernel, div_eq_mul_inv, mul_inv]
  ring

/-- **Theorem 5.83.** Let `p, q > 1` be Hölder conjugate, assume (5.70), and let `A i j` say that
the pair `(i, j)` satisfies (5.71); the other pairs satisfy (5.72) (with a bound `C` that is
uniform in `t`, see note 61). Define `Q` as in the book: `q_ii = 0`,
`q_ij(t) = w_ji(t) ∫_{t₀}^t g_ij` under (5.71) and `q_ij(t) = -w_ji(t) ∫_t^∞ g_ij` under (5.72).
If `Λ + diag V` satisfies the dichotomy condition and `V Q - Q^σ diag V` and `R` satisfy the growth
condition with respect to it, then `X^Δ = [Λ(t) + V(t) + R(t)] X` has a solution
`X(t) = [I + o(1)] e_{Λ + diag V}(t, t₀)`. -/
theorem hartmanWintner (hpq : p.HolderConjugate q) (hlam : ∀ k, T.IsRegressive (lam k))
    {V R : ℝ → Matrix n n 𝕂} (hV : T.IsRdContinuous V) (hR : T.IsRdContinuous R)
    (ht₀ : t₀ ∈ T) (hT : ¬BddAbove (T : Set ℝ))
    (hlam' : ∀ k, T.IsRegressive (fun t ↦ lam k t + V t k k))
    (h570 : ∀ i j, i ≠ j → MemLp (fun τ ↦ V τ i j / (1 + T.μ τ • lam j τ)) (ENNReal.ofReal p)
      (T.deltaMeasure.restrict (Ici t₀)))
    (A : n → n → Prop) [DecidableRel A]
    (h571 : ∀ i j, i ≠ j → A i j →
      (∀ᶠ t in atTop, MemLp (qHolderKernel T lam t₀ i j t) (ENNReal.ofReal q)
        (T.deltaMeasure.restrict (Ico t₀ t))) ∧
      Tendsto (fun t ↦ ∫ τ in Ico t₀ t, ‖qHolderKernel T lam t₀ i j t τ‖ ^ q ∂T.deltaMeasure)
        atTop (𝓝 0))
    (h572 : ∀ i j, i ≠ j → ¬A i j → ∃ C : ℝ,
      (∀ᶠ t in atTop, MemLp (qHolderKernel T lam t₀ i j t) (ENNReal.ofReal q)
        (T.deltaMeasure.restrict (Ici t))) ∧
      (∀ᶠ t in atTop, ∫ τ in Ici t, ‖qHolderKernel T lam t₀ i j t τ‖ ^ q ∂T.deltaMeasure ≤ C) ∧
      IntegrableOn (qKernel T lam t₀ V i j) (Ici t₀) T.deltaMeasure)
    (hdich : LevinsonDichotomy T (fun k t ↦ lam k t + V t k k) t₀)
    (hSg : GrowthCondition T (fun k t ↦ lam k t + V t k k)
      (fun t ↦ V t * qMat T lam t₀ (fun i j t ↦ if A i j then
          T.deltaIntegral (qKernel T lam t₀ V i j) t₀ t
        else -T.deltaIntegralIci (qKernel T lam t₀ V i j) t) t -
        qMat T lam t₀ (fun i j t ↦ if A i j then
          T.deltaIntegral (qKernel T lam t₀ V i j) t₀ t
        else -T.deltaIntegralIci (qKernel T lam t₀ V i j) t) (T.σ t) *
          diagonal (fun k ↦ V t k k)) t₀)
    (hRg : GrowthCondition T (fun k t ↦ lam k t + V t k k) R t₀) :
    ∃ W : ℝ → Matrix n n 𝕂,
      (∀ᶠ t in atTop ⊓ 𝓟 (T : Set ℝ),
        HasMDerivAt T (fun r ↦ W r * mExp T (fun r ↦ diagonal fun k ↦ lam k r + V r k k) r t₀)
          ((diagonal (fun k ↦ lam k t) + V t + R t) *
            (W t * mExp T (fun r ↦ diagonal fun k ↦ lam k r + V r k k) t t₀)) t) ∧
      Tendsto W (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 1) := by
  set F : n → n → ℝ → 𝕂 := fun i j t ↦ if A i j then
    T.deltaIntegral (qKernel T lam t₀ V i j) t₀ t
    else -T.deltaIntegralIci (qKernel T lam t₀ V i j) t
  refine exists_asymp_of_holder hlam' hV hR ht₀ hT (fun t ht ↦ ?_) ?_ hdich hSg hRg
  · -- (5.74)
    have htκ := mem_kappa_of_not_bddAbove hT ht
    refine hasMDerivAt_qMat hlam ht₀ htκ fun i j hij ↦ ?_
    have hg := isRdContinuous_qKernel hlam ht₀ hV i j
    by_cases hA : A i j
    · have e : F i j = fun s ↦ T.deltaIntegral (qKernel T lam t₀ V i j) t₀ s := by
        funext s; simp [F, hA]
      rw [e]
      exact T.hasDeltaDerivAt_deltaIntegral hg ht₀ ht
    · have e : F i j = fun s ↦ -T.deltaIntegralIci (qKernel T lam t₀ V i j) s := by
        funext s; simp [F, hA]
      rw [e]
      obtain ⟨-, -, -, hi⟩ := h572 i j hij hA
      simpa using (hasDeltaDerivAt_deltaIntegralIci hg ht₀ ht hi).neg
  · -- `Q → 0`
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    by_cases hij : i = j
    · simpa [qMat, hij] using tendsto_const_nhds
    by_cases hA : A i j
    · obtain ⟨hK, hK0⟩ := h571 i j hij hA
      have h := (tendsto_holder_Ico hpq (h570 i j hij) hK hK0).mono_left
        (inf_le_left : atTop ⊓ 𝓟 (T : Set ℝ) ≤ atTop)
      refine h.congr' ?_
      filter_upwards [(eventually_ge_atTop t₀).filter_mono inf_le_left] with t ht
      simp only [qMat, Matrix.of_apply, hij, ↓reduceIte, F, hA,
        T.deltaIntegral_of_le _ ht]
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ico fun τ _ ↦ (mul_qKernel V i j t τ).symm
    · obtain ⟨C, hK, hC, -⟩ := h572 i j hij hA
      have h := ((tendsto_holder_Ici hpq (h570 i j hij) hK hC).neg.mono_left
        (inf_le_left : atTop ⊓ 𝓟 (T : Set ℝ) ≤ atTop))
      rw [neg_zero] at h
      refine h.congr fun t ↦ ?_
      simp only [qMat, Matrix.of_apply, hij, ↓reduceIte, F, hA, deltaIntegralIci, mul_neg]
      rw [← integral_const_mul]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ (mul_qKernel V i j t τ).symm

end Assembly

end TimeScale.Systems
