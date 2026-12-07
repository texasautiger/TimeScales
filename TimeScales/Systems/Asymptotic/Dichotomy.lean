/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Asymptotic.IntegralIci
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Bounded solutions of perturbed systems (Bohner & Peterson, §5.4, first part)

We compare bounded solutions of `y^Δ = A(t) y + b(t)` (5.42) and of its perturbation
`x^Δ = A(t) x + b(t) + f(t, x)` (5.43) on `[t₁, ∞)`, under the dichotomy condition (5.47).

## Main definitions

* `TimeScale.Systems.IsDichotomy` : the dichotomy condition (5.47) with supplementary projections (5.56).
* `TimeScale.Systems.PerturbationHyp` : the standing hypotheses (5.41), (5.45)–(5.47).
* `TimeScale.Systems.dichOp` : the operator `T` of (5.48).

## Main statements

* Lemma 5.72: `TimeScale.Systems.hasDeltaDerivAt_dichOp`.
* Theorem 5.73: `TimeScale.Systems.isSolFrom_sub_dichOp`, `TimeScale.Systems.exists_isSolFrom_add_dichOp`,
  `TimeScale.Systems.norm_sub_le_of_sub_dichOp`, `TimeScale.Systems.norm_sub_dichOp_le`,
  `TimeScale.Systems.eqOn_of_eq_add_dichOp`, `TimeScale.Systems.tendsto_dichOp`.

## Implementation notes

Norms on `n → 𝕂` are sup norms, and the matrix bounds of (5.47) are stated as operator bounds
`‖M v‖ ≤ K ‖v‖`. The dichotomy is assumed for `s = t` as well (the book's strict inequalities
leave the value `σ(τ) = t` uncovered in the estimates of the proof).

The operator `T` evaluates `x` at `max(τ, t₁)`, so `T x` only depends on `x` on `[t₁, ∞)` and
Lemma 5.72 holds on all of `T`. The correspondence of Theorem 5.73 is proved on `[t₁, ∞)`; see
the formalization notes for why the extension to `[t₀, t₁]` is not attempted.
-/

@[expose] public section
open Set Filter Topology MeasureTheory Matrix
open scoped BoundedContinuousFunction

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n]
variable {T : TimeScale}

omit [DecidableEq n] in
/-- Every matrix acts as a bounded operator on `n → 𝕂`. -/
theorem exists_norm_mulVec_le (M : Matrix n n 𝕂) : ∃ C, 0 ≤ C ∧ ∀ v, ‖M *ᵥ v‖ ≤ C * ‖v‖ :=
  ⟨‖mulVecCLM M‖, norm_nonneg _, fun v ↦ (mulVecCLM M).le_opNorm v⟩

/-! ### The dichotomy condition -/

/-- **Condition (5.47)** with supplementary projections (Remark 5.74, (5.56)): with
`e_A(t) = e_A(t, t₀)`, `|e_A(t) P₁ e_A⁻¹(s)| ≤ K` for `t₀ ≤ s ≤ t` and
`|e_A(t) P₂ e_A⁻¹(s)| ≤ K` for `t₀ ≤ t ≤ s`. Only `P₁ + P₂ = I` of (5.56) is needed. -/
structure IsDichotomy (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (P₁ P₂ : Matrix n n 𝕂)
    (t₀ K : ℝ) : Prop where
  add_eq_one : P₁ + P₂ = 1
  K_nonneg : 0 ≤ K
  bound₁ : ∀ s ∈ T, ∀ t ∈ T, t₀ ≤ s → s ≤ t → ∀ v : n → 𝕂,
    ‖(mExp T A t t₀ * P₁ * mExp T A t₀ s) *ᵥ v‖ ≤ K * ‖v‖
  bound₂ : ∀ s ∈ T, ∀ t ∈ T, t₀ ≤ t → t ≤ s → ∀ v : n → 𝕂,
    ‖(mExp T A t t₀ * P₂ * mExp T A t₀ s) *ᵥ v‖ ≤ K * ‖v‖

/-- **Remark 5.74.** A projection `P₁` and `P₂ = I - P₁` satisfy (5.56). -/
theorem supplementary_of_idempotent {P₁ : Matrix n n 𝕂} (h : P₁ * P₁ = P₁) :
    (1 - P₁) * (1 - P₁) = 1 - P₁ ∧ P₁ + (1 - P₁) = 1 ∧ P₁ * (1 - P₁) = 0 ∧
      (1 - P₁) * P₁ = 0 := by
  refine ⟨?_, by abel, ?_, ?_⟩
  · rw [sub_mul, mul_sub, mul_sub, h]; simp
  · rw [mul_sub, h]; simp
  · rw [sub_mul, h]; simp

/-! ### The operator `T` of (5.48) -/

section Operator

variable {A : ℝ → Matrix n n 𝕂} {P P₁ P₂ : Matrix n n 𝕂} {t₀ t₁ : ℝ}

/-- The integrand `P e_A⁻¹(σ(τ)) g(τ)` of (5.48), where `e_A⁻¹(σ(τ)) = e_A(t₀, σ(τ))`. -/
noncomputable def dichKernel (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (P : Matrix n n 𝕂)
    (t₀ : ℝ) (g : ℝ → n → 𝕂) (τ : ℝ) : n → 𝕂 :=
  P *ᵥ (mExp T A t₀ (T.σ τ) *ᵥ g τ)

/-- The right-hand side of (5.48) with forcing term `g`:
`e_A(t) [∫_{t₁}^t P₁ e_A⁻¹(σ(τ)) g(τ) Δτ - ∫_t^∞ P₂ e_A⁻¹(σ(τ)) g(τ) Δτ]`. -/
noncomputable def dichInt (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (P₁ P₂ : Matrix n n 𝕂)
    (t₀ t₁ : ℝ) (g : ℝ → n → 𝕂) (t : ℝ) : n → 𝕂 :=
  mExp T A t t₀ *ᵥ (T.deltaIntegral (dichKernel T A P₁ t₀ g) t₁ t -
    T.deltaIntegralIci (dichKernel T A P₂ t₀ g) t)

/-- **The operator `T` of (5.48).** `(T x)(t)` is `dichInt` with `g(τ) = f(τ, x(max(τ, t₁)))`. -/
noncomputable def dichOp (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (P₁ P₂ : Matrix n n 𝕂)
    (f : ℝ → (n → 𝕂) → n → 𝕂) (t₀ t₁ : ℝ) (x : ℝ → n → 𝕂) : ℝ → n → 𝕂 :=
  dichInt T A P₁ P₂ t₀ t₁ (fun τ ↦ f τ (x (max τ t₁)))

theorem rd_dichKernel (hA : IsMRegressive T A) (ht₀ : t₀ ∈ T) {g : ℝ → n → 𝕂}
    (hg : T.IsRdContinuous g) : T.IsRdContinuous (dichKernel T A P t₀ g) :=
  (rd_mExp_sigma_mulVec hA hg ht₀).comp_continuous (mulVecCLM P).continuous

theorem dichKernel_congr {g₁ g₂ : ℝ → n → 𝕂} {τ : ℝ} (h : g₁ τ = g₂ τ) :
    dichKernel T A P t₀ g₁ τ = dichKernel T A P t₀ g₂ τ := by
  simp only [dichKernel, h]

theorem dichKernel_sub (g₁ g₂ : ℝ → n → 𝕂) (τ : ℝ) :
    dichKernel T A P t₀ (fun τ ↦ g₁ τ - g₂ τ) τ =
      dichKernel T A P t₀ g₁ τ - dichKernel T A P t₀ g₂ τ := by
  simp only [dichKernel, Matrix.mulVec_sub]

theorem mExp_mulVec_dichKernel (t : ℝ) (g : ℝ → n → 𝕂) (τ : ℝ) :
    mExp T A t t₀ *ᵥ dichKernel T A P t₀ g τ =
      (mExp T A t t₀ * P * mExp T A t₀ (T.σ τ)) *ᵥ g τ := by
  simp only [dichKernel, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The kernel estimate behind (5.52): for `t₀ ≤ τ < t`, `|e_A(t) P₁ e_A⁻¹(σ(τ)) v| ≤ K |v|`. -/
theorem norm_dichKernel₁_le {K : ℝ} (hD : IsDichotomy T A P₁ P₂ t₀ K) {g : ℝ → n → 𝕂}
    {τ t : ℝ} (hτ : τ ∈ T) (ht : t ∈ T) (h₀ : t₀ ≤ τ) (hτt : τ < t) :
    ‖mExp T A t t₀ *ᵥ dichKernel T A P₁ t₀ g τ‖ ≤ K * ‖g τ‖ := by
  rw [mExp_mulVec_dichKernel]
  exact hD.bound₁ _ (T.sigma_mem hτ) t ht (h₀.trans (T.le_sigma τ)) (T.sigma_le_of_lt ht hτt) _

/-- For `t₀ ≤ t ≤ τ`, `|e_A(t) P₂ e_A⁻¹(σ(τ)) v| ≤ K |v|`. -/
theorem norm_dichKernel₂_le {K : ℝ} (hD : IsDichotomy T A P₁ P₂ t₀ K) {g : ℝ → n → 𝕂}
    {τ t : ℝ} (hτ : τ ∈ T) (ht : t ∈ T) (h₀ : t₀ ≤ t) (htτ : t ≤ τ) :
    ‖mExp T A t t₀ *ᵥ dichKernel T A P₂ t₀ g τ‖ ≤ K * ‖g τ‖ := by
  rw [mExp_mulVec_dichKernel]
  exact hD.bound₂ _ (T.sigma_mem hτ) t ht h₀ (htτ.trans (T.le_sigma τ)) _

/-- The second integrand of (5.48) is integrable on `[a, ∞)` (for every `a ∈ T`) as soon as `g`
is dominated by an integrable function on `[t₁, ∞)`. -/
theorem integrableOn_dichKernel₂ {K : ℝ} (hA : IsMRegressive T A)
    (hD : IsDichotomy T A P₁ P₂ t₀ K) (ht₀ : t₀ ∈ T) (ht₁ : t₁ ∈ T) (h₀₁ : t₀ ≤ t₁)
    {g : ℝ → n → 𝕂} (hg : T.IsRdContinuous g) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Ici t₁) T.deltaMeasure) (hle : ∀ τ ∈ T, t₁ ≤ τ → ‖g τ‖ ≤ h τ)
    {a : ℝ} (ha : a ∈ T) :
    IntegrableOn (dichKernel T A P₂ t₀ g) (Ici a) T.deltaMeasure := by
  let : MeasurableSpace (n → 𝕂) := borel _
  have : BorelSpace (n → 𝕂) := ⟨rfl⟩
  obtain ⟨C, hC0, hC⟩ := exists_norm_mulVec_le (mExp T A t₀ t₁)
  refine integrableOn_Ici_of_mem (rd_dichKernel hA ht₀ hg) ht₁ ha
    (integrableOn_Ici_of_norm_le (rd_dichKernel hA ht₀ hg) ((hh.const_mul K).const_mul C)
      fun τ hτ hτ₁ ↦ ?_)
  have hinv : mExp T A t₀ t₁ *ᵥ (mExp T A t₁ t₀ *ᵥ dichKernel T A P₂ t₀ g τ) =
      dichKernel T A P₂ t₀ g τ := by
    rw [Matrix.mulVec_mulVec, mExp_mul_mExp hA ht₀ ht₁ ht₀, mExp_self hA ht₀, Matrix.one_mulVec]
  rw [← hinv]
  exact (hC _).trans (mul_le_mul_of_nonneg_left ((norm_dichKernel₂_le hD hτ ht₁ h₀₁ hτ₁).trans
      (mul_le_mul_of_nonneg_left (hle τ hτ hτ₁) hD.K_nonneg)) hC0)

/-- `(dichInt g)^Δ = A (dichInt g) + g`: the core of **Lemma 5.72**. -/
theorem hasDeltaDerivAt_dichInt (hA : IsMRegressive T A) (hP : P₁ + P₂ = 1) (ht₀ : t₀ ∈ T)
    (ht₁ : t₁ ∈ T) {g : ℝ → n → 𝕂} (hg : T.IsRdContinuous g)
    (hi : IntegrableOn (dichKernel T A P₂ t₀ g) (Ici t₁) T.deltaMeasure) {t : ℝ}
    (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (dichInt T A P₁ P₂ t₀ t₁ g) (A t *ᵥ dichInt T A P₁ P₂ t₀ t₁ g t + g t) t := by
  let : MeasurableSpace (n → 𝕂) := borel _
  have : BorelSpace (n → 𝕂) := ⟨rfl⟩
  have htT := T.kappa_subset ht
  have hu := (T.hasDeltaDerivAt_deltaIntegral (rd_dichKernel (P := P₁) hA ht₀ hg) ht₁ htT).sub
    (hasDeltaDerivAt_deltaIntegralIci (rd_dichKernel (P := P₂) hA ht₀ hg) ht₁ htT hi)
  have h := (hasMDerivAt_mExp hA ht₀ ht).mulVec hu htT
  have hval : dichKernel T A P₁ t₀ g t - -dichKernel T A P₂ t₀ g t =
      mExp T A t₀ (T.σ t) *ᵥ g t := by
    rw [sub_neg_eq_add, dichKernel, dichKernel, ← Matrix.add_mulVec, hP, Matrix.one_mulVec]
  rw [hval, Matrix.mulVec_mulVec, mExp_mul_mExp hA (T.sigma_mem htT) ht₀ (T.sigma_mem htT),
    mExp_self hA (T.sigma_mem htT), Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h
  exact h

/-- The estimate behind (5.52)–(5.54): if `|g(τ)| ≤ h(τ)` on `[t₁, ∞)`, then
`|dichInt g (t)| ≤ K ∫_{t₁}^∞ h(τ) Δτ` for `t ≥ t₁`. -/
theorem norm_dichInt_le {K : ℝ} (hA : IsMRegressive T A) (hD : IsDichotomy T A P₁ P₂ t₀ K)
    (ht₀ : t₀ ∈ T) (ht₁ : t₁ ∈ T) (h₀₁ : t₀ ≤ t₁) {g : ℝ → n → 𝕂} (hg : T.IsRdContinuous g)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Ici t₁) T.deltaMeasure)
    (hle : ∀ τ ∈ T, t₁ ≤ τ → ‖g τ‖ ≤ h τ) {t : ℝ} (ht : t ∈ T) (h₁t : t₁ ≤ t) :
    ‖dichInt T A P₁ P₂ t₀ t₁ g t‖ ≤ K * T.deltaIntegralIci h t₁ := by
  let : MeasurableSpace (n → 𝕂) := borel _
  have : BorelSpace (n → 𝕂) := ⟨rfl⟩
  have hi := integrableOn_dichKernel₂ hA hD ht₀ ht₁ h₀₁ hg hh hle ht
  have hKh : IntegrableOn (fun τ ↦ K * h τ) (Ici t₁) T.deltaMeasure := hh.const_mul K
  have hc : T.deltaIntegralIci (fun τ ↦ mExp T A t t₀ *ᵥ dichKernel T A P₂ t₀ g τ) t =
      mExp T A t t₀ *ᵥ T.deltaIntegralIci (dichKernel T A P₂ t₀ g) t :=
    deltaIntegralIci_clm (mulVecCLM (mExp T A t t₀)) hi
  rw [dichInt, Matrix.mulVec_sub,
    ← deltaIntegral_mulVec _ (rd_dichKernel hA ht₀ hg) ht₁ ht, ← hc,
    ← deltaIntegralIci_const_mul,
    ← deltaIntegral_add_deltaIntegralIci hKh h₁t]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_deltaIntegral_le h₁t (hKh.mono_set Ico_subset_Ici_self) fun τ hτ h₁τ hτt ↦
      (norm_dichKernel₁_le hD hτ ht (h₀₁.trans h₁τ) hτt).trans
        (mul_le_mul_of_nonneg_left (hle τ hτ h₁τ) hD.K_nonneg)
  · exact norm_deltaIntegralIci_le (hKh.mono_set (Ici_subset_Ici.mpr h₁t)) fun τ hτ htτ ↦
      (norm_dichKernel₂_le hD hτ ht (h₀₁.trans h₁t) htτ).trans
        (mul_le_mul_of_nonneg_left (hle τ hτ (h₁t.trans htτ)) hD.K_nonneg)

/-- `dichInt` is additive in the forcing term. -/
theorem dichInt_sub (hA : IsMRegressive T A) (ht₀ : t₀ ∈ T) (ht₁ : t₁ ∈ T)
    {g₁ g₂ : ℝ → n → 𝕂} (hg₁ : T.IsRdContinuous g₁) (hg₂ : T.IsRdContinuous g₂) {t : ℝ}
    (ht : t ∈ T) (hi₁ : IntegrableOn (dichKernel T A P₂ t₀ g₁) (Ici t) T.deltaMeasure)
    (hi₂ : IntegrableOn (dichKernel T A P₂ t₀ g₂) (Ici t) T.deltaMeasure) :
    dichInt T A P₁ P₂ t₀ t₁ (fun τ ↦ g₁ τ - g₂ τ) t =
      dichInt T A P₁ P₂ t₀ t₁ g₁ t - dichInt T A P₁ P₂ t₀ t₁ g₂ t := by
  let : MeasurableSpace (n → 𝕂) := borel _
  have : BorelSpace (n → 𝕂) := ⟨rfl⟩
  have hk : ∀ P : Matrix n n 𝕂, dichKernel T A P t₀ (fun τ ↦ g₁ τ - g₂ τ) =
      fun τ ↦ dichKernel T A P t₀ g₁ τ - dichKernel T A P t₀ g₂ τ :=
    fun P ↦ funext (dichKernel_sub g₁ g₂)
  simp only [dichInt, hk]
  rw [T.deltaIntegral_sub (rd_dichKernel hA ht₀ hg₁) (rd_dichKernel hA ht₀ hg₂) ht₁ ht,
    deltaIntegralIci_sub hi₁ hi₂, ← Matrix.mulVec_sub]
  congr 1
  abel

theorem dichInt_congr {g₁ g₂ : ℝ → n → 𝕂} (h : ∀ τ ∈ T, g₁ τ = g₂ τ) :
    dichInt T A P₁ P₂ t₀ t₁ g₁ = dichInt T A P₁ P₂ t₀ t₁ g₂ := by
  funext t
  simp only [dichInt]
  rw [T.deltaIntegral_congr_on (fun τ hτ ↦ dichKernel_congr (h τ hτ)),
    deltaIntegralIci_congr (fun τ hτ ↦ dichKernel_congr (h τ hτ))]

end Operator

/-! ### Standing hypotheses and solutions on `[t₁, ∞)` -/

/-- The hypotheses (5.41), (5.45), (5.46), (5.47) of Theorem 5.73. The perturbation
`f : T × 𝕂ⁿ → 𝕂ⁿ` is rd-continuous in the sense that `t ↦ f(t, x(t))` is rd-continuous for
every `x` continuous on `T`. -/
structure PerturbationHyp (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (P₁ P₂ : Matrix n n 𝕂)
    (f : ℝ → (n → 𝕂) → n → 𝕂) (γ : ℝ → ℝ) (t₀ K : ℝ) : Prop where
  /-- (5.41) -/
  regressive : IsMRegressive T A
  t₀_mem : t₀ ∈ T
  /-- (5.47) -/
  dichotomy : IsDichotomy T A P₁ P₂ t₀ K
  rdContinuous : ∀ x : ℝ → n → 𝕂, ContinuousOn x T → T.IsRdContinuous (fun t ↦ f t (x t))
  /-- (5.45) -/
  integrable_zero : IntegrableOn (fun τ ↦ f τ 0) (Ici t₀) T.deltaMeasure
  /-- (5.46) -/
  lipschitz : ∀ τ ∈ T, t₀ ≤ τ → ∀ x₁ x₂ : n → 𝕂, ‖f τ x₁ - f τ x₂‖ ≤ γ τ * ‖x₁ - x₂‖
  γ_nonneg : ∀ τ ∈ T, t₀ ≤ τ → 0 ≤ γ τ
  /-- (5.46) -/
  integrable_γ : IntegrableOn γ (Ici t₀) T.deltaMeasure

/-- `x` solves `x^Δ = A(t) x + g(t, x)` at every `t ∈ T` with `t ≥ t₁`. -/
def IsSolFrom (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (g : ℝ → (n → 𝕂) → n → 𝕂) (t₁ : ℝ)
    (x : ℝ → n → 𝕂) : Prop :=
  ∀ t ∈ T, t₁ ≤ t → T.HasDeltaDerivAt x (A t *ᵥ x t + g t (x t)) t

/-- `x` is bounded on `T ∩ [t₁, ∞)`. -/
def IsBddFrom (T : TimeScale) (t₁ : ℝ) (x : ℝ → n → 𝕂) : Prop :=
  ∃ C, ∀ t ∈ T, t₁ ≤ t → ‖x t‖ ≤ C

omit [DecidableEq n] in
theorem IsSolFrom.continuousOn {A : ℝ → Matrix n n 𝕂} {g : ℝ → (n → 𝕂) → n → 𝕂} {t₁ : ℝ}
    {x : ℝ → n → 𝕂} (hx : IsSolFrom T A g t₁ x) : ContinuousOn x ((T : Set ℝ) ∩ Ici t₁) :=
  fun t ht ↦ ((hx t ht.1 ht.2).continuousWithinAt ht.1).mono inter_subset_left

theorem mem_kappa_of_not_bddAbove (hT : ¬BddAbove (T : Set ℝ)) {t : ℝ} (ht : t ∈ T) :
    t ∈ T.kappa := by
  obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hT t
  exact T.mem_kappa_of_lt ht hs hts

omit [Fintype n] [DecidableEq n] in
theorem continuousOn_comp_max {x : ℝ → n → 𝕂} {t₁ : ℝ} (ht₁ : t₁ ∈ T)
    (hx : ContinuousOn x ((T : Set ℝ) ∩ Ici t₁)) :
    ContinuousOn (fun τ ↦ x (max τ t₁)) (T : Set ℝ) := by
  refine hx.comp (continuous_id.max continuous_const).continuousOn fun τ hτ ↦
    ⟨?_, show t₁ ≤ max τ t₁ from le_max_right _ _⟩
  rcases le_total τ t₁ with h | h
  · simp only [max_eq_right h]; exact ht₁
  · simp only [max_eq_left h]; exact hτ

section Correspondence

variable {A : ℝ → Matrix n n 𝕂} {P₁ P₂ : Matrix n n 𝕂} {f : ℝ → (n → 𝕂) → n → 𝕂}
  {γ : ℝ → ℝ} {t₀ t₁ K : ℝ}

theorem PerturbationHyp.norm_le (H : PerturbationHyp T A P₁ P₂ f γ t₀ K) {τ : ℝ} (hτ : τ ∈ T)
    (h₀ : t₀ ≤ τ) {v : n → 𝕂} {B : ℝ} (hv : ‖v‖ ≤ B) :
    ‖f τ v‖ ≤ ‖f τ 0‖ + γ τ * B := by
  have h := H.lipschitz τ hτ h₀ v 0
  rw [sub_zero] at h
  calc ‖f τ v‖ ≤ ‖f τ 0‖ + ‖f τ v - f τ 0‖ := norm_le_insert' _ _
    _ ≤ ‖f τ 0‖ + γ τ * B := by
      gcongr
      exact h.trans (mul_le_mul_of_nonneg_left hv (H.γ_nonneg τ hτ h₀))

theorem PerturbationHyp.integrableOn_bound (H : PerturbationHyp T A P₁ P₂ f γ t₀ K)
    (h₀₁ : t₀ ≤ t₁) (B : ℝ) :
    IntegrableOn (fun τ ↦ ‖f τ 0‖ + γ τ * B) (Ici t₁) T.deltaMeasure :=
  IntegrableOn.mono_set (Integrable.add H.integrable_zero.norm (H.integrable_γ.mul_const B))
    (Ici_subset_Ici.mpr h₀₁)

theorem PerturbationHyp.rd_comp (H : PerturbationHyp T A P₁ P₂ f γ t₀ K) (ht₁ : t₁ ∈ T)
    {x : ℝ → n → 𝕂} (hx : ContinuousOn x ((T : Set ℝ) ∩ Ici t₁)) :
    T.IsRdContinuous (fun τ ↦ f τ (x (max τ t₁))) :=
  H.rdContinuous _ (continuousOn_comp_max ht₁ hx)

theorem PerturbationHyp.norm_comp_le (H : PerturbationHyp T A P₁ P₂ f γ t₀ K) (h₀₁ : t₀ ≤ t₁)
    {x : ℝ → n → 𝕂} {B : ℝ} (hB : ∀ t ∈ T, t₁ ≤ t → ‖x t‖ ≤ B) {τ : ℝ} (hτ : τ ∈ T)
    (h₁ : t₁ ≤ τ) : ‖f τ (x (max τ t₁))‖ ≤ ‖f τ 0‖ + γ τ * B := by
  rw [max_eq_left h₁]
  exact H.norm_le hτ (h₀₁.trans h₁) (hB τ hτ h₁)

theorem PerturbationHyp.integrableOn_kernel (H : PerturbationHyp T A P₁ P₂ f γ t₀ K)
    (ht₁ : t₁ ∈ T) (h₀₁ : t₀ ≤ t₁) {x : ℝ → n → 𝕂} (hx : ContinuousOn x ((T : Set ℝ) ∩ Ici t₁))
    {B : ℝ} (hB : ∀ t ∈ T, t₁ ≤ t → ‖x t‖ ≤ B) {a : ℝ} (ha : a ∈ T) :
    IntegrableOn (dichKernel T A P₂ t₀ (fun τ ↦ f τ (x (max τ t₁)))) (Ici a) T.deltaMeasure :=
  integrableOn_dichKernel₂ H.regressive H.dichotomy H.t₀_mem ht₁ h₀₁ (H.rd_comp ht₁ hx)
    (H.integrableOn_bound h₀₁ B) (fun _ hτ h₁ ↦ H.norm_comp_le h₀₁ hB hτ h₁) ha

/-- **Lemma 5.72.** `(T x)^Δ - A (T x) = f(·, x)` (on `[t₁, ∞)`, where `max(t, t₁) = t`). -/
theorem hasDeltaDerivAt_dichOp (H : PerturbationHyp T A P₁ P₂ f γ t₀ K) (ht₁ : t₁ ∈ T)
    (h₀₁ : t₀ ≤ t₁) {x : ℝ → n → 𝕂} (hx : ContinuousOn x ((T : Set ℝ) ∩ Ici t₁))
    (hxb : IsBddFrom T t₁ x) {t : ℝ} (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (dichOp T A P₁ P₂ f t₀ t₁ x)
      (A t *ᵥ dichOp T A P₁ P₂ f t₀ t₁ x t + f t (x (max t t₁))) t := by
  obtain ⟨B, hB⟩ := hxb
  exact hasDeltaDerivAt_dichInt H.regressive H.dichotomy.add_eq_one H.t₀_mem ht₁
    (H.rd_comp ht₁ hx) (H.integrableOn_kernel ht₁ h₀₁ hx hB ht₁) ht

/-- `T x` only depends on `x` on `[t₁, ∞)`. -/
theorem dichOp_congr (ht₁ : t₁ ∈ T) {x₁ x₂ : ℝ → n → 𝕂}
    (h : ∀ t ∈ T, t₁ ≤ t → x₁ t = x₂ t) :
    dichOp T A P₁ P₂ f t₀ t₁ x₁ = dichOp T A P₁ P₂ f t₀ t₁ x₂ := by
  refine dichInt_congr fun τ hτ ↦ ?_
  have hm : max τ t₁ ∈ T := by
    rcases le_total τ t₁ with h' | h'
    · rw [max_eq_right h']; exact ht₁
    · rw [max_eq_left h']; exact hτ
  rw [h _ hm (le_max_right _ _)]

/-- **(5.54).** `|(T x)(t)| ≤ K ∫_{t₁}^∞ (|f(τ, 0)| + γ(τ) ‖x‖) Δτ`. -/
theorem norm_dichOp_le (H : PerturbationHyp T A P₁ P₂ f γ t₀ K) (ht₁ : t₁ ∈ T)
    (h₀₁ : t₀ ≤ t₁) {x : ℝ → n → 𝕂} (hx : ContinuousOn x ((T : Set ℝ) ∩ Ici t₁)) {B : ℝ}
    (hB : ∀ t ∈ T, t₁ ≤ t → ‖x t‖ ≤ B) {t : ℝ} (ht : t ∈ T) (h₁t : t₁ ≤ t) :
    ‖dichOp T A P₁ P₂ f t₀ t₁ x t‖ ≤
      K * T.deltaIntegralIci (fun τ ↦ ‖f τ 0‖ + γ τ * B) t₁ :=
  norm_dichInt_le H.regressive H.dichotomy H.t₀_mem ht₁ h₀₁ (H.rd_comp ht₁ hx)
    (H.integrableOn_bound h₀₁ B) (fun _ hτ h₁ ↦ H.norm_comp_le h₀₁ hB hτ h₁) ht h₁t

/-- **(5.52).** If `|x₁ - x₂| ≤ D` on `[t₁, ∞)`, then `|T x₁ - T x₂| ≤ θ D` there, where
`θ = K ∫_{t₁}^∞ γ(τ) Δτ` (5.49). -/
theorem norm_dichOp_sub_le (H : PerturbationHyp T A P₁ P₂ f γ t₀ K) (ht₁ : t₁ ∈ T)
    (h₀₁ : t₀ ≤ t₁) {x₁ x₂ : ℝ → n → 𝕂} (hx₁ : ContinuousOn x₁ ((T : Set ℝ) ∩ Ici t₁))
    (hx₂ : ContinuousOn x₂ ((T : Set ℝ) ∩ Ici t₁)) (hb₁ : IsBddFrom T t₁ x₁)
    (hb₂ : IsBddFrom T t₁ x₂) {D : ℝ} (hD : ∀ t ∈ T, t₁ ≤ t → ‖x₁ t - x₂ t‖ ≤ D) {t : ℝ}
    (ht : t ∈ T) (h₁t : t₁ ≤ t) :
    ‖dichOp T A P₁ P₂ f t₀ t₁ x₁ t - dichOp T A P₁ P₂ f t₀ t₁ x₂ t‖ ≤
      K * T.deltaIntegralIci γ t₁ * D := by
  obtain ⟨B₁, hB₁⟩ := hb₁
  obtain ⟨B₂, hB₂⟩ := hb₂
  rw [dichOp, dichOp, ← dichInt_sub H.regressive H.t₀_mem ht₁ (H.rd_comp ht₁ hx₁)
    (H.rd_comp ht₁ hx₂) ht (H.integrableOn_kernel ht₁ h₀₁ hx₁ hB₁ ht)
    (H.integrableOn_kernel ht₁ h₀₁ hx₂ hB₂ ht)]
  have hγ : IntegrableOn (fun τ ↦ D * γ τ) (Ici t₁) T.deltaMeasure :=
    (H.integrable_γ.mono_set (Ici_subset_Ici.mpr h₀₁)).const_mul D
  refine (norm_dichInt_le H.regressive H.dichotomy H.t₀_mem ht₁ h₀₁
    ((H.rd_comp ht₁ hx₁).sub (H.rd_comp ht₁ hx₂)) hγ (fun τ hτ h₁ ↦ ?_) ht h₁t).trans_eq ?_
  · rw [max_eq_left h₁, mul_comm]
    exact (H.lipschitz τ hτ (h₀₁.trans h₁) _ _).trans
      (mul_le_mul_of_nonneg_left (hD τ hτ h₁) (H.γ_nonneg τ hτ (h₀₁.trans h₁)))
  · rw [deltaIntegralIci_const_mul]
    ring

/-- **Theorem 5.73, from (5.43) to (5.42).** If `x` is a bounded solution of (5.43) on
`[t₁, ∞)`, then `y = x - T x` (5.55) is a bounded solution of (5.42) there. -/
theorem isSolFrom_sub_dichOp (H : PerturbationHyp T A P₁ P₂ f γ t₀ K)
    (hT : ¬BddAbove (T : Set ℝ)) (ht₁ : t₁ ∈ T) (h₀₁ : t₀ ≤ t₁) {b : ℝ → n → 𝕂}
    {x : ℝ → n → 𝕂} (hx : IsSolFrom T A (fun t v ↦ b t + f t v) t₁ x)
    (hxb : IsBddFrom T t₁ x) :
    IsSolFrom T A (fun t _ ↦ b t) t₁ (fun t ↦ x t - dichOp T A P₁ P₂ f t₀ t₁ x t) ∧
      IsBddFrom T t₁ (fun t ↦ x t - dichOp T A P₁ P₂ f t₀ t₁ x t) := by
  refine ⟨fun t ht h₁t ↦ ?_, ?_⟩
  · have h := (hx t ht h₁t).sub (hasDeltaDerivAt_dichOp H ht₁ h₀₁ hx.continuousOn hxb
      (mem_kappa_of_not_bddAbove hT ht))
    rw [max_eq_left h₁t] at h
    convert h using 1
    dsimp only
    rw [Matrix.mulVec_sub]
    abel
  · obtain ⟨B, hB⟩ := hxb
    refine ⟨B + K * T.deltaIntegralIci (fun τ ↦ ‖f τ 0‖ + γ τ * B) t₁, fun t ht h₁t ↦ ?_⟩
    exact (norm_sub_le _ _).trans (add_le_add (hB t ht h₁t)
      (norm_dichOp_le H ht₁ h₀₁ hx.continuousOn hB ht h₁t))

/-- **Theorem 5.73, from (5.42) to (5.43).** If `θ = K ∫_{t₁}^∞ γ(τ) Δτ < 1` (5.49) and `y` is
a bounded solution of (5.42) on `[t₁, ∞)`, then the fixed point of `x ↦ y + T x` (5.55) is a
bounded solution of (5.43) on `[t₁, ∞)`. -/
theorem exists_isSolFrom_add_dichOp (H : PerturbationHyp T A P₁ P₂ f γ t₀ K)
    (hT : ¬BddAbove (T : Set ℝ)) (ht₁ : t₁ ∈ T) (h₀₁ : t₀ ≤ t₁)
    (hθ : K * T.deltaIntegralIci γ t₁ < 1) {b : ℝ → n → 𝕂} {y : ℝ → n → 𝕂}
    (hy : IsSolFrom T A (fun t _ ↦ b t) t₁ y) (hyb : IsBddFrom T t₁ y) :
    ∃ x : ℝ → n → 𝕂, IsSolFrom T A (fun t v ↦ b t + f t v) t₁ x ∧ IsBddFrom T t₁ x ∧
      ∀ t ∈ T, t₁ ≤ t → x t = y t + dichOp T A P₁ P₂ f t₀ t₁ x t := by
  classical
  set S : Set ℝ := (T : Set ℝ) ∩ Ici t₁ with hS
  let ext : (S →ᵇ (n → 𝕂)) → ℝ → n → 𝕂 := fun z t ↦ if h : t ∈ S then z ⟨t, h⟩ else 0
  have ext_mem : ∀ z t (h : t ∈ S), ext z t = z ⟨t, h⟩ := fun z t h ↦ by simp [ext, h]
  have ext_cont : ∀ z, ContinuousOn (ext z) S := fun z ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    convert z.continuous using 1
    funext ⟨t, h⟩
    exact ext_mem z t h
  have ext_le : ∀ z, ∀ t ∈ T, t₁ ≤ t → ‖ext z t‖ ≤ ‖z‖ := fun z t ht h ↦ by
    rw [ext_mem z t ⟨ht, h⟩]; exact z.norm_coe_le_norm _
  have ext_bdd : ∀ z, IsBddFrom T t₁ (ext z) := fun z ↦ ⟨‖z‖, ext_le z⟩
  have ext_dist : ∀ z₁ z₂, ∀ t ∈ T, t₁ ≤ t → ‖ext z₁ t - ext z₂ t‖ ≤ dist z₁ z₂ := by
    intro z₁ z₂ t ht h
    rw [ext_mem _ _ ⟨ht, h⟩, ext_mem _ _ ⟨ht, h⟩, ← dist_eq_norm]
    exact z₁.dist_coe_le_dist _
  obtain ⟨By, hBy⟩ := hyb
  have Fcont : ∀ z, Continuous (fun t : S ↦ y t + dichOp T A P₁ P₂ f t₀ t₁ (ext z) t) :=
    fun z ↦ by
      have h1 : ContinuousOn (dichOp T A P₁ P₂ f t₀ t₁ (ext z)) (T : Set ℝ) :=
        T.continuousOn_of_hasDeltaDerivAt fun t ht ↦
          hasDeltaDerivAt_dichOp H ht₁ h₀₁ (ext_cont z) (ext_bdd z) ht
      exact (hy.continuousOn.add (h1.mono inter_subset_left)).domRestrict
  have Fbdd : ∀ z (t : S), ‖y t + dichOp T A P₁ P₂ f t₀ t₁ (ext z) t‖ ≤
      By + K * T.deltaIntegralIci (fun τ ↦ ‖f τ 0‖ + γ τ * ‖z‖) t₁ := fun z t ↦
    (norm_add_le _ _).trans (add_le_add (hBy t t.2.1 t.2.2)
      (norm_dichOp_le H ht₁ h₀₁ (ext_cont z) (ext_le z) t.2.1 t.2.2))
  let F : (S →ᵇ (n → 𝕂)) → (S →ᵇ (n → 𝕂)) := fun z ↦
    BoundedContinuousFunction.ofNormedAddCommGroup _ (Fcont z) _ (Fbdd z)
  have hF : ∀ z (t : S), F z t = y t + dichOp T A P₁ P₂ f t₀ t₁ (ext z) t := fun _ _ ↦ rfl
  have hθ0 : 0 ≤ K * T.deltaIntegralIci γ t₁ :=
    mul_nonneg H.dichotomy.K_nonneg (deltaIntegralIci_nonneg fun τ hτ h ↦
      H.γ_nonneg τ hτ (h₀₁.trans h))
  let θ : NNReal := ⟨_, hθ0⟩
  have hcontr : ContractingWith θ F := by
    refine ⟨by rw [← NNReal.coe_lt_coe, NNReal.coe_one]; exact hθ,
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    refine (BoundedContinuousFunction.dist_le (mul_nonneg θ.2 dist_nonneg)).mpr fun t ↦ ?_
    rw [hF, hF, dist_eq_norm, add_sub_add_left_eq_sub]
    exact norm_dichOp_sub_le H ht₁ h₀₁ (ext_cont z₁) (ext_cont z₂) (ext_bdd z₁) (ext_bdd z₂)
      (ext_dist z₁ z₂) t.2.1 t.2.2
  set z := ContractingWith.fixedPoint F hcontr
  have hz : F z = z := ContractingWith.fixedPoint_isFixedPt hcontr
  set x : ℝ → n → 𝕂 := fun t ↦ y t + dichOp T A P₁ P₂ f t₀ t₁ (ext z) t with hx
  have hxz : ∀ t ∈ T, t₁ ≤ t → x t = ext z t := fun t ht h ↦ by
    rw [ext_mem z t ⟨ht, h⟩, ← hz]
    rfl
  have hop : dichOp T A P₁ P₂ f t₀ t₁ x = dichOp T A P₁ P₂ f t₀ t₁ (ext z) :=
    dichOp_congr ht₁ hxz
  refine ⟨x, fun t ht h₁t ↦ ?_, ⟨‖z‖, fun t ht h ↦ (hxz t ht h).symm ▸ ext_le z t ht h⟩,
    fun t _ _ ↦ by rw [hop]⟩
  have h := (hy t ht h₁t).add (hasDeltaDerivAt_dichOp H ht₁ h₀₁ (ext_cont z) (ext_bdd z)
    (mem_kappa_of_not_bddAbove hT ht))
  rw [max_eq_left h₁t, ← hxz t ht h₁t] at h
  convert h using 1
  dsimp only
  rw [Matrix.mulVec_add]
  abel

/-- **Theorem 5.73, bicontinuity (first half).** For bounded `x₁, x₂` with `yᵢ = xᵢ - T xᵢ`:
`‖x₁ - x₂‖ ≤ (1 - θ)⁻¹ ‖y₁ - y₂‖` on `[t₁, ∞)`. -/
theorem norm_sub_le_of_sub_dichOp (H : PerturbationHyp T A P₁ P₂ f γ t₀ K) (ht₁ : t₁ ∈ T)
    (h₀₁ : t₀ ≤ t₁) (hθ : K * T.deltaIntegralIci γ t₁ < 1) {x₁ x₂ : ℝ → n → 𝕂}
    (hx₁ : ContinuousOn x₁ ((T : Set ℝ) ∩ Ici t₁)) (hx₂ : ContinuousOn x₂ ((T : Set ℝ) ∩ Ici t₁))
    (hb₁ : IsBddFrom T t₁ x₁) (hb₂ : IsBddFrom T t₁ x₂) {D : ℝ}
    (hD : ∀ t ∈ T, t₁ ≤ t → ‖(x₁ t - dichOp T A P₁ P₂ f t₀ t₁ x₁ t) -
      (x₂ t - dichOp T A P₁ P₂ f t₀ t₁ x₂ t)‖ ≤ D) {t : ℝ} (ht : t ∈ T) (h₁t : t₁ ≤ t) :
    ‖x₁ t - x₂ t‖ ≤ D / (1 - K * T.deltaIntegralIci γ t₁) := by
  set θ := K * T.deltaIntegralIci γ t₁
  obtain ⟨B₁, hB₁⟩ := hb₁
  obtain ⟨B₂, hB₂⟩ := hb₂
  set S : Set ℝ := (fun s ↦ ‖x₁ s - x₂ s‖) '' ((T : Set ℝ) ∩ Ici t₁)
  have hbdd : BddAbove S := ⟨B₁ + B₂, by
    rintro _ ⟨s, ⟨hs, h₁s⟩, rfl⟩
    exact (norm_sub_le _ _).trans (add_le_add (hB₁ s hs h₁s) (hB₂ s hs h₁s))⟩
  have hle : ∀ s ∈ T, t₁ ≤ s → ‖x₁ s - x₂ s‖ ≤ sSup S := fun s hs h₁s ↦
    le_csSup hbdd ⟨s, ⟨hs, h₁s⟩, rfl⟩
  have hM : sSup S ≤ D + θ * sSup S := by
    refine csSup_le ⟨_, ⟨t₁, ⟨ht₁, mem_Ici.mpr le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨s, ⟨hs, h₁s⟩, rfl⟩
    have h := norm_dichOp_sub_le H ht₁ h₀₁ hx₁ hx₂ ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ hle hs h₁s
    calc ‖x₁ s - x₂ s‖ = ‖((x₁ s - dichOp T A P₁ P₂ f t₀ t₁ x₁ s) -
          (x₂ s - dichOp T A P₁ P₂ f t₀ t₁ x₂ s)) +
          (dichOp T A P₁ P₂ f t₀ t₁ x₁ s - dichOp T A P₁ P₂ f t₀ t₁ x₂ s)‖ := by
          congr 1; abel
      _ ≤ D + θ * sSup S := (norm_add_le _ _).trans (add_le_add (hD s hs h₁s) h)
  rw [le_div_iff₀ (sub_pos.mpr hθ)]
  nlinarith [hle t ht h₁t, norm_nonneg (x₁ t - x₂ t)]

/-- **Theorem 5.73, bicontinuity (second half).** `‖y₁ - y₂‖ ≤ (1 + θ) ‖x₁ - x₂‖`. -/
theorem norm_sub_dichOp_le (H : PerturbationHyp T A P₁ P₂ f γ t₀ K) (ht₁ : t₁ ∈ T)
    (h₀₁ : t₀ ≤ t₁) {x₁ x₂ : ℝ → n → 𝕂} (hx₁ : ContinuousOn x₁ ((T : Set ℝ) ∩ Ici t₁))
    (hx₂ : ContinuousOn x₂ ((T : Set ℝ) ∩ Ici t₁)) (hb₁ : IsBddFrom T t₁ x₁)
    (hb₂ : IsBddFrom T t₁ x₂) {D : ℝ} (hD : ∀ t ∈ T, t₁ ≤ t → ‖x₁ t - x₂ t‖ ≤ D) {t : ℝ}
    (ht : t ∈ T) (h₁t : t₁ ≤ t) :
    ‖(x₁ t - dichOp T A P₁ P₂ f t₀ t₁ x₁ t) - (x₂ t - dichOp T A P₁ P₂ f t₀ t₁ x₂ t)‖ ≤
      (1 + K * T.deltaIntegralIci γ t₁) * D := by
  have h := norm_dichOp_sub_le H ht₁ h₀₁ hx₁ hx₂ hb₁ hb₂ hD ht h₁t
  calc _ = ‖(x₁ t - x₂ t) - (dichOp T A P₁ P₂ f t₀ t₁ x₁ t - dichOp T A P₁ P₂ f t₀ t₁ x₂ t)‖ := by
        congr 1; abel
    _ ≤ D + K * T.deltaIntegralIci γ t₁ * D := (norm_sub_le _ _).trans (add_le_add (hD t ht h₁t) h)
    _ = _ := by ring

/-- **Theorem 5.73, injectivity.** Two bounded solutions of `x = y + T x` agree on `[t₁, ∞)`. -/
theorem eqOn_of_eq_add_dichOp (H : PerturbationHyp T A P₁ P₂ f γ t₀ K) (ht₁ : t₁ ∈ T)
    (h₀₁ : t₀ ≤ t₁) (hθ : K * T.deltaIntegralIci γ t₁ < 1) {x₁ x₂ y : ℝ → n → 𝕂}
    (hx₁ : ContinuousOn x₁ ((T : Set ℝ) ∩ Ici t₁)) (hx₂ : ContinuousOn x₂ ((T : Set ℝ) ∩ Ici t₁))
    (hb₁ : IsBddFrom T t₁ x₁) (hb₂ : IsBddFrom T t₁ x₂)
    (h₁ : ∀ t ∈ T, t₁ ≤ t → x₁ t = y t + dichOp T A P₁ P₂ f t₀ t₁ x₁ t)
    (h₂ : ∀ t ∈ T, t₁ ≤ t → x₂ t = y t + dichOp T A P₁ P₂ f t₀ t₁ x₂ t) {t : ℝ} (ht : t ∈ T)
    (h₁t : t₁ ≤ t) : x₁ t = x₂ t := by
  have h := norm_sub_le_of_sub_dichOp H ht₁ h₀₁ hθ hx₁ hx₂ hb₁ hb₂ (D := 0)
    (fun s hs h₁s ↦ by rw [h₁ s hs h₁s, h₂ s hs h₁s]; simp) ht h₁t
  rw [zero_div] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- **Theorem 5.73, asymptotics.** If `e_A(t) P₁ → 0` (5.51), then `(T x)(t) → 0`, so
corresponding solutions `x` and `y = x - T x` satisfy `x(t) - y(t) → 0` as `t → ∞`. -/
theorem tendsto_dichOp (H : PerturbationHyp T A P₁ P₂ f γ t₀ K) (hT : ¬BddAbove (T : Set ℝ))
    (ht₁ : t₁ ∈ T) (h₀₁ : t₀ ≤ t₁)
    (hlim : Tendsto (fun t ↦ mExp T A t t₀ * P₁) (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 0))
    {x : ℝ → n → 𝕂} (hx : ContinuousOn x ((T : Set ℝ) ∩ Ici t₁)) (hxb : IsBddFrom T t₁ x) :
    Tendsto (dichOp T A P₁ P₂ f t₀ t₁ x) (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 0) := by
  let : MeasurableSpace (n → 𝕂) := borel _
  have : BorelSpace (n → 𝕂) := ⟨rfl⟩
  obtain ⟨B, hB⟩ := hxb
  have hA := H.regressive
  have ht₀ := H.t₀_mem
  set g : ℝ → n → 𝕂 := fun τ ↦ f τ (x (max τ t₁))
  have hg : T.IsRdContinuous g := H.rd_comp ht₁ hx
  set h : ℝ → ℝ := fun τ ↦ ‖f τ 0‖ + γ τ * B
  have hh : IntegrableOn h (Ici t₁) T.deltaMeasure := H.integrableOn_bound h₀₁ B
  have hgh : ∀ τ ∈ T, t₁ ≤ τ → ‖g τ‖ ≤ h τ := fun _ hτ h₁ ↦ H.norm_comp_le h₀₁ hB hτ h₁
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : Tendsto (fun s ↦ K * T.deltaIntegralIci h s) atTop (𝓝 0) := by
    simpa using (tendsto_deltaIntegralIci hh).const_mul K
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (h1.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨t₂, ht₂, ht₂'⟩ := not_bddAbove_iff.mp hT (max s₀ t₁)
  have h₁₂ : t₁ ≤ t₂ := (le_max_right _ _).trans ht₂'.le
  set c := T.deltaIntegral (fun τ ↦ mExp T A t₀ (T.σ τ) *ᵥ g τ) t₁ t₂
  have hc : Tendsto (fun t ↦ (mExp T A t t₀ * P₁) *ᵥ c) (atTop ⊓ 𝓟 (T : Set ℝ)) (𝓝 0) := by
    have := ((continuous_id.matrix_mulVec (continuous_const (y := c))).tendsto
      (0 : Matrix n n 𝕂)).comp hlim
    simpa [Function.comp_def] using this
  filter_upwards [Metric.tendsto_nhds.mp hc _ (half_pos hε),
    (eventually_ge_atTop t₂).filter_mono inf_le_left,
    mem_inf_of_right (mem_principal_self (T : Set ℝ))] with t hct ht2 htT
  rw [dist_zero_right] at hct ⊢
  have hsplit : dichOp T A P₁ P₂ f t₀ t₁ x t =
      (mExp T A t t₀ * P₁) *ᵥ c + dichInt T A P₁ P₂ t₀ t₂ g t := by
    have hk : T.deltaIntegral (dichKernel T A P₁ t₀ g) t₁ t₂ = P₁ *ᵥ c :=
      deltaIntegral_mulVec P₁ (rd_mExp_sigma_mulVec hA hg ht₀) ht₁ ht₂
    rw [dichOp, dichInt, dichInt, ← T.deltaIntegral_add_adjacent (rd_dichKernel hA ht₀ hg) ht₁ ht₂
      htT, hk, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, add_sub_assoc]
  rw [hsplit]
  have h2 := norm_dichInt_le hA H.dichotomy ht₀ ht₂ (h₀₁.trans h₁₂) hg
    (hh.mono_set (Ici_subset_Ici.mpr h₁₂)) (fun τ hτ h₂τ ↦ hgh τ hτ (h₁₂.trans h₂τ)) htT ht2
  have h3 := hs₀ t₂ ((le_max_left _ _).trans ht₂'.le)
  calc _ ≤ _ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hct (h2.trans h3.le)
    _ = ε := add_halves ε

/-- A point `t₁` with `θ = K ∫_{t₁}^∞ γ(τ) Δτ < 1` (5.49) exists. -/
theorem PerturbationHyp.exists_t₁ (H : PerturbationHyp T A P₁ P₂ f γ t₀ K)
    (hT : ¬BddAbove (T : Set ℝ)) :
    ∃ t₁ ∈ T, t₀ ≤ t₁ ∧ K * T.deltaIntegralIci γ t₁ < 1 := by
  have h1 : Tendsto (fun s ↦ K * T.deltaIntegralIci γ s) atTop (𝓝 0) := by
    simpa using (tendsto_deltaIntegralIci H.integrable_γ).const_mul K
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (h1.eventually (gt_mem_nhds one_pos))
  obtain ⟨t₁, ht₁, ht₁'⟩ := not_bddAbove_iff.mp hT (max s₀ t₀)
  exact ⟨t₁, ht₁, (le_max_right _ _).trans ht₁'.le, hs₀ t₁ ((le_max_left _ _).trans ht₁'.le)⟩

end Correspondence

end TimeScale.Systems
