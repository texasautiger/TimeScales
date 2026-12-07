/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.System.Picard
public import TimeScales.Systems.Matrix.Exponential

/-!
# The forward transition operator

For `A : ℝ → E →L[ℝ] E` rd-continuous, `transition T A t τ ξ` is the value at `t ≥ τ` of the
forward solution of `x^Δ = A(t) x`, `x(τ) = ξ`, given by forward Picard existence
(`TimeScale.Systems.exists_intSol`) and forward uniqueness. No regressivity is assumed, so `Φ_A(t, τ)` is
defined (and only used) for `t ≥ τ`.

## Main definitions

* `TimeScale.Systems.transition T A t τ ξ`: the forward transition operator `Φ_A(t, τ) ξ`.
* `TimeScale.Systems.constSys A`: the constant system `x^Δ = A x` for a complex matrix `A`.
* `TimeScale.Systems.scalarOp λ`: `x ↦ λ x` on `ℂ`, the scalar equation `x^Δ = λ x`.

## Main statements

* `TimeScale.Systems.IntSol.eq_transition`: every forward solution is given by the transition operator.
* `TimeScale.Systems.transition_add`, `TimeScale.Systems.transition_smul`, `TimeScale.Systems.transition_comp` (cocycle property).
* `TimeScale.Systems.transition_scalarOp`, `TimeScale.Systems.transition_scalarOp_of_tail`,
  `TimeScale.Systems.transition_scalarOp_eq_zero`: the scalar transition operator is `e_λ` where `λ` is
  regressive, and solutions vanish after a point with `1 + μ λ = 0`.
* `TimeScale.Systems.transition_similar`: a constant similarity `A = S J S⁻¹` conjugates transition operators.
* `TimeScale.Systems.transition_blockDiagonal`: block-diagonal systems decouple.

Also included: local versions of `TimeScales` results (fundamental theorem of calculus on
`[a, b)`, `e_λ` at a single regressive point) that only look at a segment rather than all of `T^κ`.

These results were developed for the formalization of Pötzsche–Siegmund–Wirth (DCDS 2003) in
`psw-lean`.
-/

@[expose] public section
open Set Filter Topology Matrix

namespace TimeScale.Systems

open TimeScale

/-! ### Local versions of `TimeScales` results -/

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The `Δ`-integral commutes with continuous linear maps. -/
theorem deltaIntegral_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : TimeScale} (L : E →L[ℝ] F) {f : ℝ → E} (hf : T.IsRdContinuous f) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) : T.deltaIntegral (fun s ↦ L (f s)) a b = L (T.deltaIntegral f a b) := by
  rcases le_or_gt a b with hab | hab
  · rw [T.deltaIntegral_of_le _ hab, T.deltaIntegral_of_le _ hab,
      L.integral_comp_comm (hf.integrableOn_Ico ha hb)]
  · rw [T.deltaIntegral_of_gt _ hab, T.deltaIntegral_of_gt _ hab,
      L.integral_comp_comm (hf.integrableOn_Ico hb ha), map_neg]

/-- Fundamental theorem of calculus on `[a, b]` with the derivative only required on `[a, b)`. -/
theorem deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico {T : TimeScale} {F f : ℝ → E}
    (hf : T.IsRdContinuous f) (hFc : ContinuousOn F (T : Set ℝ)) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≤ b)
    (hF : ∀ t ∈ T, a ≤ t → t < b → T.HasDeltaDerivAt F (f t) t) :
    T.deltaIntegral f a b = F b - F a := by
  set G : ℝ → E := fun s ↦ F s - T.deltaIntegral f a s with hG
  have hle := T.norm_sub_le_of_hasDeltaDerivAt (f := G) (M := 0) ha hb hab
    (fun t ht hat htb ↦ ⟨0, by
      simpa using (hF t ht hat htb).sub (T.hasDeltaDerivAt_deltaIntegral hf ha ht), by simp⟩)
    (fun _ ↦ (hFc b hb).sub ((T.hasDeltaDerivAt_deltaIntegral hf ha hb).continuousWithinAt hb))
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, hG, deltaIntegral_self, sub_zero] at hle
  rw [← hle]; abel

end Local

/-- `e_λ(σ(t), t₀) = (1 + μ(t) λ(t)) e_λ(t, t₀)` assuming only `1 + μ(t) λ(t) ≠ 0` at `t`. -/
theorem deltaExp_sigma_of_ne {T : TimeScale} {p : ℝ → ℂ} (hp : T.IsRdContinuous p) {t t₀ : ℝ}
    (ht : t ∈ T) (ht₀ : t₀ ∈ T) (hne : 1 + (T.μ t : ℂ) * p t ≠ 0) :
    T.deltaExp p (T.σ t) t₀ = (1 + (T.μ t : ℂ) * p t) * T.deltaExp p t t₀ := by
  unfold deltaExp
  have hcyl : T.IsRdContinuous (fun s ↦ cylinder (T.μ s) (p s)) := T.isRdContinuous_cylinder hp
  rw [← T.deltaIntegral_add_adjacent hcyl ht₀ ht (T.sigma_mem ht), Complex.exp_add,
    T.deltaIntegral_sigma _ ht, mul_comm]
  congr 1
  simpa only [Complex.real_smul] using exp_mul_cylinder hne

/-- `e_λ(·, t₀)` is continuous on `T` for every rd-continuous `λ` (no regressivity needed). -/
theorem continuousOn_deltaExp' {T : TimeScale} {p : ℝ → ℂ} (hp : T.IsRdContinuous p) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) : ContinuousOn (fun t ↦ T.deltaExp p t t₀) (T : Set ℝ) := by
  intro t ht
  have hF := T.hasDeltaDerivAt_deltaIntegral (T.isRdContinuous_cylinder hp) ht₀ ht
  exact Complex.continuous_exp.continuousAt.comp_continuousWithinAt (hF.continuousWithinAt ht)

/-- `e_λ(·, t₀)^Δ(t) = λ(t) e_λ(t, t₀)` assuming only `1 + μ(t) λ(t) ≠ 0` at `t`. -/
theorem hasDeltaDerivAt_deltaExp_of_ne {T : TimeScale} {p : ℝ → ℂ} (hp : T.IsRdContinuous p)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) (hne : 1 + (T.μ t : ℂ) * p t ≠ 0) :
    T.HasDeltaDerivAt (fun s ↦ T.deltaExp p s t₀) (p t * T.deltaExp p t t₀) t := by
  let F : ℝ → ℂ := fun s ↦ T.deltaIntegral (fun u ↦ cylinder (T.μ u) (p u)) t₀ s
  have hF : T.HasDeltaDerivAt F (cylinder (T.μ t) (p t)) t :=
    T.hasDeltaDerivAt_deltaIntegral (T.isRdContinuous_cylinder hp) ht₀ ht
  rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
  · rw [T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ] at hF ⊢
    have hμ0 : T.μ t = 0 := (T.mu_eq_zero_iff t).mpr hσ
    rw [hμ0, cylinder_zero] at hF
    have hcomp := (Complex.hasDerivAt_exp (F t)).comp_hasDerivWithinAt t hF
    simpa only [Function.comp_def, deltaExp, F, mul_comm (Complex.exp _)] using hcomp
  · rw [T.hasDeltaDerivAt_iff_of_isRightScattered hrs]
    refine ⟨Complex.continuous_exp.continuousAt.comp_continuousWithinAt
      (hF.continuousWithinAt ht), ?_⟩
    rw [deltaExp_sigma_of_ne hp ht ht₀ hne]
    have hμne : (T.μ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrs.mu_pos.ne'
    simp only [Complex.real_smul, Complex.ofReal_inv]
    field_simp [hμne]
    ring

/-! ### The transition operator -/

section Transition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The forward transition operator `Φ_A(t, τ) ξ`, `t ≥ τ`: the value at `t` of a forward
solution of `x^Δ = A(t) x`, `x(τ) = ξ` (unique for `t ≥ τ` by `PSW.IntSol.eq_transition`; junk
for `t < τ` or when no solution exists). -/
noncomputable def transition (T : TimeScale) (A : ℝ → E →L[ℝ] E) (t τ : ℝ) (ξ : E) : E :=
  (Classical.epsilon fun y : ℝ → E ↦ IntSol T A (fun _ ↦ 0) τ y ∧ y τ = ξ) t

theorem intSol_transition_and {T : TimeScale} {A : ℝ → E →L[ℝ] E} (hA : T.IsRdContinuous A)
    {τ : ℝ} (hτ : τ ∈ T) (ξ : E) :
    IntSol T A (fun _ ↦ 0) τ (fun t ↦ transition T A t τ ξ) ∧ transition T A τ τ ξ = ξ :=
  Classical.epsilon_spec (exists_intSol hA (isRdContinuous_const T 0) hτ ξ)

/-- `t ↦ Φ_A(t, τ) ξ` solves `x^Δ = A x`, `x(τ) = ξ`, forward from `τ`. -/
theorem intSol_transition {T : TimeScale} {A : ℝ → E →L[ℝ] E} (hA : T.IsRdContinuous A)
    {τ : ℝ} (hτ : τ ∈ T) (ξ : E) :
    IntSol T A (fun _ ↦ 0) τ (fun t ↦ transition T A t τ ξ) :=
  (intSol_transition_and hA hτ ξ).1

@[simp] theorem transition_self {T : TimeScale} {A : ℝ → E →L[ℝ] E} (hA : T.IsRdContinuous A)
    {τ : ℝ} (hτ : τ ∈ T) (ξ : E) : transition T A τ τ ξ = ξ :=
  (intSol_transition_and hA hτ ξ).2

/-- Forward uniqueness: every forward solution is given by the transition operator. -/
theorem _root_.TimeScale.Systems.IntSol.eq_transition {T : TimeScale} {A : ℝ → E →L[ℝ] E} (hA : T.IsRdContinuous A)
    {τ : ℝ} (hτ : τ ∈ T) {x : ℝ → E} (hx : IntSol T A (fun _ ↦ 0) τ x) :
    ∀ t ∈ T, τ ≤ t → x t = transition T A t τ (x τ) := by
  have h0 : T.IsRdContinuous (fun _ : ℝ ↦ (0 : E)) := isRdContinuous_const T 0
  have hd := hx.sub hA h0 hτ (intSol_transition hA hτ (x τ))
  intro t ht hτt
  have := hd.eq_zero_fwd hA hτ (by simp [transition_self hA hτ]) t ht hτt
  exact sub_eq_zero.mp this

/-- The transition operator is additive. -/
theorem transition_add {T : TimeScale} {A : ℝ → E →L[ℝ] E} (hA : T.IsRdContinuous A)
    {τ : ℝ} (hτ : τ ∈ T) (ξ η : E) {t : ℝ} (ht : t ∈ T) (hτt : τ ≤ t) :
    transition T A t τ (ξ + η) = transition T A t τ ξ + transition T A t τ η := by
  have h0 : T.IsRdContinuous (fun _ : ℝ ↦ (0 : E)) := isRdContinuous_const T 0
  have hs := (intSol_transition hA hτ ξ).add_hom hA h0 hτ (intSol_transition hA hτ η)
  rw [hs.eq_transition hA hτ t ht hτt, transition_self hA hτ, transition_self hA hτ]

/-- The transition operator is `ℝ`-homogeneous. -/
theorem transition_smul {T : TimeScale} {A : ℝ → E →L[ℝ] E} (hA : T.IsRdContinuous A)
    {τ : ℝ} (hτ : τ ∈ T) (c : ℝ) (ξ : E) {t : ℝ} (ht : t ∈ T) (hτt : τ ≤ t) :
    transition T A t τ (c • ξ) = c • transition T A t τ ξ := by
  have h0 : T.IsRdContinuous (fun _ : ℝ ↦ (0 : E)) := isRdContinuous_const T 0
  have hs' := (intSol_transition hA hτ ξ).linear_comb hA h0 h0 hτ (intSol_transition hA hτ ξ) c 0
  have hs : IntSol T A (fun _ ↦ 0) τ (fun s ↦ c • transition T A s τ ξ) := by
    convert hs' using 2 <;> simp
  rw [hs.eq_transition hA hτ t ht hτt, transition_self hA hτ]

/-- The cocycle property `Φ(t, s) Φ(s, τ) = Φ(t, τ)` for `τ ≤ s ≤ t`. -/
theorem transition_comp {T : TimeScale} {A : ℝ → E →L[ℝ] E} (hA : T.IsRdContinuous A)
    {τ s t : ℝ} (hτ : τ ∈ T) (hs : s ∈ T) (ht : t ∈ T) (hτs : τ ≤ s) (hst : s ≤ t) (ξ : E) :
    transition T A t s (transition T A s τ ξ) = transition T A t τ ξ := by
  have h0 : T.IsRdContinuous (fun _ : ℝ ↦ (0 : E)) := isRdContinuous_const T 0
  have hr := (intSol_transition hA hτ ξ).rebase hA h0 hτ hs hτs
  exact ((hr.eq_transition hA hs t ht hst).symm)

end Transition

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The time-invariant system `x^Δ = A x` (3.5) for a constant complex matrix `A`. -/
noncomputable abbrev constSys (A : Matrix n n ℂ) : ℝ → (n → ℂ) →L[ℝ] (n → ℂ) :=
  fun _ ↦ mulVecCLM A

end Matrix

/-! ### The scalar equation `x^Δ = λ x` -/

/-- `x ↦ λ x` on `ℂ` as a real-linear operator: the scalar equation `x^Δ = λ x` (3.6). -/
noncomputable def scalarOp (l : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ l

@[simp] theorem scalarOp_apply (l z : ℂ) : scalarOp l z = l * z := rfl

/-- The scalar transition operator is `ℂ`-linear: `Φ(t, τ) ξ = Φ(t, τ) 1 · ξ`. -/
theorem transition_scalarOp_eq_mul {T : TimeScale} {l : ℂ} {t τ : ℝ} (hτ : τ ∈ T) (ht : t ∈ T)
    (hτt : τ ≤ t) (ξ : ℂ) :
    transition T (fun _ ↦ scalarOp l) t τ ξ = transition T (fun _ ↦ scalarOp l) t τ 1 * ξ := by
  have hA : T.IsRdContinuous (fun _ : ℝ ↦ scalarOp l) := isRdContinuous_const T _
  have h1 := intSol_transition hA hτ 1
  have hs : IntSol T (fun _ ↦ scalarOp l) (fun _ ↦ 0) τ
      (fun s ↦ ξ * transition T (fun _ ↦ scalarOp l) s τ 1) := by
    refine ⟨continuousOn_const.mul h1.1, fun u hu hτu ↦ ?_⟩
    have e := h1.2 u hu hτu
    simp only [scalarOp_apply, add_zero] at e ⊢
    simp_rw [mul_left_comm l ξ]
    rw [T.deltaIntegral_const_mul, e, mul_add]
  have := hs.eq_transition hA hτ t ht hτt
  simp only [transition_self hA hτ, mul_one] at this
  rw [← this, mul_comm]

/-- If `1 + μ(s) λ ≠ 0` for all `s ∈ [τ, ∞)_T`, the scalar transition operator is multiplication
by `e_λ(t, τ)` for `t ≥ τ`. -/
theorem transition_scalarOp_of_tail {T : TimeScale} {l : ℂ}
    {t τ : ℝ} (hτ : τ ∈ T) (hreg : ∀ s ∈ T, τ ≤ s → 1 + (T.μ s : ℂ) * l ≠ 0) (ht : t ∈ T)
    (hτt : τ ≤ t) (ξ : ℂ) :
    transition T (fun _ ↦ scalarOp l) t τ ξ = T.deltaExp (fun _ ↦ l) t τ * ξ := by
  have hA : T.IsRdContinuous (fun _ : ℝ ↦ scalarOp l) := isRdContinuous_const T _
  have hl : T.IsRdContinuous (fun _ : ℝ ↦ l) := isRdContinuous_const T _
  have hs : IntSol T (fun _ ↦ scalarOp l) (fun _ ↦ 0) τ
      (fun s ↦ ξ * T.deltaExp (fun _ ↦ l) s τ) := by
    refine ⟨continuousOn_const.mul (continuousOn_deltaExp' hl hτ), fun u hu hτu ↦ ?_⟩
    simp only [scalarOp_apply, add_zero, deltaExp_self, mul_one]
    have hc : ContinuousOn (fun s ↦ ξ * T.deltaExp (fun _ ↦ l) s τ) (T : Set ℝ) :=
      continuousOn_const.mul (continuousOn_deltaExp' hl hτ)
    rw [deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico (f := fun s ↦ l * (ξ * T.deltaExp (fun _ ↦ l) s τ))
      (IsRdContinuous.of_continuousOn (continuousOn_const.mul hc)) hc hτ hu hτu]
    · simp
    · intro r hr hτr _
      have := (hasDeltaDerivAt_deltaExp_of_ne hl hτ hr (hreg r hr hτr)).const_mul ξ
      simpa [mul_left_comm] using this
  have := hs.eq_transition hA hτ t ht hτt
  simp only [deltaExp_self, mul_one] at this
  rw [← this, mul_comm]

/-- For regressive `λ`, the scalar transition operator is multiplication by `e_λ(t, τ)`. -/
theorem transition_scalarOp {T : TimeScale} {l : ℂ} (hl : T.IsRegressive (fun _ ↦ l))
    {t τ : ℝ} (hτ : τ ∈ T) (ht : t ∈ T) (hτt : τ ≤ t) (ξ : ℂ) :
    transition T (fun _ ↦ scalarOp l) t τ ξ = T.deltaExp (fun _ ↦ l) t τ * ξ := by
  have hA : T.IsRdContinuous (fun _ : ℝ ↦ scalarOp l) := isRdContinuous_const T _
  have hsol : IsSolution T (fun _ ↦ scalarOp l) (fun _ ↦ 0)
      (fun s ↦ ξ * T.deltaExp (fun _ ↦ l) s τ) := by
    intro u hu
    have := (T.hasDeltaDerivAt_deltaExp hl hτ hu.1).const_mul ξ
    simpa [mul_left_comm] using this
  have hint := hsol.intSol hA (isRdContinuous_const T 0) hτ
  have := hint.eq_transition hA hτ t ht hτt
  simp only [deltaExp_self, mul_one] at this
  rw [← this, mul_comm]

/-- If `1 + μ(s) λ = 0` at some `s ∈ [τ, t)`, then the scalar solution started at `τ` vanishes at
`t > s` (the solution jumps to `0` at `σ(s)`; proof of Proposition 3.1, (⇐)). -/
theorem transition_scalarOp_eq_zero {T : TimeScale} {l : ℂ} {s t τ : ℝ} (hτ : τ ∈ T)
    (hs : s ∈ T) (ht : t ∈ T) (hτs : τ ≤ s) (hst : s < t)
    (hzero : 1 + (T.μ s : ℂ) * l = 0) (ξ : ℂ) :
    transition T (fun _ ↦ scalarOp l) t τ ξ = 0 := by
  have hA : T.IsRdContinuous (fun _ : ℝ ↦ scalarOp l) := isRdContinuous_const T _
  have h0 : T.IsRdContinuous (fun _ : ℝ ↦ (0 : ℂ)) := isRdContinuous_const T 0
  have hsol := intSol_transition hA hτ ξ
  have hσ : transition T (fun _ ↦ scalarOp l) (T.σ s) τ ξ = 0 := by
    have := hsol.sigma hA h0 hτ hs hτs
    simp only [scalarOp_apply, add_zero] at this
    rw [this, Complex.real_smul]
    linear_combination (transition T (fun _ ↦ scalarOp l) s τ ξ) * hzero
  have hσT : T.σ s ∈ T := T.sigma_mem hs
  have hr := hsol.rebase hA h0 hτ hσT (hτs.trans (T.le_sigma s))
  exact hr.eq_zero_fwd hA hσT hσ t ht (T.sigma_le_of_lt ht hst)

/-! ### Constant matrix systems -/

section Eigen

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Along an eigenvector `A v = λ v`, `Φ_A(t, τ) v = Φ_λ(t, τ) 1 · v`, where `Φ_λ` is the
transition operator of the scalar equation `x^Δ = λ x` (no regressivity needed). -/
theorem transition_const_eigen {T : TimeScale} {A : Matrix n n ℂ} {c : ℂ} {v : n → ℂ}
    (hv : A *ᵥ v = c • v) {t τ : ℝ} (hτ : τ ∈ T) (ht : t ∈ T) (hτt : τ ≤ t) :
    transition T (constSys A) t τ v = transition T (fun _ ↦ scalarOp c) t τ 1 • v := by
  have hA : T.IsRdContinuous (constSys A) := isRdContinuous_const T _
  have hc : T.IsRdContinuous (fun _ : ℝ ↦ scalarOp c) := isRdContinuous_const T _
  have hφ := intSol_transition hc hτ 1
  set φ := fun s ↦ transition T (fun _ ↦ scalarOp c) s τ 1
  let L : ℂ →L[ℝ] (n → ℂ) := (ContinuousLinearMap.id ℝ ℂ).smulRight v
  have hx : IntSol T (constSys A) (fun _ ↦ 0) τ (fun s ↦ φ s • v) := by
    refine ⟨L.continuous.comp_continuousOn hφ.1, fun u hu hτu ↦ ?_⟩
    have e : φ u = φ τ + T.deltaIntegral (fun s ↦ c * φ s) τ u := by simpa using hφ.2 u hu hτu
    have hrd : T.IsRdContinuous (fun s ↦ c * φ s) :=
      IsRdContinuous.of_continuousOn (continuousOn_const.mul hφ.1)
    have := deltaIntegral_clm L hrd hτ hu
    simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at this
    simp only [constSys, mulVecCLM_apply, add_zero, Matrix.mulVec_smul, hv, smul_smul]
    rw [e, add_smul, ← this]
    congr 2
    funext s; rw [mul_comm]
  have := hx.eq_transition hA hτ t ht hτt
  have h1 : φ τ = 1 := transition_self hc hτ 1
  rw [h1, one_smul] at this
  exact this.symm

/-- The transition operator of a constant system is `ℂ`-homogeneous. -/
theorem transition_const_csmul {T : TimeScale} {A : Matrix n n ℂ} (c : ℂ) (ξ : n → ℂ)
    {t τ : ℝ} (hτ : τ ∈ T) (ht : t ∈ T) (hτt : τ ≤ t) :
    transition T (constSys A) t τ (c • ξ) = c • transition T (constSys A) t τ ξ := by
  have hA : T.IsRdContinuous (constSys A) := isRdContinuous_const T _
  have hy := intSol_transition hA hτ ξ
  set y := fun s ↦ transition T (constSys A) s τ ξ
  have hrd : T.IsRdContinuous (fun s ↦ A *ᵥ y s) := by
    simpa using rd_integrand hA (isRdContinuous_const T (0 : n → ℂ)) hy.1
  have hx : IntSol T (constSys A) (fun _ ↦ 0) τ (fun s ↦ c • y s) := by
    refine ⟨(continuous_const_smul c).comp_continuousOn hy.1, fun u hu hτu ↦ ?_⟩
    have e : y u = y τ + T.deltaIntegral (fun s ↦ A *ᵥ y s) τ u := by simpa using hy.2 u hu hτu
    have := deltaIntegral_mulVec (c • 1 : Matrix n n ℂ) hrd hτ hu
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec] at this
    simp only [constSys, mulVecCLM_apply, add_zero, Matrix.mulVec_smul]
    rw [e, smul_add, this]
  have := hx.eq_transition hA hτ t ht hτt
  rw [show c • y τ = c • ξ from congrArg _ (transition_self hA hτ ξ)] at this
  exact this.symm

theorem transition_const_zero {T : TimeScale} {A : Matrix n n ℂ} {t τ : ℝ} (hτ : τ ∈ T)
    (ht : t ∈ T) (hτt : τ ≤ t) : transition T (constSys A) t τ 0 = 0 := by
  simpa using transition_const_csmul (A := A) 0 0 hτ ht hτt

theorem transition_const_sum {T : TimeScale} {A : Matrix n n ℂ} {ι : Type*} (s : Finset ι)
    (ξ : ι → n → ℂ) {t τ : ℝ} (hτ : τ ∈ T) (ht : t ∈ T) (hτt : τ ≤ t) :
    transition T (constSys A) t τ (∑ i ∈ s, ξ i) = ∑ i ∈ s, transition T (constSys A) t τ (ξ i) := by
  classical
  have hA : T.IsRdContinuous (constSys A) := isRdContinuous_const T _
  induction s using Finset.induction_on with
  | empty => simpa using transition_const_zero hτ ht hτt
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, transition_add hA hτ _ _ ht hτt, ih]

/-- **Theorem 4.1.** If `A(t) = S J(t) S⁻¹` with `S` constant and invertible, then
`Φ_A(t, τ) = S Φ_J(t, τ) S⁻¹` for `t ≥ τ`. -/
theorem transition_similar {T : TimeScale} {A J : ℝ → Matrix n n ℂ} {S : Matrix n n ℂ}
    (hS : IsUnit S) (hAJ : ∀ t ∈ T, A t = S * J t * S⁻¹)
    (hA : T.IsRdContinuous A) (hJ : T.IsRdContinuous J)
    {t τ : ℝ} (hτ : τ ∈ T) (ht : t ∈ T) (hτt : τ ≤ t) (ξ : n → ℂ) :
    transition T (fun s ↦ mulVecCLM (A s)) t τ ξ =
      S *ᵥ transition T (fun s ↦ mulVecCLM (J s)) t τ (S⁻¹ *ᵥ ξ) := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have hSS' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  have hA' : T.IsRdContinuous (fun s ↦ mulVecCLM (A s)) := hA.comp_continuous continuous_mulVecCLM
  have hJ' : T.IsRdContinuous (fun s ↦ mulVecCLM (J s)) := hJ.comp_continuous continuous_mulVecCLM
  set y := fun s ↦ transition T (fun s ↦ mulVecCLM (J s)) s τ (S⁻¹ *ᵥ ξ) with hydef
  have hy := intSol_transition hJ' hτ (S⁻¹ *ᵥ ξ)
  have hy0 : y τ = S⁻¹ *ᵥ ξ := transition_self hJ' hτ _
  have hrd : T.IsRdContinuous (fun s ↦ J s *ᵥ y s) := by
    have := rd_integrand hJ' (isRdContinuous_const T (0 : n → ℂ)) hy.1
    simpa using this
  have hx : IntSol T (fun s ↦ mulVecCLM (A s)) (fun _ ↦ 0) τ (fun s ↦ S *ᵥ y s) := by
    refine ⟨(mulVecCLM S).continuous.comp_continuousOn hy.1, fun u hu hτu ↦ ?_⟩
    have e : y u = y τ + T.deltaIntegral (fun s ↦ J s *ᵥ y s) τ u := by
      simpa using hy.2 u hu hτu
    simp only [mulVecCLM_apply, add_zero]
    rw [e, Matrix.mulVec_add, ← deltaIntegral_mulVec S hrd hτ hu]
    congr 1
    refine T.deltaIntegral_congr_on (fun r hr ↦ ?_) τ u
    rw [hAJ r hr, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, hSS', Matrix.mul_one]
  have := hx.eq_transition hA' hτ t ht hτt
  rw [hy0, Matrix.mulVec_mulVec, hSS, Matrix.one_mulVec] at this
  exact this.symm

end Eigen

section Fin

variable {T : TimeScale} {d : ℕ}

/-- If every initial value decays at rate `β` (with a constant depending on it), the decay is
uniform: `‖Φ(t, t₀) ξ‖ ≤ K e^{-β(t - t₀)} ‖ξ‖`. -/
theorem exists_unif_of_forall_decay {T : TimeScale} {A : Matrix (Fin d) (Fin d) ℂ} {t₀ β : ℝ}
    (ht₀ : t₀ ∈ T)
    (h : ∀ ξ : Fin d → ℂ, ∃ K, ∀ t ∈ T, t₀ ≤ t →
      ‖transition T (constSys A) t t₀ ξ‖ ≤ K * Real.exp (-β * (t - t₀))) :
    ∃ K ≥ 1, ∀ t ∈ T, t₀ ≤ t → ∀ ξ : Fin d → ℂ,
      ‖transition T (constSys A) t t₀ ξ‖ ≤ K * Real.exp (-β * (t - t₀)) * ‖ξ‖ := by
  choose K hK using fun j : Fin d ↦ h (Pi.single j 1)
  refine ⟨max 1 (∑ j, max (K j) 0), le_max_left _ _, fun t ht ht₀t ξ ↦ ?_⟩
  have hξ : ξ = ∑ j, ξ j • Pi.single j (1 : ℂ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have he : 0 < Real.exp (-β * (t - t₀)) := Real.exp_pos _
  have hΦ : transition T (constSys A) t t₀ ξ =
      ∑ j, ξ j • transition T (constSys A) t t₀ (Pi.single j 1) := by
    conv_lhs => rw [hξ]
    rw [transition_const_sum _ _ ht₀ ht ht₀t]
    simp_rw [transition_const_csmul _ _ ht₀ ht ht₀t]
  rw [hΦ]
  calc ‖∑ j, ξ j • transition T (constSys A) t t₀ (Pi.single j 1)‖
      ≤ ∑ j, ‖ξ j‖ * ‖transition T (constSys A) t t₀ (Pi.single j 1)‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp [norm_smul]
    _ ≤ ∑ j, ‖ξ‖ * (max (K j) 0 * Real.exp (-β * (t - t₀))) := by
        gcongr with j
        · exact norm_le_pi_norm ξ j
        · exact (hK j t ht ht₀t).trans (by gcongr; exact le_max_left _ _)
    _ = (∑ j, max (K j) 0) * Real.exp (-β * (t - t₀)) * ‖ξ‖ := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- `A - λ` commutes with the transition operator of `x^Δ = A x`. -/
theorem mulVec_transition_const {A : Matrix (Fin d) (Fin d) ℂ} (c : ℂ) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (η : Fin d → ℂ) {t : ℝ} (ht : t ∈ T) (ht₀t : t₀ ≤ t) :
    (A - c • 1) *ᵥ transition T (constSys A) t t₀ η =
      transition T (constSys A) t t₀ ((A - c • 1) *ᵥ η) := by
  have hA : T.IsRdContinuous (constSys A) := isRdContinuous_const T _
  have hx := intSol_transition hA ht₀ η
  set N := A - c • 1
  have hcomm : N * A = A * N := by simp [N, sub_mul, mul_sub]
  have hy : IntSol T (constSys A) (fun _ ↦ 0) t₀
      (fun s ↦ N *ᵥ transition T (constSys A) s t₀ η) := by
    refine ⟨(continuous_mulVecCLM_apply N).comp_continuousOn hx.1, fun r hr ht₀r ↦ ?_⟩
    have h := congrArg (mulVecCLM N) (hx.2 r hr ht₀r)
    rw [map_add, ← deltaIntegral_clm (mulVecCLM N) (rd_integrand hA
      (isRdContinuous_const T 0) hx.1) ht₀ hr] at h
    refine h.trans ?_
    congr 1
    refine T.deltaIntegral_congr_on (fun s _ ↦ ?_) t₀ r
    simp only [constSys, mulVecCLM_apply, add_zero, Matrix.mulVec_mulVec, hcomm]
  have := hy.eq_transition hA ht₀ t ht ht₀t
  simpa [transition_self hA ht₀] using this
where
  continuous_mulVecCLM_apply (N : Matrix (Fin d) (Fin d) ℂ) : Continuous (mulVecCLM N) :=
    (mulVecCLM N).continuous

end Fin

/-! ### Block-diagonal systems -/

/-- Multiplying by a reindexed block-diagonal matrix acts block by block. -/
theorem blockDiagonal'_submatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → ℕ} {d : ℕ}
    (M : ∀ i, Matrix (Fin (b i)) (Fin (b i)) ℂ) (e : (Σ i, Fin (b i)) ≃ Fin d) (x : Fin d → ℂ)
    (i : ι) (k : Fin (b i)) :
    ((blockDiagonal' M).submatrix e.symm e.symm *ᵥ x) (e ⟨i, k⟩) =
      (M i *ᵥ fun k' ↦ x (e ⟨i, k'⟩)) k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp [blockDiagonal'_apply]
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    simp [blockDiagonal'_apply, Ne.symm hi']
  · simp

/-- The transition operator of a reindexed block-diagonal system acts block by block. -/
theorem transition_blockDiagonal {T : TimeScale} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → ℕ} {d : ℕ} (M : ℝ → ∀ i, Matrix (Fin (b i)) (Fin (b i)) ℂ)
    (e : (Σ i, Fin (b i)) ≃ Fin d) (hM : ∀ i, T.IsRdContinuous (fun s ↦ M s i))
    {J : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hJ : ∀ t ∈ T, J t = (blockDiagonal' (M t)).submatrix e.symm e.symm)
    (hJc : T.IsRdContinuous J) {t τ : ℝ} (hτ : τ ∈ T) (ht : t ∈ T) (hτt : τ ≤ t)
    (η : Fin d → ℂ) (i : ι) (k : Fin (b i)) :
    transition T (fun s ↦ mulVecCLM (J s)) t τ η (e ⟨i, k⟩) =
      transition T (fun s ↦ mulVecCLM (M s i)) t τ (fun k' ↦ η (e ⟨i, k'⟩)) k := by
  have hM' : ∀ i, T.IsRdContinuous (fun s ↦ mulVecCLM (M s i)) := fun i ↦
    (hM i).comp_continuous continuous_mulVecCLM
  have hJ' : T.IsRdContinuous (fun s ↦ mulVecCLM (J s)) := hJc.comp_continuous continuous_mulVecCLM
  let y : ∀ i, ℝ → Fin (b i) → ℂ := fun i s ↦
    transition T (fun s ↦ mulVecCLM (M s i)) s τ (fun k' ↦ η (e ⟨i, k'⟩))
  have hy : ∀ i, IntSol T (fun s ↦ mulVecCLM (M s i)) (fun _ ↦ 0) τ (y i) := fun i ↦
    intSol_transition (hM' i) hτ _
  let x : ℝ → Fin d → ℂ := fun s j ↦ y (e.symm j).1 s (e.symm j).2
  have hxy : ∀ s i k, x s (e ⟨i, k⟩) = y i s k := fun s i k ↦ by
    show y (e.symm (e ⟨i, k⟩)).1 s (e.symm (e ⟨i, k⟩)).2 = y i s k
    rw [Equiv.symm_apply_apply]
  have hxc : ContinuousOn x (T : Set ℝ) :=
    continuousOn_pi.2 fun j ↦ (continuous_apply _).comp_continuousOn (hy _).1
  have hx0 : x τ = η := by
    funext j
    obtain ⟨⟨i, k⟩, rfl⟩ := e.surjective j
    rw [hxy]
    exact congrFun (transition_self (hM' i) hτ _) k
  have hrdy : ∀ i, T.IsRdContinuous (fun s ↦ M s i *ᵥ y i s) := fun i ↦ by
    simpa using rd_integrand (hM' i) (isRdContinuous_const T (0 : Fin (b i) → ℂ)) (hy i).1
  have hrdx : T.IsRdContinuous (fun s ↦ J s *ᵥ x s) := by
    simpa using rd_integrand hJ' (isRdContinuous_const T (0 : Fin d → ℂ)) hxc
  have hx : IntSol T (fun s ↦ mulVecCLM (J s)) (fun _ ↦ 0) τ x := by
    refine ⟨hxc, fun u hu hτu ↦ ?_⟩
    simp only [mulVecCLM_apply, add_zero]
    funext j
    obtain ⟨⟨i, k⟩, rfl⟩ := e.surjective j
    have h1 := congrFun ((hy i).2 u hu hτu) k
    simp only [mulVecCLM_apply, add_zero] at h1
    rw [Pi.add_apply, hxy, hxy, h1, Pi.add_apply]
    congr 1
    have hc1 := deltaIntegral_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (b i) ↦ ℂ) k)
      (hrdy i) hτ hu
    have hc2 := deltaIntegral_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ)
      (e ⟨i, k⟩)) hrdx hτ hu
    simp only [ContinuousLinearMap.proj_apply] at hc1 hc2
    rw [← hc1, ← hc2]
    refine T.deltaIntegral_congr_on (fun s hs ↦ ?_) τ u
    rw [hJ s hs, blockDiagonal'_submatrix_mulVec]
    congr 2
    funext k'
    exact (hxy s i k').symm
  have := hx.eq_transition hJ' hτ t ht hτt
  rw [hx0] at this
  rw [← this, hxy]

/-- `s^k e^{-α s} ≤ (2/α)^k k! e^{-(α/2) s}` for `s ≥ 0`. -/
theorem pow_mul_exp_neg_le {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) (k : ℕ) :
    s ^ k * Real.exp (-α * s) ≤ (2 / α) ^ k * k.factorial * Real.exp (-(α / 2) * s) := by
  have h1 := Real.pow_div_factorial_le_exp (x := α * s / 2) (by positivity) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ hf] at h1
  have hs' : s ^ k = (2 / α) ^ k * (α * s / 2) ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  calc s ^ k * Real.exp (-α * s) = (2 / α) ^ k * (α * s / 2) ^ k * Real.exp (-α * s) := by
        rw [hs']
    _ ≤ (2 / α) ^ k * (Real.exp (α * s / 2) * k.factorial) * Real.exp (-α * s) := by gcongr
    _ = (2 / α) ^ k * k.factorial * (Real.exp (α * s / 2) * Real.exp (-α * s)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

end TimeScale.Systems
