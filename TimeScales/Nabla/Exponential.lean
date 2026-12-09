/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.LinearEquations
public import TimeScales.Nabla.NablaIntegral
public import TimeScales.Nabla.Regressive

/-!
# The nabla exponential function (Anderson–Bullock–Erbe–Peterson–Tran, §3)

We define the ν-cylinder transformation `ξ̂_h(z) = -(1/h) Log(1 - z h)` (Definition 8) and the
nabla exponential function (Definition 9)
`ê_p(t, s) = exp (∫_s^t ξ̂_{ν(τ)}(p(τ)) ∇τ)`,
and prove its basic properties: the semigroup property (Lemma 10), that `ê_p(·, t₀)` solves
the IVP `y^∇ = p(t) y`, `y(t₀) = 1` (Theorem 12) and is its unique solution (Theorem 13), the
algebraic rules of Theorem 14, and the sign results of Theorem 16(i) and Theorem 20(i)–(iii).

The key bridge is `TimeScale.nablaExp_eq_dual`: `ê_p(t, s)` on `T` equals the delta
exponential `e_{p̃}(-t, -s)` on the dual time scale `-T`, where `p̃(u) = -p(-u)`.

## Main definitions

* `TimeScale.nuCylinder`: the ν-cylinder transformation `ξ̂_h`.
* `TimeScale.nablaExp`: the (complex-valued) nabla exponential `ê_p(t, s)`.
* `TimeScale.nablaExpReal`: its real version for real-valued `p`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

/-! ### The ν-cylinder transformation (Definition 8) -/

/-- The ν-cylinder transformation: `ξ̂_0(z) = z` and `ξ̂_h(z) = -Log(1 - z h) / h` for
`h ≠ 0` (Definition 8, equation (1)). It is related to the Hilger cylinder transformation by
`ξ̂_h(z) = -ξ_h(-z)`. -/
noncomputable def nuCylinder (h : ℝ) (z : ℂ) : ℂ :=
  -cylinder h (-z)

@[simp]
theorem nuCylinder_zero (z : ℂ) : nuCylinder 0 z = z := by
  simp [nuCylinder]

theorem nuCylinder_of_ne_zero {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    nuCylinder h z = -(Complex.log (1 - z * h) / h) := by
  rw [nuCylinder, cylinder_of_ne_zero hh]
  congr 3
  ring

@[simp]
theorem nuCylinder_apply_zero (h : ℝ) : nuCylinder h 0 = 0 := by
  simp [nuCylinder]

/-- `exp(-h ξ̂_h(z)) = 1 - z h` whenever `1 - z h ≠ 0`. -/
theorem exp_neg_mul_nuCylinder {h : ℝ} {z : ℂ} (hne : 1 - (h : ℂ) * z ≠ 0) :
    Complex.exp (-((h : ℂ) * nuCylinder h z)) = 1 - (h : ℂ) * z := by
  rw [nuCylinder, mul_neg, neg_neg]
  have hne' : 1 + (h : ℂ) * -z ≠ 0 := by rwa [mul_neg, ← sub_eq_add_neg]
  rw [exp_mul_cylinder hne', mul_neg, ← sub_eq_add_neg]

/-! ### The nabla exponential function (Definition 9) -/

/-- The nabla exponential function `ê_p(t, s) = exp (∫_s^t ξ̂_{ν(τ)}(p(τ)) ∇τ)`
(Definition 9, equation (2)). -/
noncomputable def nablaExp (T : TimeScale) (p : ℝ → ℂ) (t s : ℝ) : ℂ :=
  Complex.exp (T.nablaIntegral (fun τ ↦ nuCylinder (T.ν τ) (p τ)) s t)

section ComplexExponential

variable (T : TimeScale) {p q : ℝ → ℂ}

/-- **Duality**: `ê_p(t, s)` on `T` is the delta exponential `e_{p̃}(-t, -s)` on `-T`,
where `p̃(u) = -p(-u)`. -/
theorem nablaExp_eq_dual (p : ℝ → ℂ) (t s : ℝ) :
    T.nablaExp p t s = T.dual.deltaExp (fun u ↦ -p (-u)) (-t) (-s) := by
  unfold nablaExp deltaExp nablaIntegral
  congr 1
  have h : (fun u ↦ nuCylinder (T.ν (-u)) (p (-u))) =
      fun u ↦ -cylinder (T.dual.μ u) (-p (-u)) := by
    funext u
    rw [mu_dual, nuCylinder]
  rw [h, T.dual.deltaIntegral_neg, ← T.dual.deltaIntegral_symm]

/-- `ê_p` only depends on the values of `p` on `T`. -/
theorem nablaExp_congr_on {p q : ℝ → ℂ} (h : ∀ s ∈ T, p s = q s) (t s : ℝ) :
    T.nablaExp p t s = T.nablaExp q t s := by
  unfold nablaExp
  rw [T.nablaIntegral_congr_on (fun r hr ↦ by rw [h r hr])]

theorem nablaExp_ne_zero (p : ℝ → ℂ) (t s : ℝ) : T.nablaExp p t s ≠ 0 :=
  Complex.exp_ne_zero _

/-- **Theorem 14(i)**: `ê_p(t, t) = 1`. -/
@[simp]
theorem nablaExp_self (p : ℝ → ℂ) (t : ℝ) : T.nablaExp p t t = 1 := by
  simp [nablaExp]

/-- **Theorem 14(i)**: `ê_0(t, s) = 1`. -/
@[simp]
theorem nablaExp_zero (t s : ℝ) : T.nablaExp 0 t s = 1 := by
  rw [nablaExp_eq_dual]
  have : (fun u : ℝ ↦ -(0 : ℝ → ℂ) (-u)) = 0 := by funext; simp
  rw [this, deltaExp_zero]

/-- `ê_p(t, s)⁻¹ = ê_p(s, t)`. -/
theorem nablaExp_inv (p : ℝ → ℂ) (t s : ℝ) : (T.nablaExp p t s)⁻¹ = T.nablaExp p s t := by
  rw [nablaExp_eq_dual, nablaExp_eq_dual, deltaExp_inv]

/-- **Lemma 10 / Theorem 14(v) (semigroup property)**: `ê_p(t, u) ê_p(u, s) = ê_p(t, s)`. -/
theorem nablaExp_mul_nablaExp (hp : T.IsLdContinuous p) {t u s : ℝ}
    (ht : t ∈ T) (hu : u ∈ T) (hs : s ∈ T) :
    T.nablaExp p t u * T.nablaExp p u s = T.nablaExp p t s := by
  simp only [nablaExp_eq_dual]
  exact T.dual.deltaExp_mul_deltaExp hp.dual.neg (by simpa using ht) (by simpa using hu)
    (by simpa using hs)

/-- **Theorem 14(ii)**: `ê_p(ρ(t), s) = (1 - ν(t) p(t)) ê_p(t, s)`. -/
theorem nablaExp_rho (hp : T.IsNuRegressive p) {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    T.nablaExp p (T.ρ t) s = (1 - T.ν t • p t) * T.nablaExp p t s := by
  simp only [nablaExp_eq_dual]
  have := T.dual.deltaExp_sigma hp.dual (t := -t) (t₀ := -s) (by simpa using ht)
    (by simpa using hs)
  rw [sigma_neg_dual, mu_neg_dual, neg_neg, smul_neg, ← sub_eq_add_neg] at this
  exact this

/-- **Theorem 12**: for `p ∈ ℛ_ν`, `ê_p(·, t₀)` solves `y^∇ = p(t) y` at every `t ∈ T`. -/
theorem hasNablaDerivAt_nablaExp (hp : T.IsNuRegressive p) {t₀ t : ℝ} (ht₀ : t₀ ∈ T)
    (ht : t ∈ T) :
    T.HasNablaDerivAt (fun s ↦ T.nablaExp p s t₀) (p t * T.nablaExp p t t₀) t := by
  have h := T.dual.hasDeltaDerivAt_deltaExp hp.dual (t₀ := -t₀) (t := -t) (by simpa using ht₀)
    (by simpa using ht)
  have := HasNablaDerivAt.of_dual (T := T) (f := fun s ↦ T.nablaExp p s t₀)
    (h.congr (by simpa using ht) fun u _ ↦ by rw [nablaExp_eq_dual, neg_neg])
  simpa [nablaExp_eq_dual] using this

theorem continuousOn_nablaExp (hp : T.IsNuRegressive p) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ContinuousOn (fun t ↦ T.nablaExp p t t₀) (T : Set ℝ) :=
  fun _ ht ↦ (T.hasNablaDerivAt_nablaExp hp ht₀ ht).continuousWithinAt ht

/-- **Theorem 13 (uniqueness)**: if `y^∇ = p y` on `T_κ`, then `y(t) = y(t₀) ê_p(t, t₀)`. -/
theorem eq_mul_nablaExp_of_hasNablaDerivAt (hp : T.IsNuRegressive p) {y : ℝ → ℂ}
    (hy : ∀ t ∈ T.kappaNabla, T.HasNablaDerivAt y (p t * y t) t)
    {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    y t = y t₀ * T.nablaExp p t t₀ := by
  have := T.dual.eq_mul_deltaExp_of_hasDeltaDerivAt hp.dual (y := fun u ↦ y (-u))
    (fun u hu ↦ by
      have := (hy (-u) ((T.mem_kappa_dual_iff).mp hu)).dual
      simpa using this) (t := -t) (t₀ := -t₀) (by simpa using ht) (by simpa using ht₀)
  simpa [nablaExp_eq_dual] using this

/-- **Theorems 12–13** combined: `ê_p(·, t₀)` is the unique solution of `y^∇ = p y`,
`y(t₀) = 1`. -/
theorem eq_nablaExp_of_hasNablaDerivAt (hp : T.IsNuRegressive p) {y : ℝ → ℂ}
    (hy : ∀ t ∈ T.kappaNabla, T.HasNablaDerivAt y (p t * y t) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (hy₀ : y t₀ = 1) {t : ℝ} (ht : t ∈ T) :
    y t = T.nablaExp p t t₀ := by
  rw [T.eq_mul_nablaExp_of_hasNablaDerivAt hp hy ht ht₀, hy₀, one_mul]

/-- **Theorem 14(vi)**: `ê_p(t, s) ê_q(t, s) = ê_{p ⊕_ν q}(t, s)`. -/
theorem nablaExp_nuCirclePlus (hp : T.IsNuRegressive p) (hq : T.IsNuRegressive q)
    {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    T.nablaExp (T.nuCirclePlus p q) t s = T.nablaExp p t s * T.nablaExp q t s := by
  simp only [nablaExp_eq_dual]
  have hfun : (fun u ↦ -T.nuCirclePlus p q (-u)) =
      T.dual.circlePlus (fun u ↦ -p (-u)) (fun u ↦ -q (-u)) := by
    funext u; exact T.nuCirclePlus_dual p q u
  rw [hfun]
  exact T.dual.deltaExp_circlePlus hp.dual hq.dual (by simpa using ht) (by simpa using hs)

/-- **Theorem 14(iii)**: `1 / ê_p(t, s) = ê_{⊖_ν p}(t, s)`. -/
theorem nablaExp_nuCircleMinus (hp : T.IsNuRegressive p) {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    T.nablaExp (T.nuCircleMinus p) t s = (T.nablaExp p t s)⁻¹ := by
  simp only [nablaExp_eq_dual]
  have hfun : (fun u ↦ -T.nuCircleMinus p (-u)) = T.dual.circleMinus (fun u ↦ -p (-u)) := by
    funext u; exact T.nuCircleMinus_dual p u
  rw [hfun]
  exact T.dual.deltaExp_circleMinus hp.dual (by simpa using ht) (by simpa using hs)

/-- **Theorem 14(iv)**: `ê_p(t, s) = 1 / ê_p(s, t) = ê_{⊖_ν p}(s, t)`. -/
theorem nablaExp_eq_nablaExp_nuCircleMinus_swap (hp : T.IsNuRegressive p) {t s : ℝ}
    (ht : t ∈ T) (hs : s ∈ T) :
    T.nablaExp p t s = (T.nablaExp p s t)⁻¹ ∧
      T.nablaExp p t s = T.nablaExp (T.nuCircleMinus p) s t := by
  refine ⟨by rw [nablaExp_inv], ?_⟩
  rw [T.nablaExp_nuCircleMinus hp hs ht, nablaExp_inv]

/-- **Theorem 14(vii)**: `ê_p(t, s) / ê_q(t, s) = ê_{p ⊖_ν q}(t, s)`. -/
theorem nablaExp_nuCircleSub (hp : T.IsNuRegressive p) (hq : T.IsNuRegressive q)
    {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    T.nablaExp (T.nuCircleSub p q) t s = T.nablaExp p t s / T.nablaExp q t s := by
  unfold nuCircleSub
  rw [T.nablaExp_nuCirclePlus hp hq.nuCircleMinus ht hs, T.nablaExp_nuCircleMinus hq ht hs,
    div_eq_mul_inv]

/-- **Theorem 14(viii)**: `(1 / ê_p(·, s))^∇ = -p / ê_p^ρ(·, s)`. -/
theorem hasNablaDerivAt_inv_nablaExp (hp : T.IsNuRegressive p) {s t : ℝ} (hs : s ∈ T)
    (ht : t ∈ T) :
    T.HasNablaDerivAt (fun r ↦ (T.nablaExp p r s)⁻¹) (-p t / T.nablaExp p (T.ρ t) s) t := by
  have h := (T.hasNablaDerivAt_nablaExp hp hs ht).inv ht (T.nablaExp_ne_zero p t s)
    (T.nablaExp_ne_zero p (T.ρ t) s)
  convert h using 1
  have h1 := T.nablaExp_ne_zero p t s
  have h2 := T.nablaExp_ne_zero p (T.ρ t) s
  field_simp

/-- Nabla derivative of `ê_p(t, ·)` in its second argument (used for variation of constants):
`(ê_p(t, ·))^∇(r) = -p(r) ê_p(t, ρ(r))`. -/
theorem hasNablaDerivAt_nablaExp_second (hp : T.IsNuRegressive p) {t r : ℝ} (ht : t ∈ T)
    (hr : r ∈ T) :
    T.HasNablaDerivAt (fun r ↦ T.nablaExp p t r) (-p r * T.nablaExp p t (T.ρ r)) r := by
  have h := (T.hasNablaDerivAt_inv_nablaExp hp ht hr).const_mul (T.nablaExp p t t)
  refine (h.congr hr fun r' _ ↦ by rw [nablaExp_self, one_mul, nablaExp_inv]).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) rfl |>.congr hr (fun _ _ ↦ rfl) |> fun h ↦ ?_
  convert h using 1
  rw [nablaExp_self, one_mul, ← nablaExp_inv, div_eq_mul_inv]

end ComplexExponential

/-! ### The real nabla exponential and its sign (Theorems 16 and 20) -/

section RealExponential

variable (T : TimeScale) {p : ℝ → ℝ}

/-- The real-valued nabla exponential `ê_p(t, s)` for `p : ℝ → ℝ`. -/
noncomputable def nablaExpReal (p : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (T.nablaExp (fun r ↦ (p r : ℂ)) t s).re

theorem nablaExpReal_eq_dual (p : ℝ → ℝ) (t s : ℝ) :
    T.nablaExpReal p t s = T.dual.deltaExpReal (fun u ↦ -p (-u)) (-t) (-s) := by
  unfold nablaExpReal deltaExpReal
  rw [nablaExp_eq_dual]
  congr 3
  funext u
  push_cast
  ring

theorem IsNuRegressive.ofReal (hp : T.IsNuRegressive p) :
    T.IsNuRegressive (fun s ↦ (p s : ℂ)) where
  ldContinuous := hp.ldContinuous.comp_continuous Complex.continuous_ofReal
  regressive t ht := by
    have := hp.regressive t ht
    rw [Complex.real_smul]
    exact_mod_cast this

theorem ofReal_nablaExpReal (hp : T.IsNuRegressive p) {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    (T.nablaExpReal p t s : ℂ) = T.nablaExp (fun r ↦ (p r : ℂ)) t s := by
  rw [nablaExpReal_eq_dual, T.dual.ofReal_deltaExpReal hp.dual (by simpa using ht)
    (by simpa using hs), nablaExp_eq_dual]
  congr 1
  funext u
  push_cast
  ring

@[simp]
theorem nablaExpReal_self (p : ℝ → ℝ) (t : ℝ) : T.nablaExpReal p t t = 1 := by
  simp [nablaExpReal]

theorem nablaExpReal_ne_zero (hp : T.IsNuRegressive p) {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    T.nablaExpReal p t s ≠ 0 := by
  rw [nablaExpReal_eq_dual]
  exact T.dual.deltaExpReal_ne_zero hp.dual (by simpa using ht) (by simpa using hs)

theorem nablaExpReal_rho (hp : T.IsNuRegressive p) {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    T.nablaExpReal p (T.ρ t) s = (1 - T.ν t * p t) * T.nablaExpReal p t s := by
  simp only [nablaExpReal_eq_dual]
  have := T.dual.deltaExpReal_sigma hp.dual (t := -t) (t₀ := -s) (by simpa using ht)
    (by simpa using hs)
  rw [sigma_neg_dual, mu_neg_dual, neg_neg] at this
  rw [this]
  ring

theorem hasNablaDerivAt_nablaExpReal (hp : T.IsNuRegressive p) {t₀ t : ℝ} (ht₀ : t₀ ∈ T)
    (ht : t ∈ T) :
    T.HasNablaDerivAt (fun s ↦ T.nablaExpReal p s t₀) (p t * T.nablaExpReal p t t₀) t := by
  have h := T.dual.hasDeltaDerivAt_deltaExpReal hp.dual (t₀ := -t₀) (t := -t)
    (by simpa using ht₀) (by simpa using ht)
  have := HasNablaDerivAt.of_dual (T := T) (f := fun s ↦ T.nablaExpReal p s t₀)
    (h.congr (by simpa using ht) fun u _ ↦ by rw [nablaExpReal_eq_dual, neg_neg])
  simpa [nablaExpReal_eq_dual] using this

/-- **Theorem 13 (real version)**: uniqueness for `y^∇ = p y` with real `y`. -/
theorem eq_mul_nablaExpReal_of_hasNablaDerivAt (hp : T.IsNuRegressive p) {y : ℝ → ℝ}
    (hy : ∀ t ∈ T.kappaNabla, T.HasNablaDerivAt y (p t * y t) t)
    {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    y t = y t₀ * T.nablaExpReal p t t₀ := by
  have := T.dual.eq_mul_deltaExpReal_of_hasDeltaDerivAt hp.dual (y := fun u ↦ y (-u))
    (fun u hu ↦ by
      have := (hy (-u) ((T.mem_kappa_dual_iff).mp hu)).dual
      simpa using this) (t := -t) (t₀ := -t₀) (by simpa using ht) (by simpa using ht₀)
  simpa [nablaExpReal_eq_dual] using this

/-- Semigroup property for the real nabla exponential. -/
theorem nablaExpReal_mul_nablaExpReal (hp : T.IsNuRegressive p) {t u s : ℝ}
    (ht : t ∈ T) (hu : u ∈ T) (hs : s ∈ T) :
    T.nablaExpReal p t u * T.nablaExpReal p u s = T.nablaExpReal p t s := by
  apply Complex.ofReal_injective
  push_cast
  rw [T.ofReal_nablaExpReal hp ht hu, T.ofReal_nablaExpReal hp hu hs,
    T.ofReal_nablaExpReal hp ht hs]
  exact T.nablaExp_mul_nablaExp hp.ofReal.ldContinuous ht hu hs

theorem IsNuPosRegressive.dual (hp : T.IsNuPosRegressive p) :
    T.dual.IsPosRegressive (fun u ↦ -p (-u)) where
  rdContinuous := hp.ldContinuous.dual.neg
  posRegressive u hu := by
    have := hp.posRegressive (-u) ((T.mem_kappa_dual_iff).mp hu)
    rw [mu_dual]
    linarith

/-- **Theorem 16(i) / Theorem 20(i)**: for `p ∈ ℛ_ν^+`, `ê_p(t, t₀) > 0`. -/
theorem nablaExpReal_pos (hp : T.IsNuPosRegressive p) {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ T) :
    0 < T.nablaExpReal p t t₀ := by
  rw [nablaExpReal_eq_dual]
  exact T.dual.deltaExpReal_pos (IsNuPosRegressive.dual T hp) (by simpa using ht)
    (by simpa using ht₀)

/-- **Theorem 20(ii)**: if `1 - ν(t) p(t) < 0` then `ê_p(ρ(t), t₀) ê_p(t, t₀) < 0`. -/
theorem nablaExpReal_rho_mul_neg (hp : T.IsNuRegressive p) {t t₀ : ℝ} (ht : t ∈ T)
    (ht₀ : t₀ ∈ T) (hneg : 1 - T.ν t * p t < 0) :
    T.nablaExpReal p (T.ρ t) t₀ * T.nablaExpReal p t t₀ < 0 := by
  rw [T.nablaExpReal_rho hp ht ht₀, mul_assoc]
  exact mul_neg_of_neg_of_pos hneg (mul_self_pos.mpr (T.nablaExpReal_ne_zero hp ht ht₀))

/-- **Theorem 20(iii)**: if `1 - ν p < 0` on `T_κ`, then `ê_p(·, t₀)` changes sign at every
point of `T_κ`. -/
theorem nablaExpReal_changes_sign (hp : T.IsNuRegressive p) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hneg : ∀ t ∈ T.kappaNabla, 1 - T.ν t * p t < 0) :
    ∀ t ∈ T.kappaNabla, T.nablaExpReal p (T.ρ t) t₀ * T.nablaExpReal p t t₀ < 0 :=
  fun t ht ↦ T.nablaExpReal_rho_mul_neg hp ht.1 ht₀ (hneg t ht)

end RealExponential

end TimeScale
