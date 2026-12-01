/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.Normed.Algebra.Basic
public import TimeScales.RdContinuous

/-!
# Regressive Functions and the Regressive Group

This file formalizes Section 2.1 (and positively regressive functions from Section 2.2)
of Martin Bohner and Allan Peterson, *Dynamic Equations on Time Scales: An Introduction with
Applications* (Birkhäuser, 2001).

## Main definitions

* `TimeScale.IsRegressive T p`: `p : ℝ → 𝕂` is rd-continuous on `T` and satisfies
  `1 + μ(t) • p(t) ≠ 0` for all `t ∈ T^κ` (Definition 2.25).
* `TimeScale.circlePlus` (`⊕`), `TimeScale.circleMinus` (`⊖`), `TimeScale.circleSub`:
  the regressive group operations `p ⊕ q = p + q + μ p q`, `⊖ p = -p / (1 + μ p)`,
  and `p ⊖ q = p ⊕ (⊖ q)` (Definition 2.27).
* `TimeScale.Regressive T 𝕂`: the bundled abelian group `(\mathcal{R}, ⊕)` of regressive
  functions on `T`, equipped with a Mathlib `AddCommGroup` instance (Theorem 2.26).
* `TimeScale.IsPosRegressive T p`: positively regressive real functions `p ∈ \mathcal{R}^+`,
  satisfying `1 + μ(t) * p(t) > 0` for all `t ∈ T^κ` (Definition 2.45).
* `TimeScale.Regressive.posSubgroup`: the subgroup `(\mathcal{R}^+, ⊕)` of `Regressive T ℝ`
  as a Mathlib `AddSubgroup` (Theorem 2.46).
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

section RegressiveDefs

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]

/-- A function `p : ℝ → 𝕂` is *regressive* on `T` (`p ∈ ℛ(T, 𝕂)`, Bohner & Peterson,
Definition 2.25) if `p` is rd-continuous on `T` and `1 + μ(t) • p(t) ≠ 0` for all `t ∈ T^κ`. -/
structure IsRegressive (T : TimeScale) (p : ℝ → 𝕂) : Prop where
  /-- `p` is rd-continuous on `T`. -/
  rdContinuous : T.IsRdContinuous p
  /-- `1 + μ(t) • p(t) ≠ 0` for all `t ∈ T^κ`. -/
  regressive : ∀ t ∈ T.kappa, 1 + T.μ t • p t ≠ 0

/-- Circle-plus addition `p ⊕ q = p + q + μ • (p * q)` (Definition 2.27). -/
noncomputable def circlePlus (T : TimeScale) (p q : ℝ → 𝕂) : ℝ → 𝕂 :=
  fun t ↦ p t + q t + T.μ t • (p t * q t)

/-- Circle-minus negation `⊖ p = -p / (1 + μ • p)` (Definition 2.27). -/
noncomputable def circleMinus (T : TimeScale) (p : ℝ → 𝕂) : ℝ → 𝕂 :=
  fun t ↦ -p t / (1 + T.μ t • p t)

/-- Circle-minus subtraction `p ⊖ q = p ⊕ (⊖ q)` (Exercise 2.28). -/
noncomputable def circleSub (T : TimeScale) (p q : ℝ → 𝕂) : ℝ → 𝕂 :=
  T.circlePlus p (T.circleMinus q)

end RegressiveDefs

section RegressiveLemmas

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
variable {T : TimeScale} {p q r : ℝ → 𝕂}

/-- For a regressive function `p`, `1 + μ(t) • p(t) ≠ 0` holds at *every* `t ∈ T`
(since at any `t ∈ T \ T^κ`, `t` is maximal so `μ(t) = 0` and `1 + 0 = 1 ≠ 0`). -/
theorem IsRegressive.one_add_mu_smul_ne_zero (hp : T.IsRegressive p) {t : ℝ} (ht : t ∈ T) :
    1 + T.μ t • p t ≠ 0 := by
  by_cases hk : t ∈ T.kappa
  · exact hp.regressive t hk
  · have hσ : T.σ t = t := by
      rcases T.sigma_eq_self_or_isRightScattered ht with h | hrs
      · exact h
      · exact absurd (T.mem_kappa_of_isRightScattered hrs) hk
    rw [(T.mu_eq_zero_iff t).mpr hσ, zero_smul, add_zero]
    exact one_ne_zero

theorem IsRegressive.congr (hp : T.IsRegressive p) (heq : ∀ t ∈ T, p t = q t) :
    T.IsRegressive q where
  rdContinuous := hp.rdContinuous.congr heq
  regressive t ht := by
    rw [← heq t ht.1]
    exact hp.regressive t ht

/-- Key multiplicative identity: `1 + μ • (p ⊕ q) = (1 + μ • p) * (1 + μ • q)`. -/
theorem one_add_mu_smul_circlePlus (T : TimeScale) (p q : ℝ → 𝕂) (t : ℝ) :
    1 + T.μ t • T.circlePlus p q t = (1 + T.μ t • p t) * (1 + T.μ t • q t) := by
  unfold circlePlus
  simp only [Algebra.smul_def]
  ring

/-- Key multiplicative inverse identity: `1 + μ • (⊖ p) = (1 + μ • p)⁻¹`. -/
theorem one_add_mu_smul_circleMinus (T : TimeScale) (p : ℝ → 𝕂) {t : ℝ}
    (hne : 1 + T.μ t • p t ≠ 0) :
    1 + T.μ t • T.circleMinus p t = (1 + T.μ t • p t)⁻¹ := by
  unfold circleMinus
  simp only [Algebra.smul_def] at hne ⊢
  field_simp [hne]
  ring

/-- Explicit formula for `p ⊖ q`: `(p ⊖ q)(t) = (p(t) - q(t)) / (1 + μ(t) • q(t))`. -/
theorem circleSub_apply (T : TimeScale) (p q : ℝ → 𝕂) {t : ℝ}
    (hne : 1 + T.μ t • q t ≠ 0) :
    T.circleSub p q t = (p t - q t) / (1 + T.μ t • q t) := by
  unfold circleSub circlePlus circleMinus
  simp only [Algebra.smul_def, div_eq_mul_inv] at hne ⊢
  have hu := mul_inv_cancel₀ hne
  linear_combination (-(p t)) * hu

theorem circlePlus_comm (T : TimeScale) (p q : ℝ → 𝕂) :
    T.circlePlus p q = T.circlePlus q p := by
  ext t
  unfold circlePlus
  simp only [Algebra.smul_def]
  ring

theorem circlePlus_assoc (T : TimeScale) (p q r : ℝ → 𝕂) :
    T.circlePlus (T.circlePlus p q) r = T.circlePlus p (T.circlePlus q r) := by
  ext t
  unfold circlePlus
  simp only [Algebra.smul_def]
  ring

@[simp]
theorem circlePlus_zero (T : TimeScale) (p : ℝ → 𝕂) :
    T.circlePlus p 0 = p := by
  ext t
  simp [circlePlus]

@[simp]
theorem zero_circlePlus (T : TimeScale) (p : ℝ → 𝕂) :
    T.circlePlus 0 p = p := by
  ext t
  simp [circlePlus]

theorem circlePlus_circleMinus_apply (T : TimeScale) (p : ℝ → 𝕂) {t : ℝ}
    (hne : 1 + T.μ t • p t ≠ 0) :
    T.circlePlus p (T.circleMinus p) t = 0 := by
  unfold circlePlus circleMinus
  simp only [Algebra.smul_def, div_eq_mul_inv] at hne ⊢
  have hu := mul_inv_cancel₀ hne
  linear_combination (-(p t)) * hu

theorem circleMinus_circleMinus_apply (T : TimeScale) (p : ℝ → 𝕂) {t : ℝ}
    (hne : 1 + T.μ t • p t ≠ 0) :
    T.circleMinus (T.circleMinus p) t = p t := by
  have hne' : 1 + T.μ t • T.circleMinus p t ≠ 0 := by
    rw [T.one_add_mu_smul_circleMinus p hne]
    exact inv_ne_zero hne
  have hden := T.one_add_mu_smul_circleMinus p hne
  unfold circleMinus at hden ⊢
  rw [hden, div_inv_eq_mul, neg_div, neg_neg, div_mul_cancel₀ _ hne]

theorem isRegressive_zero (T : TimeScale) : T.IsRegressive (0 : ℝ → 𝕂) where
  rdContinuous := isRdContinuous_const T 0
  regressive t _ := by simp

theorem IsRegressive.circlePlus (hp : T.IsRegressive p) (hq : T.IsRegressive q) :
    T.IsRegressive (T.circlePlus p q) where
  rdContinuous :=
    (hp.rdContinuous.add hq.rdContinuous).add
      (T.isRdContinuous_mu.smul (hp.rdContinuous.mul hq.rdContinuous))
  regressive t ht := by
    rw [T.one_add_mu_smul_circlePlus p q t]
    exact mul_ne_zero (hp.regressive t ht) (hq.regressive t ht)

/-- For any rd-continuous `p`, `1 + μ • p` is rd-continuous and tends to `1` from the left at
every left-dense point. -/
theorem IsRdContinuous.tendsto_one_add_mu_smul_left (hp : T.IsRdContinuous p)
    {t : ℝ} (hld : T.IsLeftDense t) :
    Tendsto (fun s ↦ (1 : 𝕂) + T.μ s • p s) (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 1) := by
  obtain ⟨l, hl⟩ := hp.exists_left_limit t hld
  have h1 : Tendsto (fun s ↦ T.μ s • p s) (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 ((0 : ℝ) • l)) :=
    (T.tendsto_mu_left_zero hld).smul hl
  rw [zero_smul] at h1
  simpa only [add_zero] using tendsto_const_nhds.add h1

theorem IsRegressive.circleMinus (hp : T.IsRegressive p) :
    T.IsRegressive (T.circleMinus p) where
  rdContinuous := by
    have hden : T.IsRdContinuous (fun t ↦ (1 : 𝕂) + T.μ t • p t) :=
      (isRdContinuous_const T 1).add (T.isRdContinuous_mu.smul hp.rdContinuous)
    refine hp.rdContinuous.neg.div hden ?_ ?_
    · intro t ht _
      exact hp.one_add_mu_smul_ne_zero ht
    · intro t hld l hl
      have : (𝓝[(T : Set ℝ) ∩ Iio t] t).NeBot :=
        (T.isLeftDense_iff_nhdsWithin_Iio_neBot hld.mem).mp hld
      have heq : l = 1 := tendsto_nhds_unique hl (hp.rdContinuous.tendsto_one_add_mu_smul_left hld)
      rw [heq]
      exact one_ne_zero
  regressive t ht := by
    rw [T.one_add_mu_smul_circleMinus p (hp.regressive t ht)]
    exact inv_ne_zero (hp.regressive t ht)

theorem IsRegressive.circleSub (hp : T.IsRegressive p) (hq : T.IsRegressive q) :
    T.IsRegressive (T.circleSub p q) :=
  hp.circlePlus hq.circleMinus

/-- A constant function `c : 𝕂` is regressive on `T` iff `1 + μ(t) • c ≠ 0` for all `t ∈ T^κ`. -/
theorem isRegressive_const_iff (T : TimeScale) (c : 𝕂) :
    T.IsRegressive (fun _ ↦ c) ↔ ∀ t ∈ T.kappa, 1 + T.μ t • c ≠ 0 :=
  ⟨fun h ↦ h.regressive, fun h ↦ ⟨isRdContinuous_const T c, h⟩⟩

end RegressiveLemmas

/-! ### The bundled Regressive Abelian Group `(ℛ, ⊕)` (Theorem 2.26) -/

/-- The bundled type of regressive functions on `T` taking values in `𝕂`, identified by their
values on `T`. Equipped with an `AddCommGroup` instance representing `(ℛ, ⊕)`
(Bohner & Peterson, Theorem 2.26). -/
@[ext]
structure Regressive (T : TimeScale) (𝕂 : Type*) [NontriviallyNormedField 𝕂]
    [NormedAlgebra ℝ 𝕂] where
  /-- The underlying function on the time scale `T`. -/
  toFun : ↥T → 𝕂
  /-- Proof that the zero-extension of `toFun` to `ℝ` is regressive on `T`. -/
  isRegressive' : T.IsRegressive (Function.extend Subtype.val toFun 0)

namespace Regressive

variable {T : TimeScale} {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]

/-- Zero-extension of a bundled regressive function to `ℝ`. -/
noncomputable def extend (p : Regressive T 𝕂) : ℝ → 𝕂 :=
  Function.extend Subtype.val p.toFun 0

@[simp]
theorem extend_apply (p : Regressive T 𝕂) (t : ↥T) : p.extend t = p.toFun t :=
  Subtype.val_injective.extend_apply p.toFun 0 t

theorem isRegressive (p : Regressive T 𝕂) : T.IsRegressive p.extend :=
  p.isRegressive'

/-- Construct a `Regressive T 𝕂` from any function `p : ℝ → 𝕂` with `T.IsRegressive p`. -/
def ofFun {p : ℝ → 𝕂} (hp : T.IsRegressive p) : Regressive T 𝕂 where
  toFun t := p t
  isRegressive' := hp.congr fun t ht ↦
    (Subtype.val_injective.extend_apply (fun x : ↥T ↦ p x) 0 ⟨t, ht⟩).symm

@[simp]
theorem ofFun_toFun {p : ℝ → 𝕂} (hp : T.IsRegressive p) (t : ↥T) :
    (ofFun hp).toFun t = p t := rfl

noncomputable instance : Zero (Regressive T 𝕂) where
  zero := ofFun (isRegressive_zero T)

noncomputable instance : Add (Regressive T 𝕂) where
  add p q := ofFun (p.isRegressive.circlePlus q.isRegressive)

noncomputable instance : Neg (Regressive T 𝕂) where
  neg p := ofFun p.isRegressive.circleMinus

noncomputable instance : Sub (Regressive T 𝕂) where
  sub p q := ofFun (p.isRegressive.circleSub q.isRegressive)

@[simp]
theorem zero_toFun (t : ↥T) : (0 : Regressive T 𝕂).toFun t = 0 := rfl

@[simp]
theorem add_toFun (p q : Regressive T 𝕂) (t : ↥T) :
    (p + q).toFun t = p.toFun t + q.toFun t + T.μ t • (p.toFun t * q.toFun t) := by
  change T.circlePlus p.extend q.extend t = _
  simp [circlePlus]

@[simp]
theorem neg_toFun (p : Regressive T 𝕂) (t : ↥T) :
    (-p).toFun t = -p.toFun t / (1 + T.μ t • p.toFun t) := by
  change T.circleMinus p.extend t = _
  simp [circleMinus]

@[simp]
theorem sub_toFun (p q : Regressive T 𝕂) (t : ↥T) :
    (p - q).toFun t = (p.toFun t - q.toFun t) / (1 + T.μ t • q.toFun t) := by
  change T.circleSub p.extend q.extend t = _
  rw [T.circleSub_apply p.extend q.extend (q.isRegressive.one_add_mu_smul_ne_zero t.2)]
  simp

/-- **Theorem 2.26 (Bohner & Peterson)**: `(ℛ(T, 𝕂), ⊕)` is an abelian group! -/
noncomputable instance : AddCommGroup (Regressive T 𝕂) where
  add_assoc p q r := by
    ext t
    simp only [add_toFun, Algebra.smul_def]
    ring
  zero_add p := by
    ext t
    simp
  add_zero p := by
    ext t
    simp
  add_comm p q := by
    ext t
    simp only [add_toFun, Algebra.smul_def]
    ring
  sub_eq_add_neg p q := by
    ext t
    have hne : 1 + T.μ t • q.toFun t ≠ 0 := by
      simpa using q.isRegressive.one_add_mu_smul_ne_zero t.2
    simp only [sub_toFun, add_toFun, neg_toFun, Algebra.smul_def, div_eq_mul_inv] at hne ⊢
    have hu := mul_inv_cancel₀ hne
    linear_combination (p.toFun t) * hu
  neg_add_cancel p := by
    ext t
    have h1 := T.circlePlus_circleMinus_apply p.extend (p.isRegressive.one_add_mu_smul_ne_zero t.2)
    rw [T.circlePlus_comm] at h1
    simpa only [add_toFun, neg_toFun, zero_toFun, circlePlus, circleMinus, extend_apply] using h1
  nsmul := nsmulRec
  zsmul := zsmulRec

end Regressive

/-! ### Positively regressive functions `ℛ^+` (Section 2.2) -/

/-- A real-valued function `p : ℝ → ℝ` is *positively regressive* on `T` (`p ∈ ℛ^+(T)`,
Bohner & Peterson, Definition 2.45) if `p` is rd-continuous on `T` and `1 + μ(t) * p(t) > 0`
for all `t ∈ T^κ`. -/
structure IsPosRegressive (T : TimeScale) (p : ℝ → ℝ) : Prop where
  /-- `p` is rd-continuous on `T`. -/
  rdContinuous : T.IsRdContinuous p
  /-- `1 + μ(t) * p(t) > 0` for all `t ∈ T^κ`. -/
  posRegressive : ∀ t ∈ T.kappa, 0 < 1 + T.μ t * p t

section PosRegressive

variable {T : TimeScale} {p q : ℝ → ℝ}

theorem IsPosRegressive.isRegressive (hp : T.IsPosRegressive p) : T.IsRegressive p where
  rdContinuous := hp.rdContinuous
  regressive t ht := ne_of_gt (hp.posRegressive t ht)

theorem IsPosRegressive.one_add_mu_mul_pos (hp : T.IsPosRegressive p) {t : ℝ} (ht : t ∈ T) :
    0 < 1 + T.μ t * p t := by
  by_cases hk : t ∈ T.kappa
  · exact hp.posRegressive t hk
  · have hσ : T.σ t = t := by
      rcases T.sigma_eq_self_or_isRightScattered ht with h | hrs
      · exact h
      · exact absurd (T.mem_kappa_of_isRightScattered hrs) hk
    rw [(T.mu_eq_zero_iff t).mpr hσ, zero_mul, add_zero]
    exact one_pos

theorem isPosRegressive_zero (T : TimeScale) : T.IsPosRegressive (0 : ℝ → ℝ) where
  rdContinuous := isRdContinuous_const T 0
  posRegressive t _ := by simp

theorem IsPosRegressive.circlePlus (hp : T.IsPosRegressive p) (hq : T.IsPosRegressive q) :
    T.IsPosRegressive (T.circlePlus p q) where
  rdContinuous := (hp.isRegressive.circlePlus hq.isRegressive).rdContinuous
  posRegressive t ht := by
    have h := T.one_add_mu_smul_circlePlus p q t
    simp only [smul_eq_mul] at h
    rw [h]
    exact mul_pos (hp.posRegressive t ht) (hq.posRegressive t ht)

theorem IsPosRegressive.circleMinus (hp : T.IsPosRegressive p) :
    T.IsPosRegressive (T.circleMinus p) where
  rdContinuous := hp.isRegressive.circleMinus.rdContinuous
  posRegressive t ht := by
    have h := T.one_add_mu_smul_circleMinus p (hp.isRegressive.regressive t ht)
    simp only [smul_eq_mul] at h
    rw [h]
    exact inv_pos.mpr (hp.posRegressive t ht)

theorem IsPosRegressive.circleSub (hp : T.IsPosRegressive p) (hq : T.IsPosRegressive q) :
    T.IsPosRegressive (T.circleSub p q) :=
  hp.circlePlus hq.circleMinus

/-- **Theorem 2.46 (Bohner & Peterson)**: The positively regressive functions `ℛ^+(T)` form a
subgroup of `(ℛ(T, ℝ), ⊕)`. -/
def Regressive.posSubgroup (T : TimeScale) : AddSubgroup (Regressive T ℝ) where
  carrier := {p | ∀ t : ↥T, 0 < 1 + T.μ t * p.toFun t}
  zero_mem' t := by simp
  add_mem' {p q} hp hq t := by
    have h : 1 + T.μ t * (p + q).toFun t =
        (1 + T.μ t * p.toFun t) * (1 + T.μ t * q.toFun t) := by
      simp only [Regressive.add_toFun, smul_eq_mul]
      ring
    rw [h]
    exact mul_pos (hp t) (hq t)
  neg_mem' {p} hp t := by
    have hne : 1 + T.μ t * p.toFun t ≠ 0 := ne_of_gt (hp t)
    have h : 1 + T.μ t * (-p).toFun t = (1 + T.μ t * p.toFun t)⁻¹ := by
      simp only [Regressive.neg_toFun, smul_eq_mul]
      field_simp [hne]
      ring
    rw [h]
    exact inv_pos.mpr (hp t)

end PosRegressive

end TimeScale
