/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Regressive
public import TimeScales.Nabla.LdContinuous

/-!
# ν-regressive functions (Anderson–Bullock–Erbe–Peterson–Tran, §2)

This file formalizes Section 2 of *Nabla dynamic equations on time scales*: the class
`ℛ_ν` of ν-regressive functions, the ν-circle-plus addition
`p ⊕_ν q = p + q - ν p q`, the ν-circle-minus `⊖_ν p = -p / (1 - ν p)`, and the generalized
square `p^⊘ = -p (⊖_ν p) = p² / (1 - ν p)`.

## Main results

* `TimeScale.isNuRegressive_iff_dual`: `p ∈ ℛ_ν(T)` iff `u ↦ -p(-u)` is (delta) regressive on
  the dual time scale.
* `TimeScale.NuRegressive.instAddCommGroup`: **Theorem 5**, `(ℛ_ν, ⊕_ν)` is an Abelian group.
* `TimeScale.nuSq_nuCircleMinus`, `TimeScale.one_sub_nu_mul_eq_div_nuSq`,
  `TimeScale.add_nuCircleMinus_eq`, `TimeScale.nuCirclePlus_nuSq`: **Theorem 7(i)–(iv)**.
* `TimeScale.NuRegressive.posSubgroup`: **Lemma 19**, `ℛ_ν^+` is a subgroup of `ℛ_ν`.
* `TimeScale.isNuPosRegressive_of_nonpos`: **Exercise 18**.

## Implementation notes

The chapter requires `1 - ν(t) p(t) ≠ 0` only for `t ∈ T_κ`; at a point of `T \ T_κ` (a
right-scattered minimum) one has `ν = 0`, so the condition holds automatically on all of `T`
(`TimeScale.IsNuRegressive.one_sub_nu_smul_ne_zero`).
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

section Defs

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]

/-- A function `p : ℝ → 𝕂` is *ν-regressive* on `T` (`p ∈ ℛ_ν`, Definition 4) if `p` is
ld-continuous and `1 - ν(t) p(t) ≠ 0` for all `t ∈ T_κ`. -/
structure IsNuRegressive (T : TimeScale) (p : ℝ → 𝕂) : Prop where
  /-- `p` is ld-continuous on `T`. -/
  ldContinuous : T.IsLdContinuous p
  /-- `1 - ν(t) • p(t) ≠ 0` for all `t ∈ T_κ`. -/
  regressive : ∀ t ∈ T.kappaNabla, 1 - T.ν t • p t ≠ 0

/-- ν-circle-plus addition `p ⊕_ν q = p + q - ν p q` (Definition 4). -/
noncomputable def nuCirclePlus (T : TimeScale) (p q : ℝ → 𝕂) : ℝ → 𝕂 :=
  fun t ↦ p t + q t - T.ν t • (p t * q t)

/-- ν-circle-minus `⊖_ν p = -p / (1 - ν p)` (Definition 6). -/
noncomputable def nuCircleMinus (T : TimeScale) (p : ℝ → 𝕂) : ℝ → 𝕂 :=
  fun t ↦ -p t / (1 - T.ν t • p t)

/-- ν-circle-minus subtraction `p ⊖_ν q = p ⊕_ν (⊖_ν q)`. -/
noncomputable def nuCircleSub (T : TimeScale) (p q : ℝ → 𝕂) : ℝ → 𝕂 :=
  T.nuCirclePlus p (T.nuCircleMinus q)

/-- The generalized square `p^⊘ = -p (⊖_ν p) = p² / (1 - ν p)` (Definition 6). -/
noncomputable def nuSq (T : TimeScale) (p : ℝ → 𝕂) : ℝ → 𝕂 :=
  fun t ↦ -p t * T.nuCircleMinus p t

theorem nuSq_apply (T : TimeScale) (p : ℝ → 𝕂) (t : ℝ) :
    T.nuSq p t = p t ^ 2 / (1 - T.ν t • p t) := by
  unfold nuSq nuCircleMinus
  ring

end Defs

section Lemmas

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
variable {T : TimeScale} {p q r : ℝ → 𝕂}

/-- `1 - ν p ≠ 0` holds at *every* point of `T` for `p ∈ ℛ_ν`. -/
theorem IsNuRegressive.one_sub_nu_smul_ne_zero (hp : T.IsNuRegressive p) {t : ℝ} (ht : t ∈ T) :
    1 - T.ν t • p t ≠ 0 := by
  by_cases hk : t ∈ T.kappaNabla
  · exact hp.regressive t hk
  · have hρ : T.ρ t = t := by
      rcases T.isLeftScattered_or_rho_eq ht with h | h
      · exact absurd (T.mem_kappaNabla_of_isLeftScattered h) hk
      · exact h
    rw [(T.nu_eq_zero_iff t).mpr hρ, zero_smul, sub_zero]
    exact one_ne_zero

theorem IsNuRegressive.congr (hp : T.IsNuRegressive p) (heq : ∀ t ∈ T, p t = q t) :
    T.IsNuRegressive q where
  ldContinuous := hp.ldContinuous.congr heq
  regressive t ht := by
    rw [← heq t ht.1]
    exact hp.regressive t ht

/-- **Duality**: `p ∈ ℛ_ν(T)` iff `u ↦ -p(-u)` is regressive on the dual time scale `-T`. -/
theorem isNuRegressive_iff_dual :
    T.IsNuRegressive p ↔ T.dual.IsRegressive (fun u ↦ -p (-u)) := by
  have key : ∀ u, (1 : 𝕂) + T.dual.μ u • -p (-u) = 1 - T.ν (-u) • p (-u) := fun u ↦ by
    rw [mu_dual, smul_neg, ← sub_eq_add_neg]
  constructor
  · intro hp
    refine ⟨hp.ldContinuous.dual.neg, fun u hu ↦ ?_⟩
    rw [key]
    exact hp.regressive _ ((T.mem_kappa_dual_iff).mp hu)
  · intro hp
    refine ⟨IsLdContinuous.of_dual ?_, fun t ht ↦ ?_⟩
    · simpa using hp.rdContinuous.neg
    · have := hp.regressive (-t) ((T.neg_mem_kappa_dual_iff).mpr ht)
      rwa [key, neg_neg] at this

theorem IsNuRegressive.dual (hp : T.IsNuRegressive p) :
    T.dual.IsRegressive (fun u ↦ -p (-u)) :=
  isNuRegressive_iff_dual.mp hp

/-- Under duality, `⊕_ν` corresponds to `⊕`. -/
theorem nuCirclePlus_dual (p q : ℝ → 𝕂) (u : ℝ) :
    -T.nuCirclePlus p q (-u) = T.dual.circlePlus (fun u ↦ -p (-u)) (fun u ↦ -q (-u)) u := by
  unfold nuCirclePlus circlePlus
  rw [mu_dual]
  simp only [Algebra.smul_def]
  ring

/-- Under duality, `⊖_ν` corresponds to `⊖`. -/
theorem nuCircleMinus_dual (p : ℝ → 𝕂) (u : ℝ) :
    -T.nuCircleMinus p (-u) = T.dual.circleMinus (fun u ↦ -p (-u)) u := by
  unfold nuCircleMinus circleMinus
  rw [mu_dual]
  simp only [Algebra.smul_def]
  ring

/-- Key identity from the proof of Theorem 5: `1 - ν(p ⊕_ν q) = (1 - ν p)(1 - ν q)`. -/
theorem one_sub_nu_smul_nuCirclePlus (T : TimeScale) (p q : ℝ → 𝕂) (t : ℝ) :
    1 - T.ν t • T.nuCirclePlus p q t = (1 - T.ν t • p t) * (1 - T.ν t • q t) := by
  unfold nuCirclePlus
  simp only [Algebra.smul_def]
  ring

/-- `1 - ν (⊖_ν p) = (1 - ν p)⁻¹`. -/
theorem one_sub_nu_smul_nuCircleMinus (T : TimeScale) (p : ℝ → 𝕂) {t : ℝ}
    (hne : 1 - T.ν t • p t ≠ 0) :
    1 - T.ν t • T.nuCircleMinus p t = (1 - T.ν t • p t)⁻¹ := by
  unfold nuCircleMinus
  simp only [Algebra.smul_def] at hne ⊢
  field_simp [hne]
  ring

theorem nuCirclePlus_comm (T : TimeScale) (p q : ℝ → 𝕂) :
    T.nuCirclePlus p q = T.nuCirclePlus q p := by
  ext t
  unfold nuCirclePlus
  simp only [Algebra.smul_def]
  ring

theorem nuCirclePlus_assoc (T : TimeScale) (p q r : ℝ → 𝕂) :
    T.nuCirclePlus (T.nuCirclePlus p q) r = T.nuCirclePlus p (T.nuCirclePlus q r) := by
  ext t
  unfold nuCirclePlus
  simp only [Algebra.smul_def]
  ring

@[simp]
theorem nuCirclePlus_zero (T : TimeScale) (p : ℝ → 𝕂) : T.nuCirclePlus p 0 = p := by
  ext t
  simp [nuCirclePlus]

@[simp]
theorem zero_nuCirclePlus (T : TimeScale) (p : ℝ → 𝕂) : T.nuCirclePlus 0 p = p := by
  ext t
  simp [nuCirclePlus]

theorem nuCirclePlus_nuCircleMinus_apply (T : TimeScale) (p : ℝ → 𝕂) {t : ℝ}
    (hne : 1 - T.ν t • p t ≠ 0) : T.nuCirclePlus p (T.nuCircleMinus p) t = 0 := by
  unfold nuCirclePlus nuCircleMinus
  simp only [Algebra.smul_def] at hne ⊢
  have hne' : 1 - p t * algebraMap ℝ 𝕂 (T.ν t) ≠ 0 := by rwa [mul_comm] at hne
  field_simp
  ring

theorem nuCircleMinus_nuCircleMinus_apply (T : TimeScale) (p : ℝ → 𝕂) {t : ℝ}
    (hne : 1 - T.ν t • p t ≠ 0) : T.nuCircleMinus (T.nuCircleMinus p) t = p t := by
  have h2 := T.one_sub_nu_smul_nuCircleMinus p hne
  unfold nuCircleMinus at h2 ⊢
  rw [h2]
  simp only [Algebra.smul_def] at hne ⊢
  have hne' : 1 - p t * algebraMap ℝ 𝕂 (T.ν t) ≠ 0 := by rwa [mul_comm] at hne
  field_simp

/-- Explicit formula `(p ⊖_ν q)(t) = (p(t) - q(t)) / (1 - ν(t) q(t))`. -/
theorem nuCircleSub_apply (T : TimeScale) (p q : ℝ → 𝕂) {t : ℝ}
    (hne : 1 - T.ν t • q t ≠ 0) :
    T.nuCircleSub p q t = (p t - q t) / (1 - T.ν t • q t) := by
  unfold nuCircleSub nuCirclePlus nuCircleMinus
  simp only [Algebra.smul_def] at hne ⊢
  have hne' : 1 - q t * algebraMap ℝ 𝕂 (T.ν t) ≠ 0 := by rwa [mul_comm] at hne
  field_simp
  ring

@[simp]
theorem isNuRegressive_zero (T : TimeScale) : T.IsNuRegressive (0 : ℝ → 𝕂) where
  ldContinuous := isLdContinuous_const T 0
  regressive t _ := by simp

theorem IsNuRegressive.nuCirclePlus (hp : T.IsNuRegressive p) (hq : T.IsNuRegressive q) :
    T.IsNuRegressive (T.nuCirclePlus p q) where
  ldContinuous :=
    (hp.ldContinuous.add hq.ldContinuous).sub
      ((isLdContinuous_nu T).smul (hp.ldContinuous.mul hq.ldContinuous))
  regressive t ht := by
    rw [T.one_sub_nu_smul_nuCirclePlus p q t]
    exact mul_ne_zero (hp.regressive t ht) (hq.regressive t ht)

theorem IsNuRegressive.nuCircleMinus (hp : T.IsNuRegressive p) :
    T.IsNuRegressive (T.nuCircleMinus p) where
  ldContinuous := by
    refine IsLdContinuous.of_dual ?_
    have h := hp.dual.circleMinus.rdContinuous.neg
    refine h.congr fun u _ ↦ ?_
    simp only [← nuCircleMinus_dual, neg_neg]
  regressive t ht := by
    rw [T.one_sub_nu_smul_nuCircleMinus p (hp.regressive t ht)]
    exact inv_ne_zero (hp.regressive t ht)

theorem IsNuRegressive.nuCircleSub (hp : T.IsNuRegressive p) (hq : T.IsNuRegressive q) :
    T.IsNuRegressive (T.nuCircleSub p q) :=
  hp.nuCirclePlus hq.nuCircleMinus

/-- A constant `c` is ν-regressive iff `1 - ν(t) c ≠ 0` on `T_κ`. -/
theorem isNuRegressive_const_iff (T : TimeScale) (c : 𝕂) :
    T.IsNuRegressive (fun _ ↦ c) ↔ ∀ t ∈ T.kappaNabla, 1 - T.ν t • c ≠ 0 :=
  ⟨fun h ↦ h.regressive, fun h ↦ ⟨isLdContinuous_const T c, h⟩⟩

/-! ### Theorem 7: the generalized square -/

/-- **Theorem 7(i)**: `(⊖_ν p)^⊘ = p^⊘`. -/
theorem nuSq_nuCircleMinus (T : TimeScale) (p : ℝ → 𝕂) {t : ℝ} (hne : 1 - T.ν t • p t ≠ 0) :
    T.nuSq (T.nuCircleMinus p) t = T.nuSq p t := by
  unfold nuSq
  rw [T.nuCircleMinus_nuCircleMinus_apply p hne]
  ring

/-- **Theorem 7(ii)**: `1 - p ν = p² / p^⊘` (for `p(t) ≠ 0`). -/
theorem one_sub_nu_mul_eq_div_nuSq (T : TimeScale) (p : ℝ → 𝕂) {t : ℝ}
    (hne : 1 - T.ν t • p t ≠ 0) (hp0 : p t ≠ 0) :
    1 - T.ν t • p t = p t ^ 2 / T.nuSq p t := by
  rw [nuSq_apply]
  field_simp

/-- **Theorem 7(iii)**: `p + ⊖_ν p = -p^⊘ ν`. -/
theorem add_nuCircleMinus_eq (T : TimeScale) (p : ℝ → 𝕂) {t : ℝ}
    (hne : 1 - T.ν t • p t ≠ 0) :
    p t + T.nuCircleMinus p t = -(T.ν t • T.nuSq p t) := by
  rw [nuSq_apply]
  unfold nuCircleMinus
  simp only [Algebra.smul_def] at hne ⊢
  have hne' : 1 - p t * algebraMap ℝ 𝕂 (T.ν t) ≠ 0 := by rwa [mul_comm] at hne
  field_simp
  ring

/-- **Theorem 7(iv)**: `p ⊕_ν p^⊘ = p + p²`. -/
theorem nuCirclePlus_nuSq (T : TimeScale) (p : ℝ → 𝕂) {t : ℝ}
    (hne : 1 - T.ν t • p t ≠ 0) :
    T.nuCirclePlus p (T.nuSq p) t = p t + p t ^ 2 := by
  unfold nuCirclePlus
  rw [nuSq_apply]
  simp only [Algebra.smul_def] at hne ⊢
  have hne' : 1 - p t * algebraMap ℝ 𝕂 (T.ν t) ≠ 0 := by rwa [mul_comm] at hne
  field_simp
  ring

end Lemmas

/-! ### The bundled ν-regressive Abelian group `(ℛ_ν, ⊕_ν)` (Theorem 5) -/

/-- The bundled type of ν-regressive functions on `T` with values in `𝕂`, identified by their
values on `T`. -/
@[ext]
structure NuRegressive (T : TimeScale) (𝕂 : Type*) [NontriviallyNormedField 𝕂]
    [NormedAlgebra ℝ 𝕂] where
  /-- The underlying function on the time scale `T`. -/
  toFun : ↥T → 𝕂
  /-- The zero-extension of `toFun` to `ℝ` is ν-regressive on `T`. -/
  isNuRegressive' : T.IsNuRegressive (Function.extend Subtype.val toFun 0)

namespace NuRegressive

variable {T : TimeScale} {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]

/-- Zero-extension of a bundled ν-regressive function to `ℝ`. -/
noncomputable def extend (p : NuRegressive T 𝕂) : ℝ → 𝕂 :=
  Function.extend Subtype.val p.toFun 0

@[simp]
theorem extend_apply (p : NuRegressive T 𝕂) (t : ↥T) : p.extend t = p.toFun t :=
  Subtype.val_injective.extend_apply p.toFun 0 t

theorem isNuRegressive (p : NuRegressive T 𝕂) : T.IsNuRegressive p.extend :=
  p.isNuRegressive'

/-- Construct a `NuRegressive T 𝕂` from any `p : ℝ → 𝕂` with `T.IsNuRegressive p`. -/
def ofFun {p : ℝ → 𝕂} (hp : T.IsNuRegressive p) : NuRegressive T 𝕂 where
  toFun t := p t
  isNuRegressive' := hp.congr fun t ht ↦
    (Subtype.val_injective.extend_apply (fun x : ↥T ↦ p x) 0 ⟨t, ht⟩).symm

@[simp]
theorem ofFun_toFun {p : ℝ → 𝕂} (hp : T.IsNuRegressive p) (t : ↥T) :
    (ofFun hp).toFun t = p t := rfl

noncomputable instance : Zero (NuRegressive T 𝕂) where
  zero := ofFun (isNuRegressive_zero T)

noncomputable instance : Add (NuRegressive T 𝕂) where
  add p q := ofFun (p.isNuRegressive.nuCirclePlus q.isNuRegressive)

noncomputable instance : Neg (NuRegressive T 𝕂) where
  neg p := ofFun p.isNuRegressive.nuCircleMinus

noncomputable instance : Sub (NuRegressive T 𝕂) where
  sub p q := ofFun (p.isNuRegressive.nuCircleSub q.isNuRegressive)

@[simp]
theorem zero_toFun (t : ↥T) : (0 : NuRegressive T 𝕂).toFun t = 0 := rfl

@[simp]
theorem add_toFun (p q : NuRegressive T 𝕂) (t : ↥T) :
    (p + q).toFun t = p.toFun t + q.toFun t - T.ν t • (p.toFun t * q.toFun t) := by
  change T.nuCirclePlus p.extend q.extend t = _
  simp [nuCirclePlus]

@[simp]
theorem neg_toFun (p : NuRegressive T 𝕂) (t : ↥T) :
    (-p).toFun t = -p.toFun t / (1 - T.ν t • p.toFun t) := by
  change T.nuCircleMinus p.extend t = _
  simp [nuCircleMinus]

@[simp]
theorem sub_toFun (p q : NuRegressive T 𝕂) (t : ↥T) :
    (p - q).toFun t = (p.toFun t - q.toFun t) / (1 - T.ν t • q.toFun t) := by
  change T.nuCircleSub p.extend q.extend t = _
  rw [T.nuCircleSub_apply p.extend q.extend (q.isNuRegressive.one_sub_nu_smul_ne_zero t.2)]
  simp

/-- **Theorem 5**: `(ℛ_ν(T, 𝕂), ⊕_ν)` is an Abelian group. -/
noncomputable instance instAddCommGroup : AddCommGroup (NuRegressive T 𝕂) where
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
    have hne : 1 - T.ν t • q.toFun t ≠ 0 := by
      simpa using q.isNuRegressive.one_sub_nu_smul_ne_zero t.2
    simp only [sub_toFun, add_toFun, neg_toFun, Algebra.smul_def] at hne ⊢
    have hne' : 1 - q.toFun t * algebraMap ℝ 𝕂 (T.ν t) ≠ 0 := by rwa [mul_comm] at hne
    field_simp
    ring
  neg_add_cancel p := by
    ext t
    have h1 := T.nuCirclePlus_nuCircleMinus_apply p.extend
      (p.isNuRegressive.one_sub_nu_smul_ne_zero t.2)
    rw [T.nuCirclePlus_comm] at h1
    simpa only [add_toFun, neg_toFun, zero_toFun, nuCirclePlus, nuCircleMinus, extend_apply]
      using h1
  nsmul := nsmulRec
  zsmul := zsmulRec

end NuRegressive

/-! ### Positively ν-regressive functions (Definition 17, Lemma 19) -/

/-- `p : ℝ → ℝ` is *positively ν-regressive* (`p ∈ ℛ_ν^+`, Definition 17) if it is
ld-continuous and `1 - ν(t) p(t) > 0` for all `t ∈ T_κ`. -/
structure IsNuPosRegressive (T : TimeScale) (p : ℝ → ℝ) : Prop where
  /-- `p` is ld-continuous on `T`. -/
  ldContinuous : T.IsLdContinuous p
  /-- `1 - ν(t) p(t) > 0` for all `t ∈ T_κ`. -/
  posRegressive : ∀ t ∈ T.kappaNabla, 0 < 1 - T.ν t * p t

section PosRegressive

variable {T : TimeScale} {p q : ℝ → ℝ}

theorem IsNuPosRegressive.isNuRegressive (hp : T.IsNuPosRegressive p) :
    T.IsNuRegressive p where
  ldContinuous := hp.ldContinuous
  regressive t ht := (hp.posRegressive t ht).ne'

theorem IsNuPosRegressive.one_sub_nu_mul_pos (hp : T.IsNuPosRegressive p) {t : ℝ}
    (ht : t ∈ T) : 0 < 1 - T.ν t * p t := by
  by_cases hk : t ∈ T.kappaNabla
  · exact hp.posRegressive t hk
  · have hρ : T.ρ t = t := by
      rcases T.isLeftScattered_or_rho_eq ht with h | h
      · exact absurd (T.mem_kappaNabla_of_isLeftScattered h) hk
      · exact h
    rw [(T.nu_eq_zero_iff t).mpr hρ]
    norm_num

/-- **Exercise 18**: every ld-continuous `p ≤ 0` is positively ν-regressive. -/
theorem isNuPosRegressive_of_nonpos (hp : T.IsLdContinuous p) (hle : ∀ t ∈ T, p t ≤ 0) :
    T.IsNuPosRegressive p where
  ldContinuous := hp
  posRegressive t ht := by
    have := mul_nonpos_of_nonneg_of_nonpos (T.nu_nonneg t) (hle t ht.1)
    linarith

theorem isNuPosRegressive_zero (T : TimeScale) : T.IsNuPosRegressive 0 :=
  isNuPosRegressive_of_nonpos (isLdContinuous_const T 0) fun _ _ ↦ le_rfl

theorem IsNuPosRegressive.nuCirclePlus (hp : T.IsNuPosRegressive p)
    (hq : T.IsNuPosRegressive q) : T.IsNuPosRegressive (T.nuCirclePlus p q) where
  ldContinuous := (hp.isNuRegressive.nuCirclePlus hq.isNuRegressive).ldContinuous
  posRegressive t ht := by
    have h := T.one_sub_nu_smul_nuCirclePlus p q t
    simp only [smul_eq_mul] at h
    rw [h]
    exact mul_pos (hp.posRegressive t ht) (hq.posRegressive t ht)

theorem IsNuPosRegressive.nuCircleMinus (hp : T.IsNuPosRegressive p) :
    T.IsNuPosRegressive (T.nuCircleMinus p) where
  ldContinuous := hp.isNuRegressive.nuCircleMinus.ldContinuous
  posRegressive t ht := by
    have h := T.one_sub_nu_smul_nuCircleMinus p (hp.isNuRegressive.regressive t ht)
    simp only [smul_eq_mul] at h
    rw [h]
    exact inv_pos.mpr (hp.posRegressive t ht)

/-- **Lemma 19**: `ℛ_ν^+` is a subgroup of `(ℛ_ν(T, ℝ), ⊕_ν)`. -/
def NuRegressive.posSubgroup (T : TimeScale) : AddSubgroup (NuRegressive T ℝ) where
  carrier := {p | T.IsNuPosRegressive p.extend}
  zero_mem' := by
    change T.IsNuPosRegressive (NuRegressive.ofFun (isNuRegressive_zero T)).extend
    refine ⟨(NuRegressive.ofFun (isNuRegressive_zero T)).isNuRegressive.ldContinuous,
      fun t ht ↦ ?_⟩
    rw [show (NuRegressive.ofFun (isNuRegressive_zero T (𝕂 := ℝ))).extend t = 0 from by
      simpa using NuRegressive.extend_apply (NuRegressive.ofFun (isNuRegressive_zero T
        (𝕂 := ℝ))) ⟨t, ht.1⟩]
    norm_num
  add_mem' {p q} hp hq := by
    refine ⟨(p + q).isNuRegressive.ldContinuous, fun t ht ↦ ?_⟩
    have h := NuRegressive.extend_apply (p + q) ⟨t, ht.1⟩
    rw [NuRegressive.add_toFun] at h
    simp only at h
    rw [h, ← NuRegressive.extend_apply p ⟨t, ht.1⟩, ← NuRegressive.extend_apply q ⟨t, ht.1⟩]
    have := (hp.nuCirclePlus hq).posRegressive t ht
    simpa [nuCirclePlus] using this
  neg_mem' {p} hp := by
    refine ⟨(-p).isNuRegressive.ldContinuous, fun t ht ↦ ?_⟩
    have h := NuRegressive.extend_apply (-p) ⟨t, ht.1⟩
    rw [NuRegressive.neg_toFun] at h
    simp only at h
    rw [h, ← NuRegressive.extend_apply p ⟨t, ht.1⟩]
    have := hp.nuCircleMinus.posRegressive t ht
    simpa [nuCircleMinus] using this

end PosRegressive

end TimeScale
