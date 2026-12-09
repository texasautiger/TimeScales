/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.SecondOrder.Uniqueness
public import TimeScales.SecondOrder.Wronskian
public import TimeScales.Nabla.Exponential

/-!
# Second order linear nabla equations and Wronskians (Anderson et al., §6)

We study `L₂ y = y^∇∇ + p(t) y^∇ + q(t) y = f(t)` (equation (25)) and the alternative form
`x^∇∇ + p(t) x^{∇ρ} + q(t) x^ρ = 0` (equation (30)).

Every statement is obtained from the corresponding delta statement of
`TimeScales.SecondOrder` (Bohner & Peterson, Chapter 3) applied on the dual time scale `-T`:
`y` solves `L₂ y = f` on `T` iff `u ↦ y(-u)` solves
`z^ΔΔ - p(-u) z^Δ + q(-u) z = f(-u)` on `-T` (`TimeScale.Nabla.isSolution_iff_dual`), and the
nabla regressivity condition (26) `1 + ν p + ν² q ≠ 0` corresponds to the delta condition
`1 - μ p̃ + μ² q̃ ≠ 0`.

## Main results

* `TimeScale.Nabla.IsSolutionL2.linear_comb`, `.add_homogeneous`: **Theorem 46**.
* `TimeScale.Nabla.IsSolutionL2.eq_of_initial`: uniqueness part of **Theorem 49**.
* `TimeScale.Nabla.IsFundamentalSystem.general_solution`: **Theorem 51**.
* `TimeScale.Nabla.wronskian_eq_rho`, `TimeScale.Nabla.hasNablaDerivAt_wronskian`,
  `TimeScale.Nabla.hasNablaDerivAt_wronskian_of_isSolution`: **Lemma 52**.
* `TimeScale.Nabla.abel`: **Theorem 53** (Abel's theorem).
* `TimeScale.Nabla.isSolutionRho_iff`, `TimeScale.Nabla.isSolution_iff_isSolutionRho`:
  **Theorem 55**.
* `TimeScale.Nabla.abel_rho`: **Theorem 56**; `TimeScale.Nabla.wronskian_const`:
  **Corollary 57**.

## Implementation notes

As in `TimeScales.SecondOrder`, `T_{κ²}` is taken to be `{t ∈ T_κ | ρ(t) ∈ T_κ}`, and Abel's
theorem and uniqueness are stated for points of `T_{κ²}` (the book writes `T_κ`); at a point
of `T_κ ∖ T_{κ²}` the equation does not constrain `y^∇`.
The existence part of Theorem 49 is not proved in the chapter (it is quoted) and is not
formalized.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

/-! ### Auxiliary duality lemmas for derivatives -/

section Aux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : TimeScale} {f : ℝ → E} {t : ℝ}

theorem nablaDifferentiableAt_iff_dual :
    T.NablaDifferentiableAt f t ↔ T.dual.DeltaDifferentiableAt (fun u ↦ f (-u)) (-t) :=
  ⟨fun h ↦ h.dual, fun ⟨_, h⟩ ↦ ⟨_, HasNablaDerivAt.of_dual' h⟩⟩

theorem deltaDifferentiableAt_neg_iff {S : TimeScale} {g : ℝ → E} {u : ℝ} :
    S.DeltaDifferentiableAt (fun v ↦ -g v) u ↔ S.DeltaDifferentiableAt g u :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, by simpa using h.neg⟩, fun ⟨_, h⟩ ↦ ⟨_, h.neg⟩⟩

theorem deltaDeriv_neg_of_mem_kappa {S : TimeScale} {g : ℝ → E} {u : ℝ} (hu : u ∈ S.kappa) :
    S.deltaDeriv (fun v ↦ -g v) u = -S.deltaDeriv g u := by
  by_cases h : S.DeltaDifferentiableAt g u
  · exact h.hasDeltaDerivAt.neg.deltaDeriv_eq hu
  · have h' : ¬S.DeltaDifferentiableAt (fun v ↦ -g v) u := fun h' ↦
      h (deltaDifferentiableAt_neg_iff.mp h')
    simp [deltaDeriv, h, h']

theorem nablaDeriv_comp_neg_of_mem {f : ℝ → E} {u : ℝ} (hu : u ∈ T.dual.kappa) :
    T.nablaDeriv f (-u) = -T.dual.deltaDeriv (fun v ↦ f (-v)) u := by
  rw [nablaDeriv_eq_neg_deltaDeriv_dual (T.mem_kappa_dual_iff.mp hu), neg_neg]

theorem deltaDifferentiableAt_congr_kappa2 {S : TimeScale} {g h : ℝ → ℂ} {u : ℝ}
    (hu : u ∈ TimeScale.kappa2 S) (heq : ∀ v ∈ S.kappa, g v = h v)
    (hg : S.DeltaDifferentiableAt g u) : S.DeltaDifferentiableAt h u :=
  let ⟨d, hd⟩ := hg; ⟨d, hd.congr_kappa hu heq⟩

theorem deltaDeriv_congr_kappa2 {S : TimeScale} {g h : ℝ → ℂ} {u : ℝ}
    (hu : u ∈ TimeScale.kappa2 S) (heq : ∀ v ∈ S.kappa, g v = h v) :
    S.deltaDeriv g u = S.deltaDeriv h u := by
  by_cases hg : S.DeltaDifferentiableAt g u
  · rw [(hg.hasDeltaDerivAt.congr_kappa hu heq).deltaDeriv_eq hu.1]
  · have hh : ¬S.DeltaDifferentiableAt h u := fun hh ↦
      hg (deltaDifferentiableAt_congr_kappa2 hu (fun v hv ↦ (heq v hv).symm) hh)
    simp [deltaDeriv, hg, hh]

/-- A nabla derivative at a point of `T_κ₂`-type only depends on values on `T_κ`. -/
theorem HasNablaDerivAt.congr_kappaNabla {f g : ℝ → ℂ} {f' : ℂ}
    (h : T.HasNablaDerivAt f f' t) (ht : -t ∈ TimeScale.kappa2 T.dual)
    (heq : ∀ s ∈ T.kappaSub, f s = g s) : T.HasNablaDerivAt g f' t := by
  have := h.dual.congr_kappa ht fun u hu ↦ heq (-u) ((T.mem_kappa_dual_iff).mp hu)
  simpa using HasNablaDerivAt.of_dual' this

end Aux

namespace Nabla

variable (T : TimeScale)

/-- The set `T_{κ²} = {t ∈ T_κ | ρ(t) ∈ T_κ}`. -/
def kappaNabla2 : Set ℝ := {t ∈ T.kappaSub | T.ρ t ∈ T.kappaSub}

variable {T}

theorem neg_mem_kappa2_dual_iff {t : ℝ} :
    -t ∈ TimeScale.kappa2 T.dual ↔ t ∈ kappaNabla2 T := by
  change (-t ∈ T.dual.kappa ∧ T.dual.σ (-t) ∈ T.dual.kappa) ↔
    (t ∈ T.kappaSub ∧ T.ρ t ∈ T.kappaSub)
  rw [sigma_neg_dual, neg_mem_kappa_dual_iff, neg_mem_kappa_dual_iff]

theorem mem_kappa2_dual_iff {u : ℝ} : u ∈ TimeScale.kappa2 T.dual ↔ -u ∈ kappaNabla2 T := by
  rw [← neg_mem_kappa2_dual_iff, neg_neg]

theorem kappaNabla2_subset_kappaNabla : kappaNabla2 T ⊆ T.kappaSub := fun _ ht ↦ ht.1

variable (T)

/-- `y` is twice nabla differentiable: `y^∇` exists on `T_κ` and `(y^∇)^∇` on `T_{κ²}`. -/
def IsTwiceNablaDiff (y : ℝ → ℂ) : Prop :=
  (∀ t ∈ T.kappaSub, T.NablaDifferentiableAt y t) ∧
    ∀ t ∈ kappaNabla2 T, T.NablaDifferentiableAt (T.nablaDeriv y) t

/-- The second order linear operator `L₂ y = y^∇∇ + p y^∇ + q y` (§6). -/
noncomputable def L2 (p q y : ℝ → ℂ) (t : ℝ) : ℂ :=
  T.nablaDeriv (T.nablaDeriv y) t + p t * T.nablaDeriv y t + q t * y t

/-- `y` solves `L₂ y = f` on `T` (§6). -/
def IsSolutionL2 (p q f y : ℝ → ℂ) : Prop :=
  IsTwiceNablaDiff T y ∧ ∀ t ∈ kappaNabla2 T, L2 T p q y t = f t

/-- **Definition 48.** `L₂ y = f` is *ν-regressive* if `p, q, f ∈ C_ld` and
`1 + ν(t) p(t) + ν²(t) q(t) ≠ 0` on `T_κ` (condition (26)). -/
structure IsRegressiveEq (p q f : ℝ → ℂ) : Prop where
  ldContinuous_p : T.IsLdContinuous p
  ldContinuous_q : T.IsLdContinuous q
  ldContinuous_f : T.IsLdContinuous f
  regressive : ∀ t ∈ T.kappaSub, 1 + (T.ν t : ℂ) * p t + (T.ν t : ℂ) ^ 2 * q t ≠ 0

/-- **Definition 50.** The nabla Wronskian `W(y₁, y₂) = y₁ y₂^∇ - y₁^∇ y₂`. -/
noncomputable def wronskian (y₁ y₂ : ℝ → ℂ) (t : ℝ) : ℂ :=
  y₁ t * T.nablaDeriv y₂ t - T.nablaDeriv y₁ t * y₂ t

/-- **Definition 50.** A fundamental system of `L₂ y = 0`. -/
def IsFundamentalSystem (p q y₁ y₂ : ℝ → ℂ) : Prop :=
  IsSolutionL2 T p q 0 y₁ ∧ IsSolutionL2 T p q 0 y₂ ∧ ∀ t ∈ T.kappaSub, wronskian T y₁ y₂ t ≠ 0

/-- Equation (30): `x^∇∇ + p(t) x^{∇ρ} + q(t) x^ρ = 0` on `T_{κ²}`. -/
def IsSolutionRho (p q x : ℝ → ℂ) : Prop :=
  IsTwiceNablaDiff T x ∧ ∀ t ∈ kappaNabla2 T,
    T.nablaDeriv (T.nablaDeriv x) t + p t * T.nablaDeriv x (T.ρ t) + q t * x (T.ρ t) = 0

/-- **Definition 54.** Equation (30) is ν-regressive if `p ∈ ℛ_ν` and `q ∈ C_ld`. -/
structure IsRegressiveRhoEq (p q : ℝ → ℂ) : Prop where
  regressive_p : T.IsNuRegressive p
  ldContinuous_q : T.IsLdContinuous q

variable {T}

/-! ### Duality bridges -/

theorem isTwiceNablaDiff_iff_dual {y : ℝ → ℂ} :
    IsTwiceNablaDiff T y ↔ SecondOrder.IsTwiceDeltaDiff T.dual (fun u ↦ y (-u)) := by
  unfold IsTwiceNablaDiff SecondOrder.IsTwiceDeltaDiff
  refine and_congr ⟨fun h u hu ↦ ?_, fun h t ht ↦ ?_⟩ ⟨fun h u hu ↦ ?_, fun h t ht ↦ ?_⟩
  · have := (h (-u) ((T.mem_kappa_dual_iff).mp hu)).dual
    simpa using this
  · exact nablaDifferentiableAt_iff_dual.mpr (h _ ((T.neg_mem_kappa_dual_iff).mpr ht))
  · have := (h (-u) (mem_kappa2_dual_iff.mp hu)).dual
    simp only [neg_neg] at this
    have := deltaDifferentiableAt_congr_kappa2 hu
      (fun v hv ↦ nablaDeriv_comp_neg_of_mem (f := y) hv) this
    exact deltaDifferentiableAt_neg_iff.mp this
  · have := h _ (neg_mem_kappa2_dual_iff.mpr ht)
    rw [nablaDifferentiableAt_iff_dual]
    refine deltaDifferentiableAt_congr_kappa2 (neg_mem_kappa2_dual_iff.mpr ht)
      (fun v hv ↦ (nablaDeriv_comp_neg_of_mem (f := y) hv).symm) ?_
    exact deltaDifferentiableAt_neg_iff.mpr this

theorem nablaDeriv_nablaDeriv_eq_dual (y : ℝ → ℂ) {t : ℝ} (ht : t ∈ kappaNabla2 T) :
    T.nablaDeriv (T.nablaDeriv y) t =
      T.dual.deltaDeriv (T.dual.deltaDeriv (fun u ↦ y (-u))) (-t) := by
  have ht' := neg_mem_kappa2_dual_iff.mpr ht
  rw [nablaDeriv_eq_neg_deltaDeriv_dual ht.1, deltaDeriv_congr_kappa2 ht'
    (fun v hv ↦ nablaDeriv_comp_neg_of_mem (f := y) hv),
    deltaDeriv_neg_of_mem_kappa ht'.1, neg_neg]

theorem L2_eq_dual (p q y : ℝ → ℂ) {t : ℝ} (ht : t ∈ kappaNabla2 T) :
    L2 T p q y t = SecondOrder.L2 T.dual (fun u ↦ -p (-u)) (fun u ↦ q (-u))
      (fun u ↦ y (-u)) (-t) := by
  unfold L2 SecondOrder.L2
  rw [nablaDeriv_nablaDeriv_eq_dual y ht, nablaDeriv_eq_neg_deltaDeriv_dual ht.1]
  simp only [neg_neg]
  ring

/-- **Duality** for solutions of `L₂ y = f`. -/
theorem isSolution_iff_dual {p q f y : ℝ → ℂ} :
    IsSolutionL2 T p q f y ↔ SecondOrder.IsSolution T.dual (fun u ↦ -p (-u)) (fun u ↦ q (-u))
      (fun u ↦ f (-u)) (fun u ↦ y (-u)) := by
  unfold IsSolutionL2 SecondOrder.IsSolution
  refine and_congr isTwiceNablaDiff_iff_dual ⟨fun h u hu ↦ ?_, fun h t ht ↦ ?_⟩
  · have := h (-u) (mem_kappa2_dual_iff.mp hu)
    rwa [L2_eq_dual _ _ _ (mem_kappa2_dual_iff.mp hu), neg_neg] at this
  · have := h (-t) (neg_mem_kappa2_dual_iff.mpr ht)
    rw [← L2_eq_dual _ _ _ ht] at this
    simpa using this

theorem isRegressiveEq_iff_dual {p q f : ℝ → ℂ} :
    IsRegressiveEq T p q f ↔ SecondOrder.IsRegressiveEq T.dual (fun u ↦ -p (-u))
      (fun u ↦ q (-u)) (fun u ↦ f (-u)) := by
  have key : ∀ u, 1 - (T.dual.μ u : ℂ) * -p (-u) + (T.dual.μ u : ℂ) ^ 2 * q (-u) =
      1 + (T.ν (-u) : ℂ) * p (-u) + (T.ν (-u) : ℂ) ^ 2 * q (-u) := fun u ↦ by
    rw [mu_dual]; ring
  constructor
  · intro h
    exact ⟨h.ldContinuous_p.dual.neg, h.ldContinuous_q.dual, h.ldContinuous_f.dual,
      fun u hu ↦ by rw [key]; exact h.regressive _ ((T.mem_kappa_dual_iff).mp hu)⟩
  · intro h
    refine ⟨IsLdContinuous.of_dual (by simpa using h.rdContinuous_p.neg),
      IsLdContinuous.of_dual h.rdContinuous_q, IsLdContinuous.of_dual h.rdContinuous_f,
      fun t ht ↦ ?_⟩
    have := h.regressive (-t) ((T.neg_mem_kappa_dual_iff).mpr ht)
    rwa [key, neg_neg] at this

theorem wronskian_eq_dual (y₁ y₂ : ℝ → ℂ) {t : ℝ} (ht : t ∈ T.kappaSub) :
    wronskian T y₁ y₂ t =
      -SecondOrder.wronskian T.dual (fun u ↦ y₁ (-u)) (fun u ↦ y₂ (-u)) (-t) := by
  unfold wronskian SecondOrder.wronskian
  rw [nablaDeriv_eq_neg_deltaDeriv_dual ht, nablaDeriv_eq_neg_deltaDeriv_dual ht]
  simp only [neg_neg]
  ring

theorem isFundamentalSystem_iff_dual {p q y₁ y₂ : ℝ → ℂ} :
    IsFundamentalSystem T p q y₁ y₂ ↔ SecondOrder.IsFundamentalSystem T.dual
      (fun u ↦ -p (-u)) (fun u ↦ q (-u)) (fun u ↦ y₁ (-u)) (fun u ↦ y₂ (-u)) := by
  unfold IsFundamentalSystem SecondOrder.IsFundamentalSystem
  have h0 : (fun u : ℝ ↦ (0 : ℝ → ℂ) (-u)) = 0 := rfl
  rw [isSolution_iff_dual, isSolution_iff_dual, h0]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h u hu ↦ ?_, fun h t ht ↦ ?_⟩)
  · have := h (-u) ((T.mem_kappa_dual_iff).mp hu)
    rwa [wronskian_eq_dual _ _ ((T.mem_kappa_dual_iff).mp hu), neg_neg, neg_ne_zero] at this
  · rw [wronskian_eq_dual _ _ ht, neg_ne_zero]
    exact h _ ((T.neg_mem_kappa_dual_iff).mpr ht)

/-! ### Theorem 46: superposition -/

/-- **Theorem 46.** Linear combinations of solutions of `L₂ y = 0` are solutions. -/
theorem IsSolutionL2.linear_comb {p q y₁ y₂ : ℝ → ℂ} (hy₁ : IsSolutionL2 T p q 0 y₁)
    (hy₂ : IsSolutionL2 T p q 0 y₂) (a b : ℂ) :
    IsSolutionL2 T p q 0 (fun s ↦ a * y₁ s + b * y₂ s) := by
  rw [isSolution_iff_dual] at hy₁ hy₂ ⊢
  exact hy₁.linear_comb hy₂ a b

/-- **Exercise 47.** A solution of `L₂ y = 0` plus a solution of `L₂ y = f` solves
`L₂ y = f`. -/
theorem IsSolutionL2.add_homogeneous {p q f u v : ℝ → ℂ} (hu : IsSolutionL2 T p q 0 u)
    (hv : IsSolutionL2 T p q f v) : IsSolutionL2 T p q f (fun s ↦ u s + v s) := by
  rw [isSolution_iff_dual] at hu hv ⊢
  exact hu.add_homogeneous hv

/-- **Theorem 46.** `L₂` is linear. -/
theorem L2_linear_comb {p q y₁ y₂ : ℝ → ℂ} (hy₁ : IsTwiceNablaDiff T y₁)
    (hy₂ : IsTwiceNablaDiff T y₂) (a b : ℂ) {t : ℝ} (ht : t ∈ kappaNabla2 T) :
    L2 T p q (fun s ↦ a * y₁ s + b * y₂ s) t = a * L2 T p q y₁ t + b * L2 T p q y₂ t := by
  rw [isTwiceNablaDiff_iff_dual] at hy₁ hy₂
  simp only [L2_eq_dual _ _ _ ht]
  exact SecondOrder.L2_linear_comb hy₁ hy₂ a b (neg_mem_kappa2_dual_iff.mpr ht)

/-! ### Uniqueness (Theorem 49) and general solutions (Theorem 51) -/

/-- **Theorem 49** (uniqueness part). Two solutions of a ν-regressive equation `L₂ y = f`
with the same initial data at `t₀ ∈ T_{κ²}` agree on `T_κ`. -/
theorem IsSolutionL2.eq_of_initial {p q f y z : ℝ → ℂ} (hreg : IsRegressiveEq T p q f)
    (hy : IsSolutionL2 T p q f y) (hz : IsSolutionL2 T p q f z) {t₀ : ℝ} (ht₀ : t₀ ∈ kappaNabla2 T)
    (h₀ : y t₀ = z t₀) (h₁ : T.nablaDeriv y t₀ = T.nablaDeriv z t₀) :
    ∀ t ∈ T.kappaSub, y t = z t := by
  rw [isSolution_iff_dual] at hy hz
  have h := SecondOrder.IsSolution.eq_of_initial (isRegressiveEq_iff_dual.mp hreg) hy hz
    (neg_mem_kappa2_dual_iff.mpr ht₀) (by simpa using h₀)
    (by rw [nablaDeriv_eq_neg_deltaDeriv_dual ht₀.1, nablaDeriv_eq_neg_deltaDeriv_dual ht₀.1,
      neg_inj] at h₁; exact h₁)
  intro t ht
  simpa using h (-t) ((T.neg_mem_kappa_dual_iff).mpr ht)

/-- **Theorem 51.** If `y₁, y₂` form a fundamental system, every solution of `L₂ y = 0` is a
linear combination of them on `T_κ`. -/
theorem IsFundamentalSystem.general_solution {p q y₁ y₂ y : ℝ → ℂ}
    (hreg : IsRegressiveEq T p q 0) (hfs : IsFundamentalSystem T p q y₁ y₂)
    (hy : IsSolutionL2 T p q 0 y) : ∃ α β : ℂ, ∀ t ∈ T.kappaSub, y t = α * y₁ t + β * y₂ t := by
  rw [isFundamentalSystem_iff_dual] at hfs
  rw [isSolution_iff_dual] at hy
  obtain ⟨α, β, h⟩ := SecondOrder.IsFundamentalSystem.general_solution
    (isRegressiveEq_iff_dual.mp hreg) hfs hy
  exact ⟨α, β, fun t ht ↦ by simpa using h (-t) ((T.neg_mem_kappa_dual_iff).mpr ht)⟩

/-! ### Lemma 52 and Abel's theorem (Theorem 53) -/

/-- **Lemma 52 (i).** `W(y₁, y₂) = y₁^ρ y₂^∇ - y₁^∇ y₂^ρ`. -/
theorem wronskian_eq_rho {y₁ y₂ : ℝ → ℂ} {t : ℝ} (ht : t ∈ T)
    (h₁ : T.NablaDifferentiableAt y₁ t) (h₂ : T.NablaDifferentiableAt y₂ t) :
    wronskian T y₁ y₂ t =
      y₁ (T.ρ t) * T.nablaDeriv y₂ t - T.nablaDeriv y₁ t * y₂ (T.ρ t) := by
  rw [h₁.hasNablaDerivAt.apply_rho ht, h₂.hasNablaDerivAt.apply_rho ht, wronskian]
  simp only [Complex.real_smul]
  ring

/-- **Lemma 52 (ii).** `W^∇ = y₁^ρ y₂^∇∇ - y₁^∇∇ y₂^ρ` on `T_{κ²}`. -/
theorem hasNablaDerivAt_wronskian {y₁ y₂ : ℝ → ℂ} (h₁ : IsTwiceNablaDiff T y₁)
    (h₂ : IsTwiceNablaDiff T y₂) {t : ℝ} (ht : t ∈ kappaNabla2 T) :
    T.HasNablaDerivAt (wronskian T y₁ y₂)
      (y₁ (T.ρ t) * T.nablaDeriv (T.nablaDeriv y₂) t -
        T.nablaDeriv (T.nablaDeriv y₁) t * y₂ (T.ρ t)) t := by
  rw [isTwiceNablaDiff_iff_dual] at h₁ h₂
  have h := (SecondOrder.hasDeltaDerivAt_wronskian h₁ h₂ (neg_mem_kappa2_dual_iff.mpr ht)).neg
  have := (HasNablaDerivAt.of_dual' (T := T) (f := fun s ↦
    -SecondOrder.wronskian T.dual (fun u ↦ y₁ (-u)) (fun u ↦ y₂ (-u)) (-s))
    (by simpa using h)).congr_kappaNabla (neg_mem_kappa2_dual_iff.mpr ht)
    fun s hs ↦ (wronskian_eq_dual _ _ hs).symm
  rw [nablaDeriv_nablaDeriv_eq_dual _ ht, nablaDeriv_nablaDeriv_eq_dual _ ht]
  simpa [sigma_neg_dual] using this

/-- **Lemma 52 (iii)** for solutions, i.e. the key step of **Theorem 53**:
`W^∇ = (-p - ν q) W` on `T_{κ²}` for two solutions of `L₂ y = 0`. -/
theorem hasNablaDerivAt_wronskian_of_isSolution {p q y₁ y₂ : ℝ → ℂ}
    (h₁ : IsSolutionL2 T p q 0 y₁) (h₂ : IsSolutionL2 T p q 0 y₂) {t : ℝ} (ht : t ∈ kappaNabla2 T) :
    T.HasNablaDerivAt (wronskian T y₁ y₂) ((-p t - (T.ν t : ℂ) * q t) * wronskian T y₁ y₂ t) t := by
  rw [isSolution_iff_dual] at h₁ h₂
  have h := (SecondOrder.hasDeltaDerivAt_wronskian_of_isSolution h₁ h₂
    (neg_mem_kappa2_dual_iff.mpr ht)).neg
  have := (HasNablaDerivAt.of_dual' (T := T) (f := fun s ↦
    -SecondOrder.wronskian T.dual (fun u ↦ y₁ (-u)) (fun u ↦ y₂ (-u)) (-s))
    (by simpa using h)).congr_kappaNabla (neg_mem_kappa2_dual_iff.mpr ht)
    fun s hs ↦ (wronskian_eq_dual _ _ hs).symm
  convert this using 1
  rw [wronskian_eq_dual _ _ ht.1, mu_neg_dual]
  ring

/-- **Theorem 53 (Abel's theorem).** For two solutions of a ν-regressive equation
`L₂ y = 0`, `W(t) = ê_{-p-νq}(t, t₀) W(t₀)` (for `t, t₀ ∈ T_{κ²}`). -/
theorem abel {p q y₁ y₂ : ℝ → ℂ} (hreg : IsRegressiveEq T p q 0)
    (h₁ : IsSolutionL2 T p q 0 y₁) (h₂ : IsSolutionL2 T p q 0 y₂) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ kappaNabla2 T) (ht : t ∈ kappaNabla2 T) :
    wronskian T y₁ y₂ t =
      T.nablaExp (fun s ↦ -p s - (T.ν s : ℂ) * q s) t t₀ * wronskian T y₁ y₂ t₀ := by
  rw [isSolution_iff_dual] at h₁ h₂
  have h := SecondOrder.abel (isRegressiveEq_iff_dual.mp hreg) h₁ h₂
    (neg_mem_kappa2_dual_iff.mpr ht₀) (neg_mem_kappa2_dual_iff.mpr ht)
  rw [wronskian_eq_dual _ _ ht.1, wronskian_eq_dual _ _ ht₀.1, h, nablaExp_eq_dual]
  have hfun : (fun s ↦ -(-p (-s)) + (T.dual.μ s : ℂ) * q (-s)) =
      fun u ↦ -(-p (-u) - (T.ν (-u) : ℂ) * q (-u)) := by
    funext s; rw [mu_dual]; ring
  rw [hfun]
  ring

/-! ### The form (30): Theorems 55 and 56, Corollary 57 -/

theorem isSolutionRho_iff_dual {p q x : ℝ → ℂ} :
    IsSolutionRho T p q x ↔ SecondOrder.IsSolutionSigma T.dual (fun u ↦ -p (-u))
      (fun u ↦ q (-u)) (fun u ↦ x (-u)) := by
  unfold IsSolutionRho SecondOrder.IsSolutionSigma
  refine and_congr isTwiceNablaDiff_iff_dual ⟨fun h u hu ↦ ?_, fun h t ht ↦ ?_⟩
  · have := h (-u) (mem_kappa2_dual_iff.mp hu)
    have hk := (mem_kappa2_dual_iff.mp hu)
    rw [nablaDeriv_nablaDeriv_eq_dual _ hk, nablaDeriv_eq_neg_deltaDeriv_dual hk.2] at this
    simp only [neg_neg] at this ⊢
    rw [sigma_dual]
    simp only [neg_neg]
    linear_combination this
  · have := h (-t) (neg_mem_kappa2_dual_iff.mpr ht)
    rw [nablaDeriv_nablaDeriv_eq_dual _ ht, nablaDeriv_eq_neg_deltaDeriv_dual ht.2]
    simp only [neg_neg, sigma_neg_dual] at this ⊢
    linear_combination this

/-- **Theorem 55** (first half). If (30) is ν-regressive, it is equivalent to the ν-regressive
equation `L₂ y = 0` with `p₁ = (p - ν q)/(1 - ν p)` and `q₁ = q/(1 - ν p)`. -/
theorem isSolutionRho_iff {p q x : ℝ → ℂ} (hreg : IsRegressiveRhoEq T p q) :
    let p₁ : ℝ → ℂ := fun t ↦ (p t - (T.ν t : ℂ) * q t) / (1 - (T.ν t : ℂ) * p t)
    let q₁ : ℝ → ℂ := fun t ↦ q t / (1 - (T.ν t : ℂ) * p t)
    IsRegressiveEq T p₁ q₁ 0 ∧ (IsSolutionRho T p q x ↔ IsSolutionL2 T p₁ q₁ 0 x) := by
  intro p₁ q₁
  have hd : SecondOrder.IsRegressiveSigmaEq T.dual (fun u ↦ -p (-u)) (fun u ↦ q (-u)) :=
    ⟨hreg.regressive_p.dual, hreg.ldContinuous_q.dual⟩
  obtain ⟨hr, hiff⟩ := SecondOrder.isSolutionSigma_iff (x := fun u ↦ x (-u)) hd
  have hp₁ : (fun t ↦ ((-p (-t)) + (T.dual.μ t : ℂ) * q (-t)) / (1 + (T.dual.μ t : ℂ) *
      (-p (-t)))) = fun u ↦ -p₁ (-u) := by
    funext u; simp only [p₁, mu_dual]; ring
  have hq₁ : (fun t ↦ q (-t) / (1 + (T.dual.μ t : ℂ) * (-p (-t)))) = fun u ↦ q₁ (-u) := by
    funext u; simp only [q₁, mu_dual]; ring
  rw [hp₁, hq₁] at hr hiff
  refine ⟨isRegressiveEq_iff_dual.mpr hr, ?_⟩
  rw [isSolutionRho_iff_dual, hiff, isSolution_iff_dual]
  rfl

/-- **Theorem 55** (second half). If `L₂ y = 0` is ν-regressive, it is equivalent to the
ν-regressive equation (31) of the form (30) with `p₂ = (p + ν q)/(1 + ν p + ν² q)` and
`q₂ = q/(1 + ν p + ν² q)`. -/
theorem isSolution_iff_isSolutionRho {p q x : ℝ → ℂ} (hreg : IsRegressiveEq T p q 0) :
    let d : ℝ → ℂ := fun t ↦ 1 + (T.ν t : ℂ) * p t + (T.ν t : ℂ) ^ 2 * q t
    let p₂ : ℝ → ℂ := fun t ↦ (p t + (T.ν t : ℂ) * q t) / d t
    let q₂ : ℝ → ℂ := fun t ↦ q t / d t
    IsRegressiveRhoEq T p₂ q₂ ∧ (IsSolutionL2 T p q 0 x ↔ IsSolutionRho T p₂ q₂ x) := by
  intro d p₂ q₂
  obtain ⟨hr, hiff⟩ := SecondOrder.isSolution_iff_isSolutionSigma (x := fun u ↦ x (-u))
    (isRegressiveEq_iff_dual.mp hreg)
  have hd : ∀ u, (1 - (T.dual.μ u : ℂ) * -p (-u) + (T.dual.μ u : ℂ) ^ 2 * q (-u)) = d (-u) :=
    fun u ↦ by simp only [d, mu_dual]; ring
  have hp₂ : (fun t ↦ (-p (-t) - (T.dual.μ t : ℂ) * q (-t)) /
      (1 - (T.dual.μ t : ℂ) * -p (-t) + (T.dual.μ t : ℂ) ^ 2 * q (-t))) =
      fun u ↦ -p₂ (-u) := by
    funext u; rw [hd]; simp only [p₂, mu_dual]; ring
  have hq₂ : (fun t ↦ q (-t) /
      (1 - (T.dual.μ t : ℂ) * -p (-t) + (T.dual.μ t : ℂ) ^ 2 * q (-t))) =
      fun u ↦ q₂ (-u) := by
    funext u; rw [hd]
  rw [hp₂, hq₂] at hr hiff
  have h0 : (fun u : ℝ ↦ (0 : ℝ → ℂ) (-u)) = 0 := rfl
  refine ⟨⟨(isNuRegressive_iff_dual).mpr hr.regressive_p,
    IsLdContinuous.of_dual hr.rdContinuous_q⟩, ?_⟩
  rw [isSolution_iff_dual, h0, hiff, isSolutionRho_iff_dual]

/-- **Theorem 56 (Abel's theorem for (30)).** `W(t) = W(t₀) ê_{⊖_ν p}(t, t₀)` on `T_{κ²}`. -/
theorem abel_rho {p q x₁ x₂ : ℝ → ℂ} (hreg : IsRegressiveRhoEq T p q)
    (h₁ : IsSolutionRho T p q x₁) (h₂ : IsSolutionRho T p q x₂) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ kappaNabla2 T) (ht : t ∈ kappaNabla2 T) :
    wronskian T x₁ x₂ t = wronskian T x₁ x₂ t₀ * T.nablaExp (T.nuCircleMinus p) t t₀ := by
  rw [isSolutionRho_iff_dual] at h₁ h₂
  have h := SecondOrder.abel_sigma ⟨hreg.regressive_p.dual, hreg.ldContinuous_q.dual⟩ h₁ h₂
    (neg_mem_kappa2_dual_iff.mpr ht₀) (neg_mem_kappa2_dual_iff.mpr ht)
  rw [wronskian_eq_dual _ _ ht.1, wronskian_eq_dual _ _ ht₀.1, h, nablaExp_eq_dual]
  have hfun : T.dual.circleMinus (fun u ↦ -p (-u)) = fun u ↦ -T.nuCircleMinus p (-u) := by
    funext u; rw [nuCircleMinus_dual]
  rw [hfun]
  ring

/-- **Corollary 57.** If `q ∈ C_ld`, the Wronskian of two solutions of `x^∇∇ + q(t) x^ρ = 0`
is constant on `T_{κ²}`. -/
theorem wronskian_const {q x₁ x₂ : ℝ → ℂ} (hq : T.IsLdContinuous q)
    (h₁ : IsSolutionRho T 0 q x₁) (h₂ : IsSolutionRho T 0 q x₂) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ kappaNabla2 T) (ht : t ∈ kappaNabla2 T) :
    wronskian T x₁ x₂ t = wronskian T x₁ x₂ t₀ := by
  have h := abel_rho ⟨isNuRegressive_zero T, hq⟩ h₁ h₂ ht₀ ht
  have h0 : T.nuCircleMinus (0 : ℝ → ℂ) = 0 := by
    funext s
    simp [nuCircleMinus]
  rw [h, h0, nablaExp_zero, mul_one]

end Nabla

end TimeScale
