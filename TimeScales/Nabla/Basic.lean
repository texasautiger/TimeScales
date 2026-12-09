/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Extensions.NablaIntegral

/-!
# Nabla calculus: supplementary duality lemmas (Anderson et al., §§2–3)

The nabla derivative, ld-continuity, the nabla integral, `ν`, `T_κ` (`TimeScale.kappaSub`) and
the dual time scale `-T` are those of Chapter 8 (`TimeScales/Extensions/`). This file adds the
duality lemmas and calculus rules that the formalization of *Advances in Dynamic Equations on
Time Scales*, Chapter 3, needs on top of them.

## Main results

* `TimeScale.neg_mem_kappa_dual_iff`: `-t ∈ (-T)^κ ↔ t ∈ T_κ`.
* `TimeScale.hasNablaDerivAt_iff_of_isLeftScattered` (**Theorem 2**) and
  `TimeScale.nablaDeriv_eq_neg_deltaDeriv_dual` (the nabla derivative is minus the dual delta
  derivative on `T_κ`).
* `TimeScale.HasNablaDerivAt.const_mul`: part of **Theorem 3**.
* `TimeScale.nablaIntegral_const`, `TimeScale.nablaIntegral_const_mul`,
  `TimeScale.nablaIntegral_mono`.
-/

@[expose] public section

-- from Dual
open Set Filter Topology
open scoped Pointwise

namespace TimeScale

section Dual

variable (T : TimeScale) {t u : ℝ}

private theorem set_gt_dual (u : ℝ) :
    {s : ℝ | s ∈ T.dual ∧ u < s} = -{s : ℝ | s ∈ T ∧ s < -u} := by
  ext s
  simp only [mem_dual, Set.mem_ofPred_eq, Set.mem_neg]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

private theorem set_lt_dual (u : ℝ) :
    {s : ℝ | s ∈ T.dual ∧ s < u} = -{s : ℝ | s ∈ T ∧ -u < s} := by
  ext s
  simp only [mem_dual, Set.mem_ofPred_eq, Set.mem_neg]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

private theorem exists_gt_dual_iff (u : ℝ) :
    (∃ s ∈ T.dual, u < s) ↔ ∃ s ∈ T, s < -u := by
  constructor
  · rintro ⟨s, hs, hus⟩; exact ⟨-s, hs, by linarith⟩
  · rintro ⟨s, hs, hsu⟩; exact ⟨-s, by simpa using hs, by linarith⟩

private theorem exists_lt_dual_iff (u : ℝ) :
    (∃ s ∈ T.dual, s < u) ↔ ∃ s ∈ T, -u < s := by
  constructor
  · rintro ⟨s, hs, hsu⟩; exact ⟨-s, hs, by linarith⟩
  · rintro ⟨s, hs, hus⟩; exact ⟨-s, by simpa using hs, by linarith⟩

theorem sigma_neg_dual (t : ℝ) : T.dual.σ (-t) = -T.ρ t := by
  rw [sigma_dual, neg_neg]

theorem rho_neg_dual (t : ℝ) : T.dual.ρ (-t) = -T.σ t := by
  rw [rho_dual, neg_neg]

/-! ### The backward graininess -/

theorem rho_add_nu (t : ℝ) : T.ρ t + T.ν t = t := by
  unfold ν; ring

theorem rho_eq_sub_nu (t : ℝ) : T.ρ t = t - T.ν t := by
  unfold ν; ring

theorem nu_eq_zero_iff (t : ℝ) : T.ν t = 0 ↔ T.ρ t = t := by
  unfold ν; constructor <;> intro h <;> linarith

theorem nu_pos_iff (t : ℝ) : 0 < T.ν t ↔ T.ρ t < t := by
  unfold ν; constructor <;> intro h <;> linarith

theorem mu_neg_dual (t : ℝ) : T.dual.μ (-t) = T.ν t := by
  rw [mu_dual, neg_neg]

/-! ### Classification of points under duality -/

theorem isRightDense_dual_iff : T.dual.IsRightDense (-t) ↔ T.IsLeftDense t := by
  unfold IsRightDense IsLeftDense
  rw [sigma_neg_dual, mem_dual, neg_neg, exists_gt_dual_iff, neg_neg, neg_inj]

theorem isLeftDense_dual_iff : T.dual.IsLeftDense (-t) ↔ T.IsRightDense t := by
  unfold IsRightDense IsLeftDense
  rw [rho_neg_dual, mem_dual, neg_neg, exists_lt_dual_iff, neg_neg, neg_inj]

theorem isRightScattered_dual_iff : T.dual.IsRightScattered (-t) ↔ T.IsLeftScattered t := by
  unfold IsRightScattered IsLeftScattered
  rw [sigma_neg_dual, mem_dual, neg_neg, neg_lt_neg_iff]

theorem isLeftScattered_dual_iff : T.dual.IsLeftScattered (-t) ↔ T.IsRightScattered t := by
  unfold IsRightScattered IsLeftScattered
  rw [rho_neg_dual, mem_dual, neg_neg, neg_lt_neg_iff]

theorem isGreatest_dual_iff : IsGreatest (T.dual : Set ℝ) (-t) ↔ IsLeast (T : Set ℝ) t := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun s hs ↦ ?_⟩
    have := h2 (show -s ∈ T.dual by simpa using hs)
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun s hs ↦ ?_⟩
    have := h2 (show -s ∈ T by simpa using hs)
    linarith

theorem isLeast_dual_iff : IsLeast (T.dual : Set ℝ) (-t) ↔ IsGreatest (T : Set ℝ) t := by
  have := T.dual.isGreatest_dual_iff (t := -t)
  rw [dual_dual, neg_neg] at this
  exact this.symm

/-- Left-scattered points of `T` are classified in the usual trichotomy. -/
theorem isLeftScattered_or_rho_eq (ht : t ∈ T) : T.IsLeftScattered t ∨ T.ρ t = t := by
  rcases lt_or_eq_of_le (T.rho_le t) with h | h
  · exact Or.inl ⟨ht, h⟩
  · exact Or.inr h

/-! ### The set `T_κ` -/

theorem neg_mem_kappa_dual_iff : -t ∈ T.dual.kappa ↔ t ∈ T.kappaSub := by
  change (-t ∈ T.dual ∧ ¬(IsGreatest (T.dual : Set ℝ) (-t) ∧ ¬T.dual.IsLeftDense (-t))) ↔
    (t ∈ T ∧ ¬(IsLeast (T : Set ℝ) t ∧ ¬T.IsRightDense t))
  rw [mem_dual, neg_neg, isGreatest_dual_iff, isLeftDense_dual_iff]

theorem mem_kappa_dual_iff : u ∈ T.dual.kappa ↔ -u ∈ T.kappaSub := by
  rw [← neg_mem_kappa_dual_iff, neg_neg]

/-! ### Neighborhoods under reflection -/

theorem map_neg_nhdsWithin_dual' (u : ℝ) :
    Filter.map Neg.neg (𝓝[(T.dual : Set ℝ)] u) = 𝓝[(T : Set ℝ)] (-u) := by
  have := T.dual.map_neg_nhdsWithin_dual u
  rwa [dual_dual] at this

end Dual

end TimeScale

-- from LdContinuous
open Set Filter Topology
open scoped Pointwise

namespace TimeScale

section Defs

variable {α : Type*} [TopologicalSpace α]

variable {T : TimeScale} {f g : ℝ → α}

theorem IsLdContinuous.of_dual (hf : T.dual.IsRdContinuous (fun u ↦ f (-u))) :
    T.IsLdContinuous f :=
  isLdContinuous_iff_dual.mpr hf

/-- An rd-continuous function on `-T` gives an ld-continuous function on `T`. -/
theorem IsRdContinuous.ldContinuous_neg {g : ℝ → α} (hg : T.dual.IsRdContinuous g) :
    T.IsLdContinuous (fun t ↦ g (-t)) :=
  IsLdContinuous.of_dual (by simpa using hg)

theorem IsLdContinuous.of_continuousOn (h : ContinuousOn f (T : Set ℝ)) :
    T.IsLdContinuous f :=
  IsLdContinuous.of_dual (IsRdContinuous.of_continuousOn
    (h.comp continuous_neg.continuousOn (fun u hu ↦ by simpa using hu)))

theorem isLdContinuous_const (T : TimeScale) (c : α) : T.IsLdContinuous (fun _ ↦ c) :=
  IsLdContinuous.of_continuous continuous_const

theorem isLdContinuous_id (T : TimeScale) : T.IsLdContinuous (fun t : ℝ ↦ t) :=
  IsLdContinuous.of_continuous continuous_id

theorem IsLdContinuous.congr (hf : T.IsLdContinuous f) (heq : ∀ t ∈ T, f t = g t) :
    T.IsLdContinuous g :=
  IsLdContinuous.of_dual (hf.dual.congr fun u hu ↦ heq (-u) hu)

theorem IsLdContinuous.add {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {f g : ℝ → E} (hf : T.IsLdContinuous f) (hg : T.IsLdContinuous g) :
    T.IsLdContinuous (fun t ↦ f t + g t) :=
  IsLdContinuous.of_dual (hf.dual.add hg.dual)

theorem IsLdContinuous.neg {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousNeg E]
    {f : ℝ → E} (hf : T.IsLdContinuous f) : T.IsLdContinuous (fun t ↦ -f t) :=
  IsLdContinuous.of_dual hf.dual.neg

theorem IsLdContinuous.sub {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousSub E]
    {f g : ℝ → E} (hf : T.IsLdContinuous f) (hg : T.IsLdContinuous g) :
    T.IsLdContinuous (fun t ↦ f t - g t) :=
  IsLdContinuous.of_dual (hf.dual.sub hg.dual)

theorem IsLdContinuous.mul {R : Type*} [Mul R] [TopologicalSpace R] [ContinuousMul R]
    {f g : ℝ → R} (hf : T.IsLdContinuous f) (hg : T.IsLdContinuous g) :
    T.IsLdContinuous (fun t ↦ f t * g t) :=
  IsLdContinuous.of_dual (hf.dual.mul hg.dual)

theorem IsLdContinuous.smul {R E : Type*} [SMul R E] [TopologicalSpace R] [TopologicalSpace E]
    [ContinuousSMul R E] {c : ℝ → R} {f : ℝ → E}
    (hc : T.IsLdContinuous c) (hf : T.IsLdContinuous f) :
    T.IsLdContinuous (fun t ↦ c t • f t) :=
  IsLdContinuous.of_dual (hc.dual.smul hf.dual)

theorem IsLdContinuous.const_mul {R : Type*} [Mul R] [TopologicalSpace R] [ContinuousMul R]
    {f : ℝ → R} (c : R) (hf : T.IsLdContinuous f) : T.IsLdContinuous (fun t ↦ c * f t) :=
  IsLdContinuous.of_dual (hf.dual.const_mul c)

theorem IsLdContinuous.norm {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} (hf : T.IsLdContinuous f) : T.IsLdContinuous (fun t ↦ ‖f t‖) :=
  IsLdContinuous.of_dual hf.dual.norm

/-- The backward graininess `ν` is ld-continuous. -/
theorem isLdContinuous_nu (T : TimeScale) : T.IsLdContinuous T.ν :=
  IsLdContinuous.of_dual (T.dual.isRdContinuous_mu.congr fun u _ ↦ mu_dual T u)

/-- If `f` is ld-continuous then so is the composition `f ∘ ρ`. -/
theorem IsLdContinuous.rhoComp {f : ℝ → α} (hf : T.IsLdContinuous f) :
    T.IsLdContinuous (fun t ↦ f (T.ρ t)) := by
  have := hf.dual.sigmaComp
  refine IsLdContinuous.of_dual ?_
  refine this.congr fun u _ ↦ ?_
  simp only [sigmaComp, sigma_dual, neg_neg]

end Defs

end TimeScale

-- from NablaDeriv
open Set Filter Topology

namespace TimeScale

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : TimeScale} {f g : ℝ → E} {f' g' : E} {t : ℝ}

/-- Duality in the form `(f ∘ neg)^Δ(-t) = g' ⇒ f^∇(t) = -g'`. -/
theorem HasNablaDerivAt.of_dual' {g' : E} (h : T.dual.HasDeltaDerivAt (fun u ↦ f (-u)) g' (-t)) :
    T.HasNablaDerivAt f (-g') t :=
  HasNablaDerivAt.of_dual (by simpa using h)

/-- Delta differentiability on `-T` of a reflected function, phrased at an arbitrary point. -/
theorem hasDeltaDerivAt_dual_iff {u : ℝ} {g : ℝ → E} :
    T.dual.HasDeltaDerivAt g f' u ↔ T.HasNablaDerivAt (fun s ↦ g (-s)) (-f') (-u) := by
  rw [hasNablaDerivAt_iff_dual]
  simp only [neg_neg]

theorem HasNablaDerivAt.congr_of_eventuallyEq (h : T.HasNablaDerivAt f f' t)
    (heq : f =ᶠ[𝓝[(T : Set ℝ)] t] g) (hρ : f (T.ρ t) = g (T.ρ t)) :
    T.HasNablaDerivAt g f' t := by
  intro ε hε
  filter_upwards [h ε hε, heq] with s hs hfg
  rwa [← hρ, ← hfg]

/-- **Theorem 2(ii)**: at a left-scattered point, nabla differentiability is continuity, and
`f^∇(t) = (f(t) - f(ρ(t))) / ν(t)`. -/
theorem hasNablaDerivAt_iff_of_isLeftScattered (T : TimeScale) (hls : T.IsLeftScattered t) :
    T.HasNablaDerivAt f f' t ↔
      ContinuousWithinAt f (T : Set ℝ) t ∧ f' = (T.ν t)⁻¹ • (f t - f (T.ρ t)) := by
  have hrs : T.dual.IsRightScattered (-t) := (T.isRightScattered_dual_iff).mpr hls
  rw [hasNablaDerivAt_iff_dual, T.dual.hasDeltaDerivAt_iff_of_isRightScattered hrs]
  have hcont : ContinuousWithinAt (fun u ↦ f (-u)) (T.dual : Set ℝ) (-t) ↔
      ContinuousWithinAt f (T : Set ℝ) t := by
    constructor
    · intro hc
      have := hc.comp (f := Neg.neg) continuous_neg.continuousWithinAt
        (fun s hs ↦ (T.mem_dual).mpr (by rw [neg_neg]; exact hs))
      simpa [Function.comp_def] using this
    · intro hc
      have hc' : ContinuousWithinAt f (T : Set ℝ) (- -t) := by rwa [neg_neg]
      have := hc'.comp (f := Neg.neg) (x := -t) (s := (T.dual : Set ℝ))
        continuous_neg.continuousWithinAt (fun s hs ↦ hs)
      simpa [Function.comp_def] using this
  rw [hcont, sigma_neg_dual, mu_neg_dual, neg_neg]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← neg_neg f', h, ← smul_neg, neg_sub, neg_neg]
  · rw [h, ← smul_neg, neg_sub, neg_neg]

theorem NablaDifferentiableAt.dual (h : T.NablaDifferentiableAt f t) :
    T.dual.DeltaDifferentiableAt (fun u ↦ f (-u)) (-t) :=
  let ⟨_, h⟩ := h; ⟨_, h.dual⟩

theorem nablaDeriv_of_not_nablaDifferentiableAt (h : ¬T.NablaDifferentiableAt f t) :
    T.nablaDeriv f t = 0 := by
  have : ¬T.dual.DeltaDifferentiableAt (fun u ↦ f (-u)) (-t) := fun ⟨g, hg⟩ ↦
    h ⟨-g, HasNablaDerivAt.of_dual' hg⟩
  simp [nablaDeriv, h]

theorem HasNablaDerivAt.fun_add (hf : T.HasNablaDerivAt f f' t) (hg : T.HasNablaDerivAt g g' t) :
    T.HasNablaDerivAt (fun s ↦ f s + g s) (f' + g') t :=
  hf.add hg

theorem HasNablaDerivAt.fun_sub (hf : T.HasNablaDerivAt f f' t) (hg : T.HasNablaDerivAt g g' t) :
    T.HasNablaDerivAt (fun s ↦ f s - g s) (f' - g') t :=
  hf.sub hg

theorem HasNablaDerivAt.fun_neg (hf : T.HasNablaDerivAt f f' t) :
    T.HasNablaDerivAt (fun s ↦ -f s) (-f') t :=
  hf.neg

/-- On `T_κ` the nabla derivative is minus the dual delta derivative of `f ∘ neg`. -/
theorem nablaDeriv_eq_neg_deltaDeriv_dual (ht : t ∈ T.kappaSub) :
    T.nablaDeriv f t = -T.dual.deltaDeriv (fun u ↦ f (-u)) (-t) := by
  by_cases h : T.NablaDifferentiableAt f t
  · have hd := h.hasNablaDerivAt
    rw [hd.dual.deltaDeriv_eq (T.mem_kappa_dual.mpr (by simpa using ht)), neg_neg]
  · have h' : ¬T.dual.DeltaDifferentiableAt (fun u ↦ f (-u)) (-t) := fun ⟨g, hg⟩ ↦
      h ⟨-g, HasNablaDerivAt.of_dual' hg⟩
    simp [nablaDeriv, deltaDeriv, h, h']

/-- A function with zero nabla derivative on `T_κ` is constant on `T`. -/
theorem eq_of_hasNablaDerivAt_zero (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (h : ∀ t ∈ T.kappaSub, T.HasNablaDerivAt f 0 t) : f a = f b := by
  have := T.dual.eq_of_hasDeltaDerivAt_zero (f := fun u ↦ f (-u)) (a := -a) (b := -b)
    (by simpa using ha) (by simpa using hb) (fun u hu ↦ by
      have := (h (-u) ((T.mem_kappa_dual_iff).mp hu)).dual
      simpa using this)
  simpa using this

/-- Two functions with the same nabla derivative on `T_κ` differ by a constant. -/
theorem sub_eq_of_hasNablaDerivAt_eq (T : TimeScale) {f' : ℝ → E} {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hf : ∀ t ∈ T.kappaSub, T.HasNablaDerivAt f (f' t) t)
    (hg : ∀ t ∈ T.kappaSub, T.HasNablaDerivAt g (f' t) t) :
    f a - g a = f b - g b :=
  T.eq_of_hasNablaDerivAt_zero (f := fun s ↦ f s - g s) ha hb fun t ht ↦ by
    have := (hf t ht).sub (hg t ht)
    rw [sub_self] at this
    exact this

end NormedSpace

section NormedField

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
variable {T : TimeScale} {f g : ℝ → 𝕂} {f' g' : 𝕂} {t : ℝ}

theorem HasNablaDerivAt.const_mul (c : 𝕂) (hf : T.HasNablaDerivAt f f' t) :
    T.HasNablaDerivAt (fun s ↦ c * f s) (c * f') t := by
  have := HasNablaDerivAt.of_dual' (T := T) (f := fun s ↦ c * f s)
    (hf.dual.const_mul c)
  simpa using this

theorem HasNablaDerivAt.fun_mul (hf : T.HasNablaDerivAt f f' t) (hg : T.HasNablaDerivAt g g' t)
    (ht : t ∈ T) : T.HasNablaDerivAt (fun s ↦ f s * g s) (f' * g t + f (T.ρ t) * g') t :=
  hf.mul hg ht

theorem HasNablaDerivAt.fun_mul' (hf : T.HasNablaDerivAt f f' t) (hg : T.HasNablaDerivAt g g' t)
    (ht : t ∈ T) : T.HasNablaDerivAt (fun s ↦ f s * g s) (f' * g (T.ρ t) + f t * g') t :=
  hf.mul' hg ht

end NormedField

end TimeScale

-- from NablaIntegral
open Set Filter Topology MeasureTheory

namespace TimeScale

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (T : TimeScale) (f g : ℝ → E)

theorem nablaIntegral_const_mul {𝕂 : Type*} [RCLike 𝕂] (c : 𝕂) (f : ℝ → 𝕂) (a b : ℝ) :
    T.nablaIntegral (fun t ↦ c * f t) a b = c * T.nablaIntegral f a b :=
  T.dual.deltaIntegral_const_mul c _ _ _

theorem nablaIntegral_const [CompleteSpace E] {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (c : E) :
    T.nablaIntegral (fun _ ↦ c) a b = (b - a) • c := by
  unfold nablaIntegral
  rw [T.dual.deltaIntegral_const (by simpa using hb) (by simpa using ha)]
  congr 1
  ring

end Defs

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
variable (T : TimeScale) {f g : ℝ → E}

theorem nablaIntegral_mono {f g : ℝ → ℝ} (hf : T.IsLdContinuous f) (hg : T.IsLdContinuous g)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hle : ∀ t ∈ (T : Set ℝ) ∩ Ioc a b, f t ≤ g t) :
    T.nablaIntegral f a b ≤ T.nablaIntegral g a b := by
  unfold nablaIntegral
  refine T.dual.deltaIntegral_mono hf.dual hg.dual (by simpa using hb) (by simpa using ha)
    (by linarith) fun u hu ↦ hle (-u) ⟨hu.1, ?_, ?_⟩
  · linarith [hu.2.2]
  · linarith [hu.2.1]

end Properties

end TimeScale
