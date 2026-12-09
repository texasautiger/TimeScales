/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.DeltaIntegral
public import TimeScales.Nabla.NablaDeriv
public import TimeScales.Nabla.LdContinuous

/-!
# The nabla integral (Anderson–Bullock–Erbe–Peterson–Tran, §1)

For an ld-continuous `f` the chapter defines `∫_a^b f(t) ∇t = F(b) - F(a)` where `F` is a
nabla antiderivative of `f`. We define the nabla integral as the delta (Lebesgue `Δ`-measure)
integral of the reflection over the dual time scale,
`∫_a^b f(t) ∇t := ∫_{-b}^{-a} f(-u) Δu` on `-T`,
and prove the two fundamental theorems of calculus, which show that this agrees with the
chapter's definition (`TimeScale.nablaIntegral_eq_sub_of_hasNablaDerivAt`) and that every
ld-continuous function has a nabla antiderivative (`TimeScale.hasNablaDerivAt_nablaIntegral`).

## Main results

* `TimeScale.hasNablaDerivAt_nablaIntegral`: existence of antiderivatives (`F^∇ = f`).
* `TimeScale.nablaIntegral_eq_sub_of_hasNablaDerivAt`: `∫_a^b F^∇(t) ∇t = F(b) - F(a)`.
* `TimeScale.nablaIntegral_rho`: `∫_{ρ(t)}^t f(s) ∇s = ν(t) f(t)`.
* `TimeScale.nablaIntegral_add_adjacent`: additivity over adjacent intervals.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeScale

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The signed nabla integral `∫_a^b f(t) ∇t` on a time scale `T`, defined through the dual
time scale: `∫_a^b f(t) ∇t = ∫_{-b}^{-a} f(-u) Δu` on `-T`. -/
noncomputable def nablaIntegral (T : TimeScale) (f : ℝ → E) (a b : ℝ) : E :=
  T.dual.deltaIntegral (fun u ↦ f (-u)) (-b) (-a)

variable (T : TimeScale) (f g : ℝ → E)

@[simp]
theorem nablaIntegral_self (a : ℝ) : T.nablaIntegral f a a = 0 :=
  T.dual.deltaIntegral_self _ _

theorem nablaIntegral_symm (a b : ℝ) :
    T.nablaIntegral f b a = -T.nablaIntegral f a b :=
  T.dual.deltaIntegral_symm _ _ _

theorem nablaIntegral_congr_on {f g : ℝ → E} (hfg : ∀ t ∈ T, f t = g t) (a b : ℝ) :
    T.nablaIntegral f a b = T.nablaIntegral g a b :=
  T.dual.deltaIntegral_congr_on (fun u hu ↦ hfg (-u) hu) _ _

theorem nablaIntegral_neg (a b : ℝ) :
    T.nablaIntegral (fun t ↦ -f t) a b = -T.nablaIntegral f a b :=
  T.dual.deltaIntegral_neg _ _ _

theorem nablaIntegral_const_smul (c : ℝ) (a b : ℝ) :
    T.nablaIntegral (fun t ↦ c • f t) a b = c • T.nablaIntegral f a b :=
  T.dual.deltaIntegral_const_smul c _ _ _

theorem nablaIntegral_const_mul {𝕂 : Type*} [RCLike 𝕂] (c : 𝕂) (f : ℝ → 𝕂) (a b : ℝ) :
    T.nablaIntegral (fun t ↦ c * f t) a b = c * T.nablaIntegral f a b :=
  T.dual.deltaIntegral_const_mul c _ _ _

/-- `∫_{ρ(t)}^t f(s) ∇s = ν(t) f(t)`. -/
theorem nablaIntegral_rho [CompleteSpace E] {t : ℝ} (ht : t ∈ T) :
    T.nablaIntegral f (T.ρ t) t = T.ν t • f t := by
  unfold nablaIntegral
  have := T.dual.deltaIntegral_sigma (fun u ↦ f (-u)) (t := -t) (by simpa using ht)
  rwa [sigma_neg_dual, mu_neg_dual, neg_neg] at this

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

theorem nablaIntegral_add (hf : T.IsLdContinuous f) (hg : T.IsLdContinuous g)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.nablaIntegral (fun t ↦ f t + g t) a b = T.nablaIntegral f a b + T.nablaIntegral g a b :=
  T.dual.deltaIntegral_add hf.dual hg.dual (by simpa using hb) (by simpa using ha)

theorem nablaIntegral_sub (hf : T.IsLdContinuous f) (hg : T.IsLdContinuous g)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.nablaIntegral (fun t ↦ f t - g t) a b = T.nablaIntegral f a b - T.nablaIntegral g a b :=
  T.dual.deltaIntegral_sub hf.dual hg.dual (by simpa using hb) (by simpa using ha)

/-- Additivity of the nabla integral over adjacent intervals. -/
theorem nablaIntegral_add_adjacent (hf : T.IsLdContinuous f)
    {a b c : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :
    T.nablaIntegral f a b + T.nablaIntegral f b c = T.nablaIntegral f a c := by
  unfold nablaIntegral
  rw [add_comm]
  exact T.dual.deltaIntegral_add_adjacent hf.dual (by simpa using hc) (by simpa using hb)
    (by simpa using ha)

/-- **Existence of antiderivatives**: for ld-continuous `f` and `t₀ ∈ T`,
`F(t) = ∫_{t₀}^t f(s) ∇s` satisfies `F^∇(t) = f(t)` for every `t ∈ T`. -/
theorem hasNablaDerivAt_nablaIntegral [CompleteSpace E] (hf : T.IsLdContinuous f)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    T.HasNablaDerivAt (fun s ↦ T.nablaIntegral f t₀ s) (f t) t := by
  have h := (T.dual.hasDeltaDerivAt_deltaIntegral hf.dual (t₀ := -t₀) (t := -t)
    (by simpa using ht₀) (by simpa using ht)).neg
  have := HasNablaDerivAt.of_dual (T := T) (f := fun s ↦ T.nablaIntegral f t₀ s)
    (h.congr (by simpa using ht) fun u _ ↦ by
      simp only [nablaIntegral, neg_neg]
      rw [T.dual.deltaIntegral_symm, neg_neg])
  simpa using this

/-- **Fundamental theorem of calculus**: if `F^∇ = f` on `T_κ` with `f` ld-continuous, then
`∫_a^b f(t) ∇t = F(b) - F(a)`. This is the chapter's definition of the nabla integral. -/
theorem nablaIntegral_eq_sub_of_hasNablaDerivAt [CompleteSpace E] {F : ℝ → E}
    (hf : T.IsLdContinuous f) (hF : ∀ t ∈ T.kappaNabla, T.HasNablaDerivAt F (f t) t)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.nablaIntegral f a b = F b - F a := by
  have h := T.dual.deltaIntegral_eq_sub_of_hasDeltaDerivAt (F := fun u ↦ F (-u))
    (f := fun u ↦ -f (-u)) hf.dual.neg (fun u hu ↦ by
      have := (hF (-u) ((T.mem_kappa_dual_iff).mp hu)).dual
      simpa using this) (a := -b) (b := -a) (by simpa using hb) (by simpa using ha)
  rw [T.dual.deltaIntegral_neg] at h
  simp only [neg_neg] at h
  unfold nablaIntegral
  rw [← neg_neg (T.dual.deltaIntegral _ _ _), h, neg_sub]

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
