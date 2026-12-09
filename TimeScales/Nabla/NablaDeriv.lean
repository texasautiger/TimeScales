/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.DeltaDeriv
public import TimeScales.Nabla.Dual

/-!
# The nabla derivative (Anderson–Bullock–Erbe–Peterson–Tran, §1)

We define the nabla derivative `f^∇(t)` exactly as in §1 of *Nabla dynamic equations on time
scales*: `f^∇(t)` is the number such that for every `ε > 0` there is a neighborhood `U` of `t`
with `|f(ρ(t)) - f(s) - f^∇(t)(ρ(t) - s)| ≤ ε|ρ(t) - s|` for `s ∈ U`.

The key structural fact is `TimeScale.hasNablaDerivAt_iff_dual`: `f` is nabla differentiable
at `t` on `T` with derivative `f'` iff `u ↦ f(-u)` is delta differentiable at `-t` on the dual
time scale `-T` with derivative `-f'`. All calculus rules (Theorems 2 and 3 of the chapter) are
transported from the corresponding delta results of the library through this equivalence.

## Main results

* `TimeScale.HasNablaDerivAt.continuousWithinAt`: Theorem 2(i).
* `TimeScale.hasNablaDerivAt_iff_of_isLeftScattered`: Theorem 2(ii).
* `TimeScale.hasNablaDerivAt_iff_hasDerivWithinAt`: Theorem 2(iii).
* `TimeScale.HasNablaDerivAt.apply_rho`: Theorem 2(iv), `f^ρ = f - ν f^∇`.
* `TimeScale.HasNablaDerivAt.add`, `.mul`, `.mul'`, `.inv`, `.div`: Theorem 3(i)–(iii).
* `TimeScale.eq_of_hasNablaDerivAt_zero`: a function with vanishing nabla derivative on `T_κ`
  is constant.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : TimeScale} {f g : ℝ → E} {f' g' : E} {t : ℝ}

/-- `f : ℝ → E` has nabla derivative `f'` at `t` on the time scale `T`
(Anderson et al., §1): for every `ε > 0`, eventually for `s ∈ T` near `t`,
`‖(f (ρ t) - f s) - (ρ t - s) • f'‖ ≤ ε * |ρ t - s|`. -/
def HasNablaDerivAt (T : TimeScale) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ s in 𝓝[(T : Set ℝ)] t,
    ‖(f (T.ρ t) - f s) - (T.ρ t - s) • f'‖ ≤ ε * |T.ρ t - s|

/-- `f` is nabla differentiable at `t`. -/
def NablaDifferentiableAt (T : TimeScale) (f : ℝ → E) (t : ℝ) : Prop :=
  ∃ f', T.HasNablaDerivAt f f' t

/-- The nabla derivative `f^∇(t)`, defined through the dual time scale as
`f^∇(t) = -(u ↦ f(-u))^Δ(-t)` on `-T` (it is `0` if `f` is not nabla differentiable at `t`).
By `TimeScale.HasNablaDerivAt.nablaDeriv_eq` it is *the* nabla derivative at every point of
`T_κ`. Defining it through the dual makes `nablaDeriv` and `deltaDeriv` correspond exactly,
which is used to transport the second order theory. -/
noncomputable def nablaDeriv (T : TimeScale) (f : ℝ → E) (t : ℝ) : E :=
  -T.dual.deltaDeriv (fun u ↦ f (-u)) (-t)

/-- **Duality**: nabla differentiability on `T` is delta differentiability on `-T`. -/
theorem hasNablaDerivAt_iff_dual :
    T.HasNablaDerivAt f f' t ↔ T.dual.HasDeltaDerivAt (fun u ↦ f (-u)) (-f') (-t) := by
  unfold HasNablaDerivAt HasDeltaDerivAt
  rw [← T.map_neg_nhdsWithin_dual t]
  simp only [eventually_map, sigma_neg_dual, neg_neg]
  refine forall₂_congr fun ε _ ↦ eventually_congr (Eventually.of_forall fun s ↦ ?_)
  have h1 : (-T.ρ t - -s) • -f' = (T.ρ t - s) • f' := by
    rw [smul_neg, ← neg_smul]; congr 1; ring
  have h2 : |-T.ρ t - -s| = |T.ρ t - s| := by
    rw [← abs_neg]; congr 1; ring
  rw [h1, h2]

theorem HasNablaDerivAt.dual (h : T.HasNablaDerivAt f f' t) :
    T.dual.HasDeltaDerivAt (fun u ↦ f (-u)) (-f') (-t) :=
  hasNablaDerivAt_iff_dual.mp h

theorem HasNablaDerivAt.of_dual {g' : E}
    (h : T.dual.HasDeltaDerivAt (fun u ↦ f (-u)) g' (-t)) :
    T.HasNablaDerivAt f (-g') t :=
  hasNablaDerivAt_iff_dual.mpr (by rwa [neg_neg])

/-- Delta differentiability on `-T` of a reflected function, phrased at an arbitrary point. -/
theorem hasDeltaDerivAt_dual_iff {u : ℝ} {g : ℝ → E} :
    T.dual.HasDeltaDerivAt g f' u ↔ T.HasNablaDerivAt (fun s ↦ g (-s)) (-f') (-u) := by
  rw [hasNablaDerivAt_iff_dual]
  simp only [neg_neg]

theorem HasNablaDerivAt.nablaDifferentiableAt (h : T.HasNablaDerivAt f f' t) :
    T.NablaDifferentiableAt f t :=
  ⟨f', h⟩

theorem HasNablaDerivAt.congr_of_eventuallyEq (h : T.HasNablaDerivAt f f' t)
    (heq : f =ᶠ[𝓝[(T : Set ℝ)] t] g) (hρ : f (T.ρ t) = g (T.ρ t)) :
    T.HasNablaDerivAt g f' t := by
  intro ε hε
  filter_upwards [h ε hε, heq] with s hs hfg
  rwa [← hρ, ← hfg]

theorem HasNablaDerivAt.congr (h : T.HasNablaDerivAt f f' t) (ht : t ∈ T)
    (heq : ∀ s ∈ T, f s = g s) : T.HasNablaDerivAt g f' t := by
  refine h.congr_of_eventuallyEq ?_ (heq (T.ρ t) (T.rho_mem ht))
  filter_upwards [self_mem_nhdsWithin] with s hs using heq s hs

/-- **Theorem 2(i)**: nabla differentiable functions are continuous. -/
theorem HasNablaDerivAt.continuousWithinAt (h : T.HasNablaDerivAt f f' t) (ht : t ∈ T) :
    ContinuousWithinAt f (T : Set ℝ) t := by
  have hc := h.dual.continuousWithinAt (by simpa using ht)
  have hneg : ContinuousWithinAt (Neg.neg : ℝ → ℝ) (T : Set ℝ) t :=
    continuous_neg.continuousWithinAt
  have := hc.comp (f := Neg.neg) hneg (fun s hs ↦ by simpa using hs)
  simpa [Function.comp_def] using this

/-- **Theorem 2(iv)**: `f(ρ(t)) = f(t) - ν(t) f^∇(t)`. -/
theorem HasNablaDerivAt.apply_rho (h : T.HasNablaDerivAt f f' t) (ht : t ∈ T) :
    f (T.ρ t) = f t - T.ν t • f' := by
  have := h.dual.apply_sigma (by simpa using ht)
  simp only [sigma_neg_dual, neg_neg, mu_neg_dual, smul_neg] at this
  rw [this, sub_eq_add_neg]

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

/-- **Theorem 2(iii)**: at a point with `ρ(t) = t`, the nabla derivative is the derivative of
`f` within `T`, i.e. the limit of `(f(t) - f(s)) / (t - s)` as `s → t` in `T`. -/
theorem hasNablaDerivAt_iff_hasDerivWithinAt (T : TimeScale) (hρ : T.ρ t = t) :
    T.HasNablaDerivAt f f' t ↔ HasDerivWithinAt f f' (T : Set ℝ) t := by
  have hσ : T.dual.σ (-t) = -t := by rw [sigma_neg_dual, hρ]
  rw [hasNablaDerivAt_iff_dual, T.dual.hasDeltaDerivAt_iff_hasDerivWithinAt hσ]
  constructor
  · intro h
    have h' : HasDerivWithinAt (fun u ↦ f (-u)) (-f') (T.dual : Set ℝ) (-(t)) := h
    have := h'.scomp t ((hasDerivAt_neg t).hasDerivWithinAt (s := (T : Set ℝ)))
      (fun s hs ↦ (T.mem_dual).mpr (by rw [neg_neg]; exact hs))
    simpa [Function.comp_def] using this
  · intro h
    have h' : HasDerivWithinAt f f' (T : Set ℝ) (- -t) := by rwa [neg_neg]
    have := h'.scomp (-t) ((hasDerivAt_neg (-t)).hasDerivWithinAt (s := (T.dual : Set ℝ)))
      (fun s hs ↦ hs)
    simpa [Function.comp_def] using this

/-- Uniqueness of the nabla derivative on `T_κ`. -/
theorem HasNablaDerivAt.unique (h1 : T.HasNablaDerivAt f f' t) (h2 : T.HasNablaDerivAt f g' t)
    (ht : t ∈ T.kappaNabla) : f' = g' :=
  neg_inj.mp (h1.dual.unique h2.dual ((T.neg_mem_kappa_dual_iff).mpr ht))

theorem NablaDifferentiableAt.dual (h : T.NablaDifferentiableAt f t) :
    T.dual.DeltaDifferentiableAt (fun u ↦ f (-u)) (-t) :=
  let ⟨_, h⟩ := h; ⟨_, h.dual⟩

theorem NablaDifferentiableAt.hasNablaDerivAt (h : T.NablaDifferentiableAt f t) :
    T.HasNablaDerivAt f (T.nablaDeriv f t) t :=
  HasNablaDerivAt.of_dual h.dual.hasDeltaDerivAt

theorem nablaDeriv_of_not_nablaDifferentiableAt (h : ¬T.NablaDifferentiableAt f t) :
    T.nablaDeriv f t = 0 := by
  have : ¬T.dual.DeltaDifferentiableAt (fun u ↦ f (-u)) (-t) := fun ⟨g, hg⟩ ↦
    h ⟨-g, HasNablaDerivAt.of_dual hg⟩
  simp [nablaDeriv, deltaDeriv, this]

theorem HasNablaDerivAt.nablaDeriv_eq (h : T.HasNablaDerivAt f f' t) (ht : t ∈ T.kappaNabla) :
    T.nablaDeriv f t = f' :=
  (h.nablaDifferentiableAt.hasNablaDerivAt).unique h ht

theorem hasNablaDerivAt_const (T : TimeScale) (c : E) (t : ℝ) :
    T.HasNablaDerivAt (fun _ ↦ c) 0 t := by
  have := HasNablaDerivAt.of_dual (T := T) (f := fun _ ↦ c) (T.dual.hasDeltaDerivAt_const c (-t))
  simpa using this

theorem hasNablaDerivAt_id (T : TimeScale) (t : ℝ) :
    T.HasNablaDerivAt (fun s : ℝ ↦ s) 1 t := by
  have h := (T.dual.hasDeltaDerivAt_id (-t)).neg
  have := HasNablaDerivAt.of_dual (T := T) (f := fun s : ℝ ↦ s) h
  simpa using this

/-- **Theorem 3(i)**: the sum rule. -/
theorem HasNablaDerivAt.add (hf : T.HasNablaDerivAt f f' t) (hg : T.HasNablaDerivAt g g' t) :
    T.HasNablaDerivAt (fun s ↦ f s + g s) (f' + g') t := by
  have := HasNablaDerivAt.of_dual (T := T) (f := fun s ↦ f s + g s)
    (hf.dual.add hg.dual)
  simpa [neg_add, add_comm] using this

theorem HasNablaDerivAt.neg (hf : T.HasNablaDerivAt f f' t) :
    T.HasNablaDerivAt (fun s ↦ -f s) (-f') t := by
  have := HasNablaDerivAt.of_dual (T := T) (f := fun s ↦ -f s) hf.dual.neg
  simpa using this

theorem HasNablaDerivAt.sub (hf : T.HasNablaDerivAt f f' t) (hg : T.HasNablaDerivAt g g' t) :
    T.HasNablaDerivAt (fun s ↦ f s - g s) (f' - g') t := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem HasNablaDerivAt.const_smul (c : ℝ) (hf : T.HasNablaDerivAt f f' t) :
    T.HasNablaDerivAt (fun s ↦ c • f s) (c • f') t := by
  have := HasNablaDerivAt.of_dual (T := T) (f := fun s ↦ c • f s)
    (hf.dual.const_smul c)
  simpa using this

/-- A function with zero nabla derivative on `T_κ` is constant on `T`. -/
theorem eq_of_hasNablaDerivAt_zero (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (h : ∀ t ∈ T.kappaNabla, T.HasNablaDerivAt f 0 t) : f a = f b := by
  have := T.dual.eq_of_hasDeltaDerivAt_zero (f := fun u ↦ f (-u)) (a := -a) (b := -b)
    (by simpa using ha) (by simpa using hb) (fun u hu ↦ by
      have := (h (-u) ((T.mem_kappa_dual_iff).mp hu)).dual
      simpa using this)
  simpa using this

/-- Two functions with the same nabla derivative on `T_κ` differ by a constant. -/
theorem sub_eq_of_hasNablaDerivAt_eq (T : TimeScale) {f' : ℝ → E} {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hf : ∀ t ∈ T.kappaNabla, T.HasNablaDerivAt f (f' t) t)
    (hg : ∀ t ∈ T.kappaNabla, T.HasNablaDerivAt g (f' t) t) :
    f a - g a = f b - g b :=
  T.eq_of_hasNablaDerivAt_zero (f := fun s ↦ f s - g s) ha hb fun t ht ↦ by
    simpa using (hf t ht).sub (hg t ht)

end NormedSpace

section NormedField

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
variable {T : TimeScale} {f g : ℝ → 𝕂} {f' g' : 𝕂} {t : ℝ}

theorem HasNablaDerivAt.const_mul (c : 𝕂) (hf : T.HasNablaDerivAt f f' t) :
    T.HasNablaDerivAt (fun s ↦ c * f s) (c * f') t := by
  have := HasNablaDerivAt.of_dual (T := T) (f := fun s ↦ c * f s)
    (hf.dual.const_mul c)
  simpa using this

/-- **Theorem 3(ii)**: the product rule `(fg)^∇ = f^∇ g + f^ρ g^∇`. -/
theorem HasNablaDerivAt.mul (hf : T.HasNablaDerivAt f f' t) (hg : T.HasNablaDerivAt g g' t)
    (ht : t ∈ T) :
    T.HasNablaDerivAt (fun s ↦ f s * g s) (f' * g t + f (T.ρ t) * g') t := by
  have := HasNablaDerivAt.of_dual (T := T) (f := fun s ↦ f s * g s)
    (hf.dual.mul hg.dual (by simpa using ht))
  simp only [neg_neg, sigma_neg_dual] at this
  convert this using 1
  ring

/-- **Theorem 3(ii)**: the product rule `(fg)^∇ = f g^∇ + f^∇ g^ρ`. -/
theorem HasNablaDerivAt.mul' (hf : T.HasNablaDerivAt f f' t) (hg : T.HasNablaDerivAt g g' t)
    (ht : t ∈ T) :
    T.HasNablaDerivAt (fun s ↦ f s * g s) (f t * g' + f' * g (T.ρ t)) t := by
  have := HasNablaDerivAt.of_dual (T := T) (f := fun s ↦ f s * g s)
    (hf.dual.mul' hg.dual (by simpa using ht))
  simp only [neg_neg, sigma_neg_dual] at this
  convert this using 1
  ring

/-- The reciprocal rule `(1/f)^∇ = -f^∇ / (f f^ρ)`. -/
theorem HasNablaDerivAt.inv (hf : T.HasNablaDerivAt f f' t) (ht : t ∈ T)
    (hft : f t ≠ 0) (hfρ : f (T.ρ t) ≠ 0) :
    T.HasNablaDerivAt (fun s ↦ (f s)⁻¹) (-(f' / (f t * f (T.ρ t)))) t := by
  have := HasNablaDerivAt.of_dual (T := T) (f := fun s ↦ (f s)⁻¹)
    (hf.dual.inv (by simpa using ht) (by simpa using hft)
    (by simpa [sigma_neg_dual] using hfρ))
  simp only [neg_neg, sigma_neg_dual] at this
  convert this using 1
  ring

/-- **Theorem 3(iii)**: the quotient rule `(f/g)^∇ = (f^∇ g - f g^∇) / (g g^ρ)`. -/
theorem HasNablaDerivAt.div (hf : T.HasNablaDerivAt f f' t) (hg : T.HasNablaDerivAt g g' t)
    (ht : t ∈ T) (hgt : g t ≠ 0) (hgρ : g (T.ρ t) ≠ 0) :
    T.HasNablaDerivAt (fun s ↦ f s / g s) ((f' * g t - f t * g') / (g t * g (T.ρ t))) t := by
  have := HasNablaDerivAt.of_dual (T := T) (f := fun s ↦ f s / g s)
    (hf.dual.div hg.dual (by simpa using ht) (by simpa using hgt)
    (by simpa [sigma_neg_dual] using hgρ))
  simp only [neg_neg, sigma_neg_dual] at this
  convert this using 1
  ring

end NormedField

end TimeScale
