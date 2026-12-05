/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import TimeScales.Induction

/-!
# Delta Differentiation on Time Scales

This file formalizes Section 1.2 (and the Mean Value / Constant Function consequences in
Section 1.4) of Martin Bohner and Allan Peterson, *Dynamic Equations on Time Scales:
An Introduction with Applications* (Birkhäuser, 2001).

## Main definitions

* `TimeScale.HasDeltaDerivAt T f f' t`: `f` has `Δ`-derivative `f'` at `t` with respect to
  time scale `T` (Definition 1.10), for `f : ℝ → E` into any real normed space `E`.
* `TimeScale.DeltaDifferentiableAt T f t`: `f` is `Δ`-differentiable at `t`.
* `TimeScale.deltaDeriv T f t`: the `Δ`-derivative `f^Δ(t)` of `f` at `t` (junk value `0` if not
  `Δ`-differentiable).

## Main results

* `TimeScale.hasDeltaDerivAt_iff_hasDerivWithinAt`: when `σ(t) = t`, `HasDeltaDerivAt` coincides
  with Mathlib's `HasDerivWithinAt`.
* `TimeScale.hasDeltaDerivAt_iff_of_isRightScattered` (Theorem 1.16(ii)): at a right-scattered
  point `t`, `HasDeltaDerivAt T f f' t` holds iff `f` is continuous within `T` at `t` and
  `f' = (μ t)⁻¹ • (f (σ t) - f t)`.
* `TimeScale.HasDeltaDerivAt.continuousWithinAt` (Theorem 1.16(i)): `Δ`-differentiability implies
  continuity within `T`.
* `TimeScale.HasDeltaDerivAt.apply_sigma` (Theorem 1.16(iv)): `f (σ t) = f t + μ(t) • f'`.
* `TimeScale.HasDeltaDerivAt.unique`: uniqueness of the `Δ`-derivative on `T^κ`.
* `TimeScale.HasDeltaDerivAt.add`, `.sub`, `.neg`, `.const_smul`, `.mul`, `.mul'`, `.inv`, `.div`
  (Theorem 1.20): linearity, both symmetric product rules, and quotient rule.
* `TimeScale.norm_sub_le_of_hasDeltaDerivAt`: Mean Value Inequality on `[a, b] ∩ T`.
* `TimeScale.eq_of_hasDeltaDerivAt_zero`: a function with zero `Δ`-derivative on `T^κ` is constant
  on `T`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : TimeScale} {f g : ℝ → E} {f' g' : E} {t : ℝ}

/-- `f : ℝ → E` has `Δ`-derivative `f'` at `t` on a time scale `T`
(Bohner & Peterson, Definition 1.10): for every `ε > 0`, eventually for `s ∈ T` near `t`,
`‖(f (σ t) - f s) - (σ t - s) • f'‖ ≤ ε * |σ t - s|`. -/
def HasDeltaDerivAt (T : TimeScale) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ s in 𝓝[(T : Set ℝ)] t,
    ‖(f (T.σ t) - f s) - (T.σ t - s) • f'‖ ≤ ε * |T.σ t - s|

/-- `f : ℝ → E` is `Δ`-differentiable at `t` on `T`. -/
def DeltaDifferentiableAt (T : TimeScale) (f : ℝ → E) (t : ℝ) : Prop :=
  ∃ f', T.HasDeltaDerivAt f f' t

/-- `f : ℝ → E` is `Δ`-differentiable on a set `s`. -/
def DeltaDifferentiableOn (T : TimeScale) (f : ℝ → E) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, T.DeltaDifferentiableAt f t

/-- The `Δ`-derivative `f^Δ(t)` of `f` at `t` (returns `0` if `f` is not `Δ`-differentiable). -/
noncomputable def deltaDeriv (T : TimeScale) (f : ℝ → E) (t : ℝ) : E :=
  open scoped Classical in
  if h : T.DeltaDifferentiableAt f t then h.choose else 0

theorem HasDeltaDerivAt.deltaDifferentiableAt (h : T.HasDeltaDerivAt f f' t) :
    T.DeltaDifferentiableAt f t :=
  ⟨f', h⟩

theorem HasDeltaDerivAt.congr_of_eventuallyEq (h : T.HasDeltaDerivAt f f' t)
    (heq : f =ᶠ[𝓝[(T : Set ℝ)] t] g) (hσ : f (T.σ t) = g (T.σ t)) :
    T.HasDeltaDerivAt g f' t := by
  intro ε hε
  filter_upwards [h ε hε, heq] with s hs hfg
  rwa [← hσ, ← hfg]

theorem HasDeltaDerivAt.congr (h : T.HasDeltaDerivAt f f' t) (ht : t ∈ T)
    (heq : ∀ s ∈ T, f s = g s) : T.HasDeltaDerivAt g f' t := by
  refine h.congr_of_eventuallyEq ?_ (heq (T.σ t) (T.sigma_mem ht))
  filter_upwards [self_mem_nhdsWithin] with s hs using heq s hs

/-! ### Characterization at dense vs. right-scattered points (Theorem 1.16) -/

/-- When `σ(t) = t` (in particular at every right-dense point and every left-dense maximum),
`T.HasDeltaDerivAt f f' t` is equivalent to Mathlib's `HasDerivWithinAt f f' T t`
(Theorem 1.16(iii)). -/
theorem hasDeltaDerivAt_iff_hasDerivWithinAt (T : TimeScale) (hσ : T.σ t = t) :
    T.HasDeltaDerivAt f f' t ↔ HasDerivWithinAt f f' (T : Set ℝ) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  unfold HasDeltaDerivAt
  refine forall_congr' fun ε ↦ forall_congr' fun _ ↦ ?_
  refine eventually_congr (Eventually.of_forall fun s ↦ ?_)
  rw [hσ]
  have h1 : (f t - f s) - (t - s) • f' = -((f s - f t) - (s - t) • f') := by
    rw [← neg_sub s t, neg_smul]
    abel
  have h2 : |t - s| = ‖s - t‖ := by
    rw [Real.norm_eq_abs, abs_sub_comm]
  rw [h1, norm_neg, h2]

/-- **Theorem 1.16(iv)**: If `f` has `Δ`-derivative `f'` at `t ∈ T`, then
`f (σ t) = f t + μ(t) • f'`. -/
theorem HasDeltaDerivAt.apply_sigma (h : T.HasDeltaDerivAt f f' t) (ht : t ∈ T) :
    f (T.σ t) = f t + T.μ t • f' := by
  have hnorm : ‖(f (T.σ t) - f t) - T.μ t • f'‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    by_cases hμ : T.μ t = 0
    · have hσ : T.σ t = t := (T.mu_eq_zero_iff t).mp hμ
      simp [hσ, hμ, hε.le]
    · have hμpos : 0 < T.μ t := lt_of_le_of_ne (T.mu_nonneg t) (Ne.symm hμ)
      have hev := h (ε / T.μ t) (div_pos hε hμpos)
      have hself := hev.self_of_nhdsWithin ht
      rw [show T.σ t - t = T.μ t from rfl, abs_of_pos hμpos, div_mul_cancel₀ _ hμ] at hself
      exact hself
  have hsub : (f (T.σ t) - f t) - T.μ t • f' = 0 := norm_eq_zero.mp hnorm
  exact eq_add_of_sub_eq' (sub_eq_zero.mp hsub)

/-- If `t` is right-scattered and `f` has `Δ`-derivative `f'` at `t`, then
`f' = (μ t)⁻¹ • (f (σ t) - f t)`. -/
theorem HasDeltaDerivAt.eq_inv_mu_smul_sub (h : T.HasDeltaDerivAt f f' t)
    (hrs : T.IsRightScattered t) :
    f' = (T.μ t)⁻¹ • (f (T.σ t) - f t) := by
  have hσ := h.apply_sigma hrs.mem
  have hμne : T.μ t ≠ 0 := ne_of_gt hrs.mu_pos
  rw [hσ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμne, one_smul]

/-- **Theorem 1.16(i)**: If `f` is `Δ`-differentiable at `t ∈ T`, then `f` is continuous
within `T` at `t`. -/
theorem HasDeltaDerivAt.continuousWithinAt (h : T.HasDeltaDerivAt f f' t) (ht : t ∈ T) :
    ContinuousWithinAt f (T : Set ℝ) t := by
  rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
  · exact ((T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ).mp h).continuousWithinAt
  · rw [Metric.continuousWithinAt_iff]
    intro η hη
    have hμpos : 0 < T.μ t := hrs.mu_pos
    let ε : ℝ := η / (4 * T.μ t)
    have hε : 0 < ε := div_pos hη (by positivity)
    have hev := h ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ₁, hδ₁, hball⟩ := hev
    let δ₂ : ℝ := η / (2 * (‖f'‖ + 1))
    have hδ₂ : 0 < δ₂ := div_pos hη (by positivity)
    refine ⟨min (min δ₁ δ₂) (T.μ t), lt_min (lt_min hδ₁ hδ₂) hμpos, fun s hsT hsdist ↦ ?_⟩
    have hs1 : dist s t < δ₁ := lt_of_lt_of_le hsdist ((min_le_left _ _).trans (min_le_left _ _))
    have hs2 : dist s t < δ₂ := lt_of_lt_of_le hsdist ((min_le_left _ _).trans (min_le_right _ _))
    have hs3 : dist s t < T.μ t := lt_of_lt_of_le hsdist (min_le_right _ _)
    have hbd := hball hs1 hsT
    have hσeq : f (T.σ t) - f t = T.μ t • f' := sub_eq_of_eq_add' (h.apply_sigma ht)
    have hdecomp : f s - f t =
        (s - t) • f' - ((f (T.σ t) - f s) - (T.σ t - s) • f') := by
      have h1 : (T.σ t - s) • f' = (T.σ t - t) • f' - (s - t) • f' := by
        rw [← sub_smul]
        congr 1
        ring
      rw [h1, show T.σ t - t = T.μ t from rfl, ← hσeq]
      abel
    have hσdist : |T.σ t - s| ≤ 2 * T.μ t := by
      rw [Real.dist_eq] at hs3
      have hsub : T.σ t - s = T.μ t - (s - t) := by unfold TimeScale.μ; ring
      rw [hsub]
      calc |T.μ t - (s - t)| ≤ |T.μ t| + |s - t| := abs_sub _ _
        _ = T.μ t + |s - t| := by rw [abs_of_pos hμpos]
        _ ≤ 2 * T.μ t := by linarith
    have hterm1 : ‖(s - t) • f'‖ < η / 2 := by
      rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
      calc dist s t * ‖f'‖ ≤ dist s t * (‖f'‖ + 1) := by
            gcongr; linarith
        _ < δ₂ * (‖f'‖ + 1) := by gcongr
        _ = η / 2 := by
            dsimp only [δ₂]
            field_simp
    have hterm2 : ‖(f (T.σ t) - f s) - (T.σ t - s) • f'‖ ≤ η / 2 := by
      calc ‖(f (T.σ t) - f s) - (T.σ t - s) • f'‖
          ≤ ε * |T.σ t - s| := hbd
        _ ≤ ε * (2 * T.μ t) := by gcongr
        _ = η / 2 := by
            dsimp only [ε]
            field_simp
            ring
    rw [dist_eq_norm, hdecomp]
    calc ‖(s - t) • f' - ((f (T.σ t) - f s) - (T.σ t - s) • f')‖
        ≤ ‖(s - t) • f'‖ + ‖(f (T.σ t) - f s) - (T.σ t - s) • f'‖ := norm_sub_le _ _
      _ < η / 2 + η / 2 := add_lt_add_of_lt_of_le hterm1 hterm2
      _ = η := add_halves η

/-- **Theorem 1.16(ii)**: At a right-scattered point `t`, `f` has `Δ`-derivative `f'` at `t` iff
`f` is continuous within `T` at `t` and `f' = (μ t)⁻¹ • (f (σ t) - f t)`. -/
theorem hasDeltaDerivAt_iff_of_isRightScattered (T : TimeScale) (hrs : T.IsRightScattered t) :
    T.HasDeltaDerivAt f f' t ↔
      ContinuousWithinAt f (T : Set ℝ) t ∧ f' = (T.μ t)⁻¹ • (f (T.σ t) - f t) := by
  constructor
  · intro h
    exact ⟨h.continuousWithinAt hrs.mem, h.eq_inv_mu_smul_sub hrs⟩
  · rintro ⟨hcont, rfl⟩
    intro ε hε
    have hμpos : 0 < T.μ t := hrs.mu_pos
    have hμne : T.μ t ≠ 0 := ne_of_gt hμpos
    set c : E := (T.μ t)⁻¹ • (f (T.σ t) - f t)
    have hμc : T.μ t • c = f (T.σ t) - f t := by
      dsimp only [c]
      rw [smul_smul, mul_inv_cancel₀ hμne, one_smul]
    let η : ℝ := ε * T.μ t / 4
    have hη : 0 < η := by positivity
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ₁, hδ₁, hball⟩ := hcont η hη
    let δ₂ : ℝ := η / (‖c‖ + 1)
    have hδ₂ : 0 < δ₂ := div_pos hη (by positivity)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min (min δ₁ δ₂) (T.μ t / 2), lt_min (lt_min hδ₁ hδ₂) (half_pos hμpos),
      fun s hsdist hsT ↦ ?_⟩
    have hs1 : dist s t < δ₁ := lt_of_lt_of_le hsdist ((min_le_left _ _).trans (min_le_left _ _))
    have hs2 : dist s t < δ₂ := lt_of_lt_of_le hsdist ((min_le_left _ _).trans (min_le_right _ _))
    have hs3 : dist s t < T.μ t / 2 := lt_of_lt_of_le hsdist (min_le_right _ _)
    have hft : ‖f t - f s‖ < η := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact hball hsT hs1
    have hst : ‖(s - t) • c‖ < η := by
      rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
      calc dist s t * ‖c‖ ≤ dist s t * (‖c‖ + 1) := by gcongr; linarith
        _ < δ₂ * (‖c‖ + 1) := by gcongr
        _ = η := div_mul_cancel₀ _ (by positivity)
    have hdecomp : (f (T.σ t) - f s) - (T.σ t - s) • c = (f t - f s) + (s - t) • c := by
      have h1 : (T.σ t - s) • c = T.μ t • c - (s - t) • c := by
        rw [← sub_smul]
        congr 1
        unfold TimeScale.μ
        ring
      rw [h1, hμc]
      abel
    have hlow : T.μ t / 2 ≤ |T.σ t - s| := by
      rw [Real.dist_eq] at hs3
      have hsub : T.σ t - s = T.μ t - (s - t) := by unfold TimeScale.μ; ring
      have hpos : T.μ t / 2 ≤ T.σ t - s := by
        rw [hsub]
        have := (abs_lt.mp hs3).2
        linarith
      exact hpos.trans (le_abs_self _)
    rw [hdecomp]
    calc ‖(f t - f s) + (s - t) • c‖
        ≤ ‖f t - f s‖ + ‖(s - t) • c‖ := norm_add_le _ _
      _ ≤ η + η := add_le_add hft.le hst.le
      _ = ε * (T.μ t / 2) := by dsimp only [η]; ring
      _ ≤ ε * |T.σ t - s| := by gcongr

/-- **Uniqueness of the `Δ`-derivative on `T^κ`**. -/
theorem HasDeltaDerivAt.unique (h1 : T.HasDeltaDerivAt f f' t)
    (h2 : T.HasDeltaDerivAt f g' t) (ht : t ∈ T.kappa) : f' = g' := by
  rcases T.sigma_eq_self_or_isRightScattered ht.1 with hσ | hrs
  · -- `σ(t) = t` and `t ∈ T^κ`, so `t` is an accumulation point of `T`.
    have hacc : AccPt t (𝓟 (T : Set ℝ)) := T.accPt_of_mem_kappa_of_sigma_eq ht hσ
    have hnorm : ‖f' - g'‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hev1 := h1 (ε / 2) (half_pos hε)
      have hev2 := h2 (ε / 2) (half_pos hε)
      have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t,
          ‖(t - s) • (f' - g')‖ ≤ ε * |t - s| := by
        filter_upwards [hev1, hev2] with s hs1 hs2
        rw [hσ] at hs1 hs2
        have hid : (t - s) • (f' - g') =
            ((f t - f s) - (t - s) • g') - ((f t - f s) - (t - s) • f') := by
          rw [smul_sub]; abel
        rw [hid]
        calc ‖((f t - f s) - (t - s) • g') - ((f t - f s) - (t - s) • f')‖
            ≤ ‖(f t - f s) - (t - s) • g'‖ + ‖(f t - f s) - (t - s) • f'‖ := norm_sub_le _ _
          _ ≤ (ε / 2) * |t - s| + (ε / 2) * |t - s| := add_le_add hs2 hs1
          _ = ε * |t - s| := by ring
      rw [eventually_nhdsWithin_iff] at hev
      rw [accPt_iff_nhds] at hacc
      obtain ⟨s, ⟨hsU, hsT⟩, hsne⟩ := hacc _ hev
      have hineq := hsU hsT
      rw [norm_smul, Real.norm_eq_abs] at hineq
      have hpos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hsne.symm)
      exact le_of_mul_le_mul_left (by linarith) hpos
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rw [h1.eq_inv_mu_smul_sub hrs, h2.eq_inv_mu_smul_sub hrs]

theorem HasDeltaDerivAt.deltaDeriv_eq (h : T.HasDeltaDerivAt f f' t) (ht : t ∈ T.kappa) :
    T.deltaDeriv f t = f' := by
  have hd : T.DeltaDifferentiableAt f t := h.deltaDifferentiableAt
  simp only [deltaDeriv, hd, ↓reduceDIte]
  exact hd.choose_spec.unique h ht

theorem DeltaDifferentiableAt.hasDeltaDerivAt (h : T.DeltaDifferentiableAt f t) :
    T.HasDeltaDerivAt f (T.deltaDeriv f t) t := by
  simp only [deltaDeriv, h, ↓reduceDIte]
  exact h.choose_spec

/-! ### Elementary differentiation rules (Theorem 1.20, linear part) -/

theorem hasDeltaDerivAt_const (T : TimeScale) (c : E) (t : ℝ) :
    T.HasDeltaDerivAt (fun _ ↦ c) 0 t := by
  intro ε hε
  refine Eventually.of_forall fun s ↦ ?_
  simp only [sub_self, smul_zero, norm_zero]
  positivity

theorem hasDeltaDerivAt_id (T : TimeScale) (t : ℝ) :
    T.HasDeltaDerivAt (fun s : ℝ ↦ s) 1 t := by
  intro ε hε
  refine Eventually.of_forall fun s ↦ ?_
  simp only [smul_eq_mul, mul_one, sub_self, norm_zero]
  positivity

theorem HasDeltaDerivAt.add (hf : T.HasDeltaDerivAt f f' t)
    (hg : T.HasDeltaDerivAt g g' t) :
    T.HasDeltaDerivAt (fun s ↦ f s + g s) (f' + g') t := by
  intro ε hε
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε)] with s hfs hgs
  have hid : ((f (T.σ t) + g (T.σ t)) - (f s + g s)) - (T.σ t - s) • (f' + g') =
      ((f (T.σ t) - f s) - (T.σ t - s) • f') + ((g (T.σ t) - g s) - (T.σ t - s) • g') := by
    rw [smul_add]; abel
  rw [hid]
  calc ‖((f (T.σ t) - f s) - (T.σ t - s) • f') + ((g (T.σ t) - g s) - (T.σ t - s) • g')‖
      ≤ ‖(f (T.σ t) - f s) - (T.σ t - s) • f'‖ + ‖(g (T.σ t) - g s) - (T.σ t - s) • g'‖ :=
        norm_add_le _ _
    _ ≤ (ε / 2) * |T.σ t - s| + (ε / 2) * |T.σ t - s| := add_le_add hfs hgs
    _ = ε * |T.σ t - s| := by ring

theorem HasDeltaDerivAt.neg (hf : T.HasDeltaDerivAt f f' t) :
    T.HasDeltaDerivAt (fun s ↦ -f s) (-f') t := by
  intro ε hε
  filter_upwards [hf ε hε] with s hfs
  have hid : (-f (T.σ t) - -f s) - (T.σ t - s) • (-f') =
      -((f (T.σ t) - f s) - (T.σ t - s) • f') := by
    rw [smul_neg]; abel
  rw [hid, norm_neg]
  exact hfs

theorem HasDeltaDerivAt.sub (hf : T.HasDeltaDerivAt f f' t)
    (hg : T.HasDeltaDerivAt g g' t) :
    T.HasDeltaDerivAt (fun s ↦ f s - g s) (f' - g') t := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem HasDeltaDerivAt.const_smul (c : ℝ) (hf : T.HasDeltaDerivAt f f' t) :
    T.HasDeltaDerivAt (fun s ↦ c • f s) (c • f') t := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    simpa only [zero_smul] using T.hasDeltaDerivAt_const (0 : E) t ε hε
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    filter_upwards [hf (ε / |c|) (div_pos hε hcpos)] with s hfs
    have hid : (c • f (T.σ t) - c • f s) - (T.σ t - s) • (c • f') =
        c • ((f (T.σ t) - f s) - (T.σ t - s) • f') := by
      rw [smul_sub, smul_sub, smul_comm]
    rw [hid, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖(f (T.σ t) - f s) - (T.σ t - s) • f'‖
        ≤ |c| * (ε / |c| * |T.σ t - s|) := by gcongr
      _ = ε * |T.σ t - s| := by field_simp

/-! ### Continuity on `T`, Mean Value Inequality, and Constant Function Theorem -/

/-- If `f` is `Δ`-differentiable at every point of `T^κ`, then `f` is continuous on `T`
(every point of `T \ T^κ` is an isolated maximum, where `ContinuousWithinAt` holds trivially). -/
theorem continuousOn_of_hasDeltaDerivAt (T : TimeScale) {f' : ℝ → E}
    (hf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t) :
    ContinuousOn f (T : Set ℝ) := by
  intro t ht
  by_cases htk : t ∈ T.kappa
  · exact (hf t htk).continuousWithinAt ht
  · rw [T.mem_kappa_iff] at htk
    push Not at htk
    obtain ⟨hmax, hnot_ld⟩ := htk ht
    have hnot_rd : ¬T.IsRightDense t := fun hrd ↦ by
      obtain ⟨s, hsT, hts⟩ := hrd.exists_gt
      exact not_lt_of_ge (hmax.2 hsT) hts
    have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, s = t := by
      filter_upwards [T.eventually_le_of_not_isRightDense ht hnot_rd,
        T.eventually_ge_of_not_isLeftDense ht hnot_ld] with s hle hge
      exact le_antisymm hle hge
    exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by rw [hs])

/-- **Mean Value Inequality on time scales** (Bohner & Peterson, Corollary 1.68, the
everywhere-`Δ`-differentiable special case of Theorem 1.67):
if `f` is `Δ`-differentiable on `[a, b) ∩ T` with `‖f^Δ(t)‖ ≤ M` there and continuous within `T`
at `b` whenever `b` is left-dense, then `‖f b - f a‖ ≤ M * (b - a)`. -/
theorem norm_sub_le_of_hasDeltaDerivAt (T : TimeScale) {a b M : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b)
    (hderiv : ∀ t ∈ T, a ≤ t → t < b → ∃ f', T.HasDeltaDerivAt f f' t ∧ ‖f'‖ ≤ M)
    (hcont_b : T.IsLeftDense b → ContinuousWithinAt f (T : Set ℝ) b) :
    ‖f b - f a‖ ≤ M * (b - a) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε' : ∀ t ∈ T, a ≤ t → t ≤ b → ‖f t - f a‖ ≤ (M + ε / (b - a + 1)) * (t - a) := by
    let K : ℝ := M + ε / (b - a + 1)
    have hKgt : M < K := by
      dsimp only [K]
      have : 0 < ε / (b - a + 1) := div_pos hε (by linarith)
      linarith
    refine T.induction_Icc ha (by simp) ?_ ?_ ?_
    · -- Right-scattered step
      intro t ht hat htb hrs hSt
      obtain ⟨f', hf', hf'M⟩ := hderiv t ht hat htb
      have hσ := hf'.apply_sigma ht
      have hμ : 0 ≤ T.μ t := T.mu_nonneg t
      calc ‖f (T.σ t) - f a‖
          = ‖(f t - f a) + T.μ t • f'‖ := by rw [hσ]; abel_nf
        _ ≤ ‖f t - f a‖ + ‖T.μ t • f'‖ := norm_add_le _ _
        _ ≤ K * (t - a) + T.μ t * M := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]
            exact add_le_add hSt (mul_le_mul_of_nonneg_left hf'M hμ)
        _ ≤ K * (t - a) + K * T.μ t := by
            have : T.μ t * M ≤ K * T.μ t := by
              rw [mul_comm K]; exact mul_le_mul_of_nonneg_left hKgt.le hμ
            linarith
        _ = K * (T.σ t - a) := by unfold TimeScale.μ; ring
    · -- Right-dense step
      intro t ht hat htb hrd hSt
      obtain ⟨f', hf', hf'M⟩ := hderiv t ht hat htb
      have hδpos : 0 < K - M := sub_pos.mpr hKgt
      have hev := hf' (K - M) hδpos
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      refine ⟨δ, hδ, fun s hsT hts hsδ _ ↦ ?_⟩
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
        linarith
      have hbd := hball hdist hsT
      rw [hrd.sigma_eq] at hbd
      have hfs : ‖f s - f t‖ ≤ K * (s - t) := by
        have hid : f s - f t = (s - t) • f' - ((f t - f s) - (t - s) • f') := by
          rw [← neg_sub s t, neg_smul]; abel
        rw [hid]
        calc ‖(s - t) • f' - ((f t - f s) - (t - s) • f')‖
            ≤ ‖(s - t) • f'‖ + ‖(f t - f s) - (t - s) • f'‖ := norm_sub_le _ _
          _ ≤ (s - t) * M + (K - M) * (s - t) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hts)]
              rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hts)] at hbd
              exact add_le_add (mul_le_mul_of_nonneg_left hf'M (sub_pos.mpr hts).le) hbd
          _ = K * (s - t) := by ring
      calc ‖f s - f a‖ = ‖(f s - f t) + (f t - f a)‖ := by abel_nf
        _ ≤ ‖f s - f t‖ + ‖f t - f a‖ := norm_add_le _ _
        _ ≤ K * (s - t) + K * (t - a) := add_le_add hfs hSt
        _ = K * (s - a) := by ring
    · -- Left-dense step
      intro t ht hat htb hld hprev
      have hcont : ContinuousWithinAt f (T : Set ℝ) t := by
        rcases eq_or_lt_of_le htb with rfl | hlt
        · exact hcont_b hld
        · obtain ⟨f', hf', _⟩ := hderiv t ht hat.le hlt
          exact hf'.continuousWithinAt ht
      have : (𝓝[(T : Set ℝ) ∩ Iio t] t).NeBot :=
        (T.isLeftDense_iff_nhdsWithin_Iio_neBot ht).mp hld
      have hlim_lhs : Tendsto (fun s ↦ ‖f s - f a‖) (𝓝[(T : Set ℝ) ∩ Iio t] t)
          (𝓝 ‖f t - f a‖) := by
        have h1 : Tendsto f (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 (f t)) :=
          hcont.tendsto.mono_left (nhdsWithin_mono t inter_subset_left)
        exact (h1.sub tendsto_const_nhds).norm
      have hlim_rhs : Tendsto (fun s ↦ K * (s - a)) (𝓝[(T : Set ℝ) ∩ Iio t] t)
          (𝓝 (K * (t - a))) :=
        tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds
          ((continuous_id.tendsto t).sub_const a))
      have hev : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Iio t] t, ‖f s - f a‖ ≤ K * (s - a) := by
        have hIoi : Ioi a ∈ 𝓝 t := Ioi_mem_nhds hat
        have h1 : ∀ᶠ s in 𝓝[(T : Set ℝ) ∩ Iio t] t, a < s :=
          nhdsWithin_le_nhds hIoi
        filter_upwards [h1, self_mem_nhdsWithin] with s hgt ⟨hsT, hslt⟩
        exact hprev s hsT hgt.le hslt
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
  have hfinal := hε' b hb hab le_rfl
  calc ‖f b - f a‖ ≤ (M + ε / (b - a + 1)) * (b - a) := hfinal
    _ = M * (b - a) + ε * ((b - a) / (b - a + 1)) := by ring
    _ ≤ M * (b - a) + ε * 1 := by
        gcongr
        exact (div_le_one (by linarith)).mpr (by linarith)
    _ = M * (b - a) + ε := by ring

/-- **Constant Function Theorem on time scales**: if `f` has zero `Δ`-derivative at every point
of `T^κ`, then `f` is constant on `T`. -/
theorem eq_of_hasDeltaDerivAt_zero (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (h : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f 0 t) : f a = f b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hab)).symm
  have hnorm : ‖f b - f a‖ ≤ 0 * (b - a) := by
    refine T.norm_sub_le_of_hasDeltaDerivAt ha hb hab ?_ ?_
    · intro t ht _ htb
      exact ⟨0, h t (T.mem_kappa_of_lt ht hb htb), by simp⟩
    · intro hld
      exact (h b (T.mem_kappa_of_isLeftDense hld)).continuousWithinAt hb
  rw [zero_mul] at hnorm
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))).symm

/-- Two functions with identical `Δ`-derivatives on `T^κ` differ by a constant on `T`. -/
theorem sub_eq_of_hasDeltaDerivAt_eq (T : TimeScale) {f' : ℝ → E} {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (f' t) t) :
    f a - g a = f b - g b := by
  refine T.eq_of_hasDeltaDerivAt_zero (f := fun s ↦ f s - g s) ha hb fun t ht ↦ ?_
  simpa only [sub_self] using (hf t ht).sub (hg t ht)

end NormedSpace

/-! ### Multiplicative rules (Theorem 1.20) for normed fields over `ℝ` (including `ℝ` and `ℂ`) -/

section NormedField

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
variable {T : TimeScale} {f g : ℝ → 𝕂} {f' g' : 𝕂} {t : ℝ}

/-- Scalar multiplication by `c : 𝕂` preserves `HasDeltaDerivAt`. -/
theorem HasDeltaDerivAt.const_mul (c : 𝕂) (hf : T.HasDeltaDerivAt f f' t) :
    T.HasDeltaDerivAt (fun s ↦ c * f s) (c * f') t := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    simpa only [zero_mul] using T.hasDeltaDerivAt_const (0 : 𝕂) t ε hε
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    filter_upwards [hf (ε / ‖c‖) (div_pos hε hcpos)] with s hfs
    have hid : (c * f (T.σ t) - c * f s) - (T.σ t - s) • (c * f') =
        c * ((f (T.σ t) - f s) - (T.σ t - s) • f') := by
      rw [mul_sub, mul_sub, Algebra.mul_smul_comm]
    rw [hid, norm_mul]
    calc ‖c‖ * ‖(f (T.σ t) - f s) - (T.σ t - s) • f'‖
        ≤ ‖c‖ * (ε / ‖c‖ * |T.σ t - s|) := by gcongr
      _ = ε * |T.σ t - s| := by field_simp

/-- **Product Rule I** (Bohner & Peterson, Theorem 1.20(iii)):
`(f * g)^Δ(t) = f^Δ(t) * g(t) + f(σ(t)) * g^Δ(t)`. -/
theorem HasDeltaDerivAt.mul (hf : T.HasDeltaDerivAt f f' t) (hg : T.HasDeltaDerivAt g g' t)
    (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ f s * g s) (f' * g t + f (T.σ t) * g') t := by
  rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
  · rw [T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ] at hf hg ⊢
    rw [hσ]
    exact hf.mul hg
  · rw [T.hasDeltaDerivAt_iff_of_isRightScattered hrs] at hf hg ⊢
    refine ⟨hf.1.mul hg.1, ?_⟩
    have hμne : T.μ t ≠ 0 := ne_of_gt hrs.mu_pos
    rw [hf.2, hg.2]
    simp only [Algebra.smul_def]
    field_simp [map_ne_zero_iff (algebraMap ℝ 𝕂) (RingHom.injective _) |>.mpr hμne]
    ring

/-- **Product Rule II** (Bohner & Peterson, Theorem 1.20(iii)):
`(f * g)^Δ(t) = f(t) * g^Δ(t) + f^Δ(t) * g(σ(t))`. -/
theorem HasDeltaDerivAt.mul' (hf : T.HasDeltaDerivAt f f' t) (hg : T.HasDeltaDerivAt g g' t)
    (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ f s * g s) (f t * g' + f' * g (T.σ t)) t := by
  have h := hg.mul hf ht
  have heq : (fun s ↦ g s * f s) = (fun s ↦ f s * g s) := by ext s; exact mul_comm _ _
  have hval : g' * f t + g (T.σ t) * f' = f t * g' + f' * g (T.σ t) := by ring
  rwa [heq, hval] at h

/-- **Reciprocal Rule** (Bohner & Peterson, Theorem 1.20(iv)):
`(1 / f)^Δ(t) = -f^Δ(t) / (f(t) * f(σ(t)))`. -/
theorem HasDeltaDerivAt.inv (hf : T.HasDeltaDerivAt f f' t) (ht : t ∈ T)
    (hft : f t ≠ 0) (hfσ : f (T.σ t) ≠ 0) :
    T.HasDeltaDerivAt (fun s ↦ (f s)⁻¹) (-(f' / (f t * f (T.σ t)))) t := by
  rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
  · rw [T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ] at hf ⊢
    rw [hσ]
    have hinv := hf.inv hft
    convert hinv using 1
    rw [sq, neg_div]
  · rw [T.hasDeltaDerivAt_iff_of_isRightScattered hrs] at hf ⊢
    refine ⟨hf.1.inv₀ hft, ?_⟩
    have hμne : T.μ t ≠ 0 := ne_of_gt hrs.mu_pos
    rw [hf.2]
    simp only [Algebra.smul_def]
    have hμk : (algebraMap ℝ 𝕂) (T.μ t) ≠ 0 :=
      (map_ne_zero_iff (algebraMap ℝ 𝕂) (RingHom.injective _)).mpr hμne
    field_simp [hμk, hft, hfσ]
    ring

/-- **Quotient Rule** (Bohner & Peterson, Theorem 1.20(v)):
`(f / g)^Δ(t) = (f^Δ(t) * g(t) - f(t) * g^Δ(t)) / (g(t) * g(σ(t)))`. -/
theorem HasDeltaDerivAt.div (hf : T.HasDeltaDerivAt f f' t) (hg : T.HasDeltaDerivAt g g' t)
    (ht : t ∈ T) (hgt : g t ≠ 0) (hgσ : g (T.σ t) ≠ 0) :
    T.HasDeltaDerivAt (fun s ↦ f s / g s)
      ((f' * g t - f t * g') / (g t * g (T.σ t))) t := by
  have h := hf.mul' (hg.inv ht hgt hgσ) ht
  have heq : (fun s ↦ f s * (g s)⁻¹) = (fun s ↦ f s / g s) := by
    ext s; exact (div_eq_mul_inv _ _).symm
  rw [heq] at h
  convert h using 1
  field_simp [hgt, hgσ]
  ring

/-- **Theorem 1.24(i)**: the delta derivative of a shifted natural power is the
finite geometric sum with the current and forward-shifted arguments. -/
theorem hasDeltaDerivAt_sub_const_pow (T : TimeScale) (α : 𝕂) (m : ℕ) {t : ℝ}
    (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ (algebraMap ℝ 𝕂 s - α) ^ m)
      (∑ ν ∈ Finset.range m,
        ((algebraMap ℝ 𝕂 (T.σ t) - α) ^ ν *
          (algebraMap ℝ 𝕂 t - α) ^ (m - 1 - ν))) t := by
  induction m with
  | zero =>
      simp [T.hasDeltaDerivAt_const]
  | succ n ih =>
    let x : ℝ → 𝕂 := fun s ↦ algebraMap ℝ 𝕂 s - α
    have hx : T.HasDeltaDerivAt x 1 t := by
      intro ε hε
      filter_upwards [self_mem_nhdsWithin] with s hs
      have heq : x (T.σ t) - x s - (T.σ t - s) • (1 : 𝕂) = 0 := by
        simp only [x, Algebra.smul_def, mul_one, map_sub]
        ring
      rw [heq]
      simpa using mul_nonneg hε.le (abs_nonneg (T.σ t - s))
    have hmul := hx.mul ih ht
    have hfunc : (fun s : ℝ ↦ (algebraMap ℝ 𝕂 s - α) ^ (n + 1)) =
        fun s ↦ x s * x s ^ n := by
      funext s
      simp only [x]
      rw [pow_succ']
    have hmul' : T.HasDeltaDerivAt (fun s : ℝ ↦ (algebraMap ℝ 𝕂 s - α) ^ (n + 1))
        (1 * (algebraMap ℝ 𝕂 t - α) ^ n +
          x (T.σ t) * ∑ ν ∈ Finset.range n,
            (algebraMap ℝ 𝕂 (T.σ t) - α) ^ ν *
              (algebraMap ℝ 𝕂 t - α) ^ (n - 1 - ν)) t := by
      apply hmul.congr ht
      intro s hs
      change x s * x s ^ n = x s ^ (n + 1)
      rw [pow_succ']
    have hshift : x (T.σ t) * (∑ ν ∈ Finset.range n,
        x (T.σ t) ^ ν * x t ^ (n - 1 - ν)) =
        ∑ ν ∈ Finset.range n,
          x (T.σ t) ^ (ν + 1) * x t ^ (n + 1 - 1 - (ν + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν hν
      have hsub : n + 1 - 1 - (ν + 1) = n - 1 - ν := by omega
      rw [pow_succ', hsub]
      ring
    have hsum : x t ^ n + x (T.σ t) * (∑ ν ∈ Finset.range n,
        x (T.σ t) ^ ν * x t ^ (n - 1 - ν)) =
        ∑ ν ∈ Finset.range (n + 1),
          x (T.σ t) ^ ν * x t ^ (n + 1 - 1 - ν) := by
      rw [hshift, Finset.sum_range_succ']
      simp only [pow_zero, Nat.add_sub_cancel]
      have heq : (∑ ν ∈ Finset.range n,
          x (T.σ t) ^ (ν + 1) * x t ^ (n - (ν + 1))) =
          ∑ ν ∈ Finset.range n,
            x (T.σ t) ^ (1 + ν) * x t ^ (n - (1 + ν)) := by
        apply Finset.sum_congr rfl
        intro ν hν
        have hi : ν + 1 = 1 + ν := by omega
        rw [hi]
      rw [heq]
      simp only [one_mul, Nat.sub_zero]
      abel
    have hval : 1 * x t ^ n + x (T.σ t) * (∑ ν ∈ Finset.range n,
        x (T.σ t) ^ ν * x t ^ (n - 1 - ν)) =
        ∑ ν ∈ Finset.range (n + 1),
          x (T.σ t) ^ ν * x t ^ (n + 1 - 1 - ν) := by
      simpa only [one_mul] using hsum
    rw [hval] at hmul'
    exact hmul'

/-- **Theorem 1.24(ii)**: the delta derivative of a negative shifted power is the
negative sum of the reciprocal mixed powers. -/
theorem hasDeltaDerivAt_sub_const_zpow_neg (T : TimeScale) (α : 𝕂) (m : ℕ) {t : ℝ}
    (ht : t ∈ T)
    (hne : (algebraMap ℝ 𝕂 (T.σ t) - α) * (algebraMap ℝ 𝕂 t - α) ≠ 0) :
    T.HasDeltaDerivAt
      (fun s ↦ (algebraMap ℝ 𝕂 s - α) ^ (-(m : ℤ)))
      (-∑ ν ∈ Finset.range m,
        (((algebraMap ℝ 𝕂 (T.σ t) - α) ^ (m - ν) *
          (algebraMap ℝ 𝕂 t - α) ^ (ν + 1))⁻¹)) t := by
  let x : ℝ → 𝕂 := fun s ↦ algebraMap ℝ 𝕂 s - α
  have hxtσ : x (T.σ t) ≠ 0 := (mul_ne_zero_iff.mp hne).1
  have hxt : x t ≠ 0 := (mul_ne_zero_iff.mp hne).2
  have hp := T.hasDeltaDerivAt_sub_const_pow α m ht
  have hinv := hp.inv ht (pow_ne_zero m hxt) (pow_ne_zero m hxtσ)
  have hsumCore : (∑ ν ∈ Finset.range m,
      x (T.σ t) ^ ν * x t ^ (m - 1 - ν)) /
      (x t ^ m * x (T.σ t) ^ m) =
      ∑ ν ∈ Finset.range m,
        ((x (T.σ t) ^ (m - ν) * x t ^ (ν + 1))⁻¹) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ν hν
    have hνm : ν < m := Finset.mem_range.mp hν
    have hsm : ν + (m - ν) = m := by omega
    have htm : (m - 1 - ν) + (ν + 1) = m := by omega
    field_simp [pow_ne_zero _ hxt, pow_ne_zero _ hxtσ]
    calc
      x (T.σ t) ^ ν * x t ^ (m - 1 - ν) *
          x (T.σ t) ^ (m - ν) * x t ^ (ν + 1) =
          (x (T.σ t) ^ ν * x (T.σ t) ^ (m - ν)) *
            (x t ^ (m - 1 - ν) * x t ^ (ν + 1)) := by ring
      _ = x t ^ m * x (T.σ t) ^ m := by
        rw [← pow_add, ← pow_add, hsm, htm]
        ring
  have hsum := congrArg Neg.neg hsumCore
  have hcongr : T.HasDeltaDerivAt
      (fun s : ℝ ↦ (algebraMap ℝ 𝕂 s - α) ^ (-(m : ℤ)))
        (-((∑ ν ∈ Finset.range m,
          x (T.σ t) ^ ν * x t ^ (m - 1 - ν)) / (x t ^ m * x (T.σ t) ^ m))) t := by
    apply hinv.congr ht
    intro s hs
    rw [zpow_neg, zpow_natCast]
  rw [hsum] at hcongr
  exact hcongr

end NormedField

end TimeScale
