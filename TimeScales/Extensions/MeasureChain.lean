/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Examples
public import TimeScales.Extensions.AlphaDeriv

/-!
# Measure chains (Bohner & Peterson, §8.1)

A measure chain (Hilger) is a conditionally complete linear order `𝕋` (Axioms 8.1–8.2) with a
map `ν : 𝕋 × 𝕋 → ℝ` that satisfies the cocycle property, strong isotony and continuity
(Axiom 8.3). We carry Axioms 8.1–8.2 by the instance `ConditionallyCompleteLinearOrder 𝕋`, and
equip `𝕋` with its order topology, which is the topology meant by "neighborhood" and
"continuous" in the book.

* `TimeScale.MeasureChain`: the class of measure chains (Axioms 8.1–8.3).
* `TimeScale.MeasureChain.sigma`, `rho`, `mu`, `kappa`: jump operators, graininess
  `μ(t) = ν(σ(t), t)` and `𝕋^κ`.
* `TimeScale.MeasureChain.HasChainDerivAt` (Definition 8.4).
* Theorem 8.5: uniqueness on `𝕋^κ` (`HasChainDerivAt.unique`), every value is a derivative off
  `𝕋^κ` (`hasChainDerivAt_of_not_mem_kappa`), continuity (`HasChainDerivAt.continuousAt`),
  `ν(·, t)^Δ = 1` (`hasChainDerivAt_nu`), and the difference quotient at right-scattered points
  (`hasChainDerivAt_of_sigma_ne`).
* Theorem 8.9: linearity, product and quotient rules.
* Example 8.7: `ℝ` with `ν(r, s) = r - s` is a measure chain, and its derivative is the usual
  derivative (`hasChainDerivAt_real_iff`).
-/

@[expose] public section

open Set Filter Topology Asymptotics

namespace TimeScale

/-- **Axioms 8.1–8.3**: a *measure chain* is a conditionally complete linear order `𝕋` (with its
order topology) together with `ν : 𝕋 × 𝕋 → ℝ` satisfying the cocycle property
`ν(r, s) + ν(s, t) = ν(r, t)`, strong isotony (`r > s → ν(r, s) > 0`) and continuity. -/
class MeasureChain (𝕋 : Type*) [ConditionallyCompleteLinearOrder 𝕋] [TopologicalSpace 𝕋]
    [OrderTopology 𝕋] where
  /-- The growth calibration `ν`. -/
  nu : 𝕋 → 𝕋 → ℝ
  /-- Axiom 8.3 (i), the cocycle property. -/
  cocycle : ∀ r s t, nu r s + nu s t = nu r t
  /-- Axiom 8.3 (ii), strong isotony. -/
  pos_of_lt : ∀ {r s}, s < r → 0 < nu r s
  /-- Axiom 8.3 (iii), continuity. -/
  continuous_nu : Continuous fun p : 𝕋 × 𝕋 ↦ nu p.1 p.2

namespace MeasureChain

variable {𝕋 : Type*} [ConditionallyCompleteLinearOrder 𝕋] [TopologicalSpace 𝕋]
  [OrderTopology 𝕋] [MeasureChain 𝕋]

theorem nu_self (t : 𝕋) : nu t t = 0 := by
  have := cocycle t t t; linarith

theorem nu_swap (r s : 𝕋) : nu s r = -nu r s := by
  have := cocycle r s r; rw [nu_self] at this; linarith

theorem nu_neg_of_lt {r s : 𝕋} (h : r < s) : nu r s < 0 := by
  rw [nu_swap]; exact neg_neg_of_pos (pos_of_lt h)

theorem nu_nonneg_of_le {r s : 𝕋} (h : s ≤ r) : 0 ≤ nu r s := by
  rcases h.lt_or_eq with h | rfl
  · exact (pos_of_lt h).le
  · rw [nu_self]

theorem nu_ne_zero {r s : 𝕋} (h : r ≠ s) : nu r s ≠ 0 := by
  rcases h.lt_or_gt with h | h
  · exact (nu_neg_of_lt h).ne
  · exact (pos_of_lt h).ne'

theorem continuous_nu_left (r : 𝕋) : Continuous (nu r) :=
  continuous_nu.comp (Continuous.prodMk continuous_const continuous_id)

/-! ### Jump operators -/

/-- The forward jump `σ(t) = inf {s : s > t}` (`σ(t) = t` at a maximum). -/
noncomputable def sigma (t : 𝕋) : 𝕋 :=
  open scoped Classical in if (Ioi t).Nonempty then sInf (Ioi t) else t

/-- The backward jump `ρ(t) = sup {s : s < t}` (`ρ(t) = t` at a minimum). -/
noncomputable def rho (t : 𝕋) : 𝕋 :=
  open scoped Classical in if (Iio t).Nonempty then sSup (Iio t) else t

/-- The graininess `μ(t) = ν(σ(t), t)`. -/
noncomputable def mu (t : 𝕋) : ℝ := nu (sigma t) t

omit [TopologicalSpace 𝕋] [OrderTopology 𝕋] [MeasureChain 𝕋] in
theorem le_sigma (t : 𝕋) : t ≤ sigma t := by
  unfold sigma
  split_ifs with h
  · exact le_csInf h fun _ hs ↦ le_of_lt hs
  · exact le_rfl

omit [TopologicalSpace 𝕋] [OrderTopology 𝕋] [MeasureChain 𝕋] in
theorem rho_le (t : 𝕋) : rho t ≤ t := by
  unfold rho
  split_ifs with h
  · exact csSup_le h fun _ hs ↦ le_of_lt hs
  · exact le_rfl

omit [TopologicalSpace 𝕋] [OrderTopology 𝕋] [MeasureChain 𝕋] in
theorem sigma_of_isMax {t : 𝕋} (h : IsMax t) : sigma t = t := by
  have : ¬(Ioi t).Nonempty := fun ⟨s, hs⟩ ↦ (h hs.le).not_gt hs
  simp [sigma, this]

theorem mu_nonneg (t : 𝕋) : 0 ≤ mu t := nu_nonneg_of_le (le_sigma t)

theorem mu_pos_of_ne {t : 𝕋} (h : sigma t ≠ t) : 0 < mu t :=
  pos_of_lt (lt_of_le_of_ne (le_sigma t) (Ne.symm h))

/-- `t` is left-dense if `ρ(t) = t` and `t` is not the minimum. -/
def IsLeftDense (t : 𝕋) : Prop := rho t = t ∧ ∃ s, s < t

variable (𝕋) in
/-- `𝕋^κ`: `𝕋` without a maximum that is not left-dense. -/
def kappa : Set 𝕋 := {t | ¬(IsMax t ∧ ¬IsLeftDense t)}

omit [MeasureChain 𝕋] in
/-- At a point of `𝕋^κ` with `σ(t) = t`, there are points `s ≠ t` arbitrarily close to `t`. -/
theorem frequently_ne_of_mem_kappa {t : 𝕋} (ht : t ∈ kappa 𝕋) (hσ : sigma t = t) :
    ∃ᶠ s in 𝓝 t, s ≠ t := by
  rw [Filter.frequently_iff]
  intro U hU
  by_cases hmax : IsMax t
  · have hld : IsLeftDense t := by
      by_contra h; exact ht ⟨hmax, h⟩
    obtain ⟨l, hl⟩ := hld.2
    obtain ⟨c, hct, hc⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨l, hl⟩
    have hne : (Iio t).Nonempty := ⟨l, hl⟩
    have hρ : sSup (Iio t) = t := by simpa [rho, hne] using hld.1
    obtain ⟨s, hs, hcs⟩ := exists_lt_of_lt_csSup hne (by rw [hρ]; exact hct)
    exact ⟨s, hc ⟨hcs, le_of_lt hs⟩, ne_of_lt hs⟩
  · rw [not_isMax_iff] at hmax
    obtain ⟨u, hu⟩ := hmax
    obtain ⟨c, htc, hc⟩ := exists_Ico_subset_of_mem_nhds hU ⟨u, hu⟩
    have hne : (Ioi t).Nonempty := ⟨u, hu⟩
    have hσ' : sInf (Ioi t) = t := by simpa [sigma, hne] using hσ
    obtain ⟨s, hs, hsc⟩ := exists_lt_of_csInf_lt hne (by rw [hσ']; exact htc)
    exact ⟨s, hc ⟨le_of_lt hs, hsc⟩, ne_of_gt hs⟩

/-! ### Differentiability (Definition 8.4) -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {f g : 𝕋 → X} {f' g' : X} {t : 𝕋}

/-- **Definition 8.4**: `f : 𝕋 → X` has derivative `f^Δ(t) = f'` at `t` if for every `ε > 0`
there is a neighborhood `U` of `t` with
`‖f(σ(t)) - f(s) - ν(σ(t), s) f'‖ ≤ ε |ν(σ(t), s)|` for all `s ∈ U`. -/
def HasChainDerivAt (f : 𝕋 → X) (f' : X) (t : 𝕋) : Prop :=
  ∀ ε > 0, ∀ᶠ s in 𝓝 t, ‖f (sigma t) - f s - nu (sigma t) s • f'‖ ≤ ε * |nu (sigma t) s|

theorem hasChainDerivAt_iff_isLittleO :
    HasChainDerivAt f f' t ↔
      (fun s ↦ f (sigma t) - f s - nu (sigma t) s • f') =o[𝓝 t] fun s ↦ nu (sigma t) s := by
  rw [isLittleO_iff]
  simp only [Real.norm_eq_abs]
  rfl

alias ⟨HasChainDerivAt.isLittleO, HasChainDerivAt.of_isLittleO⟩ := hasChainDerivAt_iff_isLittleO

/-- `f(σ(t)) = f(t) + μ(t) f^Δ(t)`. -/
theorem HasChainDerivAt.apply_sigma (h : HasChainDerivAt f f' t) :
    f (sigma t) = f t + mu t • f' := by
  have hμ := mu_nonneg t
  have hnorm : ‖f (sigma t) - f t - mu t • f'‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have := (h (ε / (mu t + 1)) (by positivity)).self_of_nhds
    change ‖f (sigma t) - f t - mu t • f'‖ ≤ ε / (mu t + 1) * |mu t| at this
    rw [abs_of_nonneg hμ] at this
    have h2 : ε / (mu t + 1) * mu t ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  rw [norm_le_zero_iff, sub_sub, sub_eq_zero] at hnorm
  exact hnorm

/-! ### Theorem 8.5 -/

/-- **Theorem 8.5 (i)**: on `𝕋^κ` the derivative is unique. -/
theorem HasChainDerivAt.unique (h1 : HasChainDerivAt f f' t) (h2 : HasChainDerivAt f g' t)
    (ht : t ∈ kappa 𝕋) : f' = g' := by
  have key : ∀ ε > 0, ∃ s, nu (sigma t) s ≠ 0 ∧
      ‖f (sigma t) - f s - nu (sigma t) s • f'‖ ≤ ε * |nu (sigma t) s| ∧
      ‖f (sigma t) - f s - nu (sigma t) s • g'‖ ≤ ε * |nu (sigma t) s| := by
    intro ε hε
    by_cases hσ : sigma t = t
    · obtain ⟨s, hs, h1s, h2s⟩ :=
        ((frequently_ne_of_mem_kappa ht hσ).and_eventually ((h1 ε hε).and (h2 ε hε))).exists
      exact ⟨s, by rw [hσ]; exact nu_ne_zero (Ne.symm hs), h1s, h2s⟩
    · obtain ⟨h1s, h2s⟩ := ((h1 ε hε).and (h2 ε hε)).self_of_nhds
      exact ⟨t, (mu_pos_of_ne hσ).ne', h1s, h2s⟩
  have hnorm : ‖f' - g'‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨s, hν, h1s, h2s⟩ := key (ε / 2) (half_pos hε)
    have hid : nu (sigma t) s • (f' - g') =
        (f (sigma t) - f s - nu (sigma t) s • g') - (f (sigma t) - f s - nu (sigma t) s • f') := by
      rw [smul_sub]; abel
    have hle : |nu (sigma t) s| * ‖f' - g'‖ ≤ |nu (sigma t) s| * ε := by
      rw [← Real.norm_eq_abs, ← norm_smul, hid]
      calc _ ≤ ‖f (sigma t) - f s - nu (sigma t) s • g'‖ +
            ‖f (sigma t) - f s - nu (sigma t) s • f'‖ := norm_sub_le _ _
        _ ≤ ε / 2 * |nu (sigma t) s| + ε / 2 * |nu (sigma t) s| := add_le_add h2s h1s
        _ = _ := by rw [Real.norm_eq_abs]; ring
    rw [zero_add]
    exact le_of_mul_le_mul_left hle (abs_pos.mpr hν)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- **Theorem 8.5 (ii)**: if `t ∉ 𝕋^κ`, every `x ∈ X` is a derivative of `f` at `t`. -/
theorem hasChainDerivAt_of_not_mem_kappa (ht : t ∉ kappa 𝕋) (f : 𝕋 → X) (x : X) :
    HasChainDerivAt f x t := by
  simp only [kappa, mem_ofPred_eq, not_not] at ht
  obtain ⟨hmax, hld⟩ := ht
  have hσ : sigma t = t := sigma_of_isMax hmax
  have hle : ∀ s, s ≤ t := fun s ↦ (le_total s t).elim id fun h ↦ hmax h
  have hev : ∀ᶠ s in 𝓝 t, s = t := by
    by_cases hl : ∃ l, l < t
    · have hne : (Iio t).Nonempty := hl
      have hρ : rho t < t := lt_of_le_of_ne (rho_le t) fun h ↦ hld ⟨h, hl⟩
      have hρ' : sSup (Iio t) < t := by simpa [rho, hne] using hρ
      filter_upwards [isOpen_Ioi.mem_nhds hρ'] with s hs
      refine le_antisymm (hle s) (not_lt.mp fun hst ↦ ?_)
      exact (lt_irrefl _) (hs.trans_le (le_csSup ⟨t, fun _ h ↦ le_of_lt h⟩ hst))
    · push Not at hl
      exact Eventually.of_forall fun s ↦ le_antisymm (hle s) (hl s)
  intro ε hε
  filter_upwards [hev] with s hs
  rw [hs, hσ, nu_self]
  simp

/-- **Theorem 8.5 (iii)**: a differentiable function is continuous. -/
theorem HasChainDerivAt.continuousAt (h : HasChainDerivAt f f' t) : ContinuousAt f t := by
  have hg : Tendsto (fun s ↦ nu (sigma t) s) (𝓝 t) (𝓝 (nu (sigma t) t)) :=
    (continuous_nu_left _).tendsto t
  have hR : Tendsto (fun s ↦ f (sigma t) - f s - nu (sigma t) s • f') (𝓝 t) (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp (h.isLittleO.trans_isBigO (hg.isBigO_one ℝ))
  have hlin := (tendsto_const_nhds (x := f (sigma t))).sub (hg.smul_const f') |>.sub hR
  have he : f (sigma t) - nu (sigma t) t • f' - 0 = f t := by
    rw [h.apply_sigma]; simp [mu]
  rw [he] at hlin
  exact hlin.congr fun s ↦ by abel

/-- **Theorem 8.5 (iv)**: `ν(·, t)` is differentiable with derivative `1`. -/
theorem hasChainDerivAt_nu (t r : 𝕋) : HasChainDerivAt (fun s ↦ nu s t) (1 : ℝ) r := by
  intro ε hε
  filter_upwards with s
  have := cocycle (sigma r) s t
  rw [smul_eq_mul, mul_one, show nu (sigma r) t - nu s t - nu (sigma r) s = 0 by linarith,
    norm_zero]
  positivity

/-- **Theorem 8.5 (v)**: if `f` is continuous at a right-scattered `t`, then `f` is
differentiable at `t` with `f^Δ(t) = (f(σ(t)) - f(t)) / μ(t)`. -/
theorem hasChainDerivAt_of_sigma_ne (hσ : sigma t ≠ t) (hf : ContinuousAt f t) :
    HasChainDerivAt f ((mu t)⁻¹ • (f (sigma t) - f t)) t := by
  set c := (mu t)⁻¹ • (f (sigma t) - f t)
  have hμ : mu t ≠ 0 := (mu_pos_of_ne hσ).ne'
  have hid : ∀ s, f (sigma t) - f s - nu (sigma t) s • c = (f t - f s) - nu t s • c := by
    intro s
    have h1 : mu t • c = f (sigma t) - f t := by
      simp only [c, smul_smul, mul_inv_cancel₀ hμ, one_smul]
    have h2 : nu (sigma t) s = mu t + nu t s := (cocycle (sigma t) t s).symm
    rw [h2, add_smul, h1]; abel
  refine HasChainDerivAt.of_isLittleO ?_
  have h0 : Tendsto (fun s ↦ (f t - f s) - nu t s • c) (𝓝 t) (𝓝 0) := by
    have h1 : Tendsto (fun s ↦ f t - f s) (𝓝 t) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := f t)).sub hf.tendsto
    have h2 : Tendsto (fun s ↦ nu t s • c) (𝓝 t) (𝓝 0) := by
      simpa [nu_self] using ((continuous_nu_left t).tendsto t).smul_const c
    simpa using h1.sub h2
  have hlow : (fun _ : 𝕋 ↦ (1 : ℝ)) =O[𝓝 t] fun s ↦ nu (sigma t) s := by
    have hg : Tendsto (fun s ↦ nu (sigma t) s) (𝓝 t) (𝓝 (mu t)) :=
      (continuous_nu_left _).tendsto t
    refine (isBigO_const_left_iff_pos_le_norm one_ne_zero).mpr
      ⟨‖mu t‖ / 2, by positivity, ?_⟩
    exact (hg.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hμ)))).mono
      fun _ h ↦ h.le
  simp_rw [hid]
  exact ((isLittleO_one_iff ℝ).mpr h0).trans_isBigO hlow

/-! ### Theorem 8.9 -/

theorem hasChainDerivAt_const (c : X) : HasChainDerivAt (fun _ : 𝕋 ↦ c) 0 t := by
  intro ε hε
  filter_upwards with s
  simp only [sub_self, smul_zero, norm_zero]
  positivity

/-- **Theorem 8.9 (i)**, sums. -/
theorem HasChainDerivAt.add (hf : HasChainDerivAt f f' t) (hg : HasChainDerivAt g g' t) :
    HasChainDerivAt (f + g) (f' + g') t := by
  refine HasChainDerivAt.of_isLittleO ?_
  refine (hf.isLittleO.add hg.isLittleO).congr_left fun s ↦ ?_
  simp only [Pi.add_apply, smul_add]
  abel

/-- **Theorem 8.9 (i)**, scalar multiples. -/
theorem HasChainDerivAt.const_smul (c : ℝ) (hf : HasChainDerivAt f f' t) :
    HasChainDerivAt (c • f) (c • f') t := by
  refine HasChainDerivAt.of_isLittleO ?_
  refine (hf.isLittleO.const_smul_left c).congr_left fun s ↦ ?_
  simp only [Pi.smul_apply, smul_sub, smul_comm c (nu (sigma t) s)]

theorem HasChainDerivAt.neg (hf : HasChainDerivAt f f' t) : HasChainDerivAt (-f) (-f') t := by
  simpa using hf.const_smul (-1)

theorem HasChainDerivAt.sub (hf : HasChainDerivAt f f' t) (hg : HasChainDerivAt g g' t) :
    HasChainDerivAt (f - g) (f' - g') t := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

section Ring

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : 𝕋 → A} {f' g' : A}

/-- **Theorem 8.9 (ii)**, product rule `(f g)^Δ = f^Δ g^σ + f g^Δ`, for functions with values
in a normed `ℝ`-algebra. -/
theorem HasChainDerivAt.mul (hf : HasChainDerivAt f f' t) (hg : HasChainDerivAt g g' t) :
    HasChainDerivAt (f * g) (f' * g (sigma t) + f t * g') t := by
  refine HasChainDerivAt.of_isLittleO ?_
  have hfc := hf.continuousAt
  have t1 := (hf.isLittleO.mul_isBigO (isBigO_const_one ℝ (g (sigma t)) (𝓝 t))).congr_right
    fun s ↦ mul_one _
  have t2 := ((hfc.tendsto.isBigO_one ℝ).mul_isLittleO hg.isLittleO).congr_right
    fun s ↦ one_mul _
  have h0 : Tendsto (fun s ↦ (f s - f t) * g') (𝓝 t) (𝓝 0) := by
    simpa using (hfc.tendsto.sub_const (f t)).mul_const g'
  have t3 := ((isBigO_refl (fun s ↦ nu (sigma t) s) (𝓝 t)).smul_isLittleO
    ((isLittleO_one_iff ℝ).mpr h0)).congr_right fun s ↦ (smul_eq_mul _ _).trans (mul_one _)
  refine ((t1.add t2).add t3).congr_left fun s ↦ ?_
  simp only [Pi.mul_apply, smul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
    smul_sub]
  abel

/-- **Theorem 8.9 (ii)**, in the book's form `(f g)^Δ = f^σ g^Δ + f^Δ g`. -/
theorem HasChainDerivAt.mul' (hf : HasChainDerivAt f f' t) (hg : HasChainDerivAt g g' t) :
    HasChainDerivAt (f * g) (f (sigma t) * g' + f' * g t) t := by
  convert hf.mul hg using 1
  rw [hf.apply_sigma, hg.apply_sigma]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  abel

end Ring

section Field

variable {𝕂 : Type*} [NormedField 𝕂] [NormedAlgebra ℝ 𝕂] {f g : 𝕋 → 𝕂}
  {f' g' : 𝕂}

/-- Reciprocal rule: `(1/g)^Δ = -g^Δ / (g g^σ)`. -/
theorem HasChainDerivAt.inv (hg : HasChainDerivAt g g' t) (hgt : g t ≠ 0)
    (hgσ : g (sigma t) ≠ 0) :
    HasChainDerivAt (fun s ↦ (g s)⁻¹) (-(g' / (g t * g (sigma t)))) t := by
  refine HasChainDerivAt.of_isLittleO ?_
  have hgc := hg.continuousAt.tendsto
  have hne : ∀ᶠ s in 𝓝 t, g s ≠ 0 := hgc.eventually_ne hgt
  have hc : Tendsto (fun s ↦ -(g s * g (sigma t))⁻¹) (𝓝 t) (𝓝 (-(g t * g (sigma t))⁻¹)) :=
    ((hgc.mul_const _).inv₀ (mul_ne_zero hgt hgσ)).neg
  have t1 := ((hc.isBigO_one ℝ).mul_isLittleO hg.isLittleO).congr_right fun s ↦ one_mul _
  have h0 : Tendsto (fun s ↦ g' * ((g t * g (sigma t))⁻¹ - (g s * g (sigma t))⁻¹)) (𝓝 t)
      (𝓝 0) := by
    have h := ((hgc.mul_const (g (sigma t))).inv₀ (mul_ne_zero hgt hgσ))
    have := ((tendsto_const_nhds (x := (g t * g (sigma t))⁻¹)).sub h).const_mul g'
    simpa only [sub_self, mul_zero] using this
  have t2 := ((isBigO_refl (fun s ↦ nu (sigma t) s) (𝓝 t)).smul_isLittleO
    ((isLittleO_one_iff ℝ).mpr h0)).congr_right fun s ↦ (smul_eq_mul _ _).trans (mul_one _)
  refine (t1.add t2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hne] with s hs
  simp only [Algebra.smul_def]
  field_simp
  ring

/-- **Theorem 8.9 (iii)**, quotient rule
`(f g⁻¹)^Δ = [f^Δ - (f g⁻¹)(t) g^Δ] g⁻¹(σ(t))`. -/
theorem HasChainDerivAt.div (hf : HasChainDerivAt f f' t) (hg : HasChainDerivAt g g' t)
    (hgt : g t ≠ 0) (hgσ : g (sigma t) ≠ 0) :
    HasChainDerivAt (fun s ↦ f s / g s) ((f' - f t / g t * g') / g (sigma t)) t := by
  have := hf.mul (hg.inv hgt hgσ)
  convert this using 1
  · ext s; simp [div_eq_mul_inv]
  · field_simp
    ring

end Field

/-! ### Induction principle and the mean value inequality (Corollary 8.11) -/

section Induction

omit [TopologicalSpace 𝕋] [OrderTopology 𝕋] [MeasureChain 𝕋] in
theorem sigma_le_of_lt {t s : 𝕋} (h : t < s) : sigma t ≤ s := by
  have hne : (Ioi t).Nonempty := ⟨s, h⟩
  simp only [sigma, hne, ↓reduceIte]
  exact csInf_le ⟨t, fun _ hx ↦ le_of_lt hx⟩ h

omit [TopologicalSpace 𝕋] [OrderTopology 𝕋] [MeasureChain 𝕋] in
theorem le_rho_of_lt {t s : 𝕋} (h : s < t) : s ≤ rho t := by
  have hne : (Iio t).Nonempty := ⟨s, h⟩
  simp only [rho, hne, ↓reduceIte]
  exact le_csSup ⟨t, fun _ hx ↦ le_of_lt hx⟩ h

omit [TopologicalSpace 𝕋] [OrderTopology 𝕋] [MeasureChain 𝕋] in
/-- At a left-scattered point, `σ(ρ(t)) = t`. -/
theorem sigma_rho_of_lt {t : 𝕋} (h : rho t < t) : sigma (rho t) = t := by
  refine le_antisymm (sigma_le_of_lt h) ?_
  have hne : (Ioi (rho t)).Nonempty := ⟨t, h⟩
  simp only [sigma, hne, ↓reduceIte]
  refine le_csInf hne fun s hs ↦ not_lt.mp fun hst ↦ ?_
  exact (not_le.mpr hs) (le_rho_of_lt hst)

omit [MeasureChain 𝕋] in
/-- At a left-dense point, points to the left accumulate. -/
theorem nhdsLT_neBot_of_isLeftDense {t : 𝕋} (h : IsLeftDense t) : (𝓝[<] t).NeBot := by
  obtain ⟨l₀, hl₀⟩ := h.2
  have hne : (Iio t).Nonempty := ⟨l₀, hl₀⟩
  have hρ : sSup (Iio t) = t := by simpa [rho, hne] using h.1
  refine forall_mem_nonempty_iff_neBot.mp fun U hU ↦ ?_
  obtain ⟨l, hlt, hl⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hl₀).mp hU
  obtain ⟨s, hs, hls⟩ := exists_lt_of_lt_csSup hne (by rw [hρ]; exact hlt)
  exact ⟨s, hl ⟨hls, hs⟩⟩

omit [MeasureChain 𝕋] in
/-- **Induction principle** on a measure chain (the measure chain form of Theorem 1.7, used in
the proofs of Theorems 8.12, 8.13 and 8.20). -/
theorem induction {t₀ : 𝕋} {S : 𝕋 → Prop} (h0 : S t₀)
    (hrs : ∀ t, t₀ ≤ t → t < sigma t → S t → S (sigma t))
    (hrd : ∀ t, t₀ ≤ t → sigma t = t → S t → ∀ᶠ s in 𝓝[>] t, S s)
    (hld : ∀ t, t₀ < t → IsLeftDense t → (∀ s, t₀ ≤ s → s < t → S s) → S t) :
    ∀ t, t₀ ≤ t → S t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₀t₁, hnt₁⟩ := hnot
  let A : Set 𝕋 := {t | t₀ ≤ t ∧ ¬S t}
  have hAne : A.Nonempty := ⟨t₁, ht₀t₁, hnt₁⟩
  have hAbdd : BddBelow A := ⟨t₀, fun _ ha ↦ ha.1⟩
  set tStar := sInf A
  have ht₀le : t₀ ≤ tStar := le_csInf hAne fun _ ha ↦ ha.1
  have hlt_S : ∀ s, t₀ ≤ s → s < tStar → S s := fun s ht₀s hs ↦ by
    by_contra hns; exact not_le.mpr hs (csInf_le hAbdd ⟨ht₀s, hns⟩)
  have hS : S tStar := by
    rcases ht₀le.eq_or_lt with heq | hlt
    · exact heq ▸ h0
    by_cases hld' : IsLeftDense tStar
    · exact hld tStar hlt hld' hlt_S
    have hρlt : rho tStar < tStar :=
      lt_of_le_of_ne (rho_le tStar) fun h ↦ hld' ⟨h, t₀, hlt⟩
    have ht₀r : t₀ ≤ rho tStar := le_rho_of_lt hlt
    have := hrs _ ht₀r (by rw [sigma_rho_of_lt hρlt]; exact hρlt) (hlt_S _ ht₀r hρlt)
    rwa [sigma_rho_of_lt hρlt] at this
  have hgt : ∀ a ∈ A, tStar < a := fun a ha ↦
    lt_of_le_of_ne (csInf_le hAbdd ha) fun h ↦ ha.2 (h ▸ hS)
  have ht₁ : tStar < t₁ := hgt t₁ ⟨ht₀t₁, hnt₁⟩
  by_cases hσ : sigma tStar = tStar
  · obtain ⟨u, hu, hsub⟩ :=
      (mem_nhdsGT_iff_exists_Ioo_subset' ht₁).mp (hrd tStar ht₀le hσ hS)
    have hlb : ∀ a ∈ A, u ≤ a := fun a ha ↦ not_lt.mp fun hau ↦ ha.2 (hsub ⟨hgt a ha, hau⟩)
    exact (not_le.mpr (show tStar < u from hu)) (le_csInf hAne hlb)
  · have hlt : tStar < sigma tStar := lt_of_le_of_ne (le_sigma _) (Ne.symm hσ)
    have hSσ := hrs tStar ht₀le hlt hS
    have hlb : ∀ a ∈ A, sigma tStar ≤ a := fun a ha ↦ sigma_le_of_lt (hgt a ha)
    exact (not_le.mpr hlt) (le_csInf hAne hlb)

end Induction

theorem continuous_nu_right (t : 𝕋) : Continuous fun s : 𝕋 ↦ nu s t :=
  continuous_nu.comp (Continuous.prodMk continuous_id continuous_const)

/-- **Corollary 8.11 (mean value inequality)**, for functions differentiable on `[a, b)`:
if `‖f^Δ‖ ≤ M` on `[a, b)` and `f` is continuous at `b`, then
`‖f(b) - f(a)‖ ≤ M ν(b, a)`. -/
theorem norm_sub_le_of_hasChainDerivAt {a b : 𝕋} {M : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t, a ≤ t → t < b → ∃ f', HasChainDerivAt f f' t ∧ ‖f'‖ ≤ M)
    (hcont : ContinuousAt f b) : ‖f b - f a‖ ≤ M * nu b a := by
  have hνba : 0 ≤ nu b a := nu_nonneg_of_le hab
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set K : ℝ := M + ε / (nu b a + 1)
  have hKgt : M < K := by
    have : 0 < ε / (nu b a + 1) := div_pos hε (by linarith)
    linarith
  have key : ∀ t, a ≤ t → t ≤ b → ‖f t - f a‖ ≤ K * nu t a := by
    refine induction (S := fun t ↦ t ≤ b → ‖f t - f a‖ ≤ K * nu t a)
      (fun _ ↦ by simp [nu_self]) ?_ ?_ ?_
    · intro t hat htσ hSt hσb
      have htb : t < b := htσ.trans_le hσb
      obtain ⟨f', hf', hf'M⟩ := hderiv t hat htb
      have hμ : 0 ≤ mu t := mu_nonneg t
      have hcoc : nu (sigma t) a = mu t + nu t a := (cocycle (sigma t) t a).symm
      calc ‖f (sigma t) - f a‖ = ‖(f t - f a) + mu t • f'‖ := by rw [hf'.apply_sigma]; abel_nf
        _ ≤ ‖f t - f a‖ + ‖mu t • f'‖ := norm_add_le _ _
        _ ≤ K * nu t a + mu t * M := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]
            exact add_le_add (hSt htb.le) (mul_le_mul_of_nonneg_left hf'M hμ)
        _ ≤ K * nu t a + K * mu t := by nlinarith
        _ = K * nu (sigma t) a := by rw [hcoc]; ring
    · intro t hat hσ hSt
      by_cases htb : t < b
      · obtain ⟨f', hf', hf'M⟩ := hderiv t hat htb
        have hδpos : 0 < K - M := sub_pos.mpr hKgt
        filter_upwards [nhdsWithin_le_nhds (hf' (K - M) hδpos), self_mem_nhdsWithin]
          with s hs hts _
        rw [hσ] at hs
        have hνst : 0 < nu s t := pos_of_lt hts
        have hswap : nu t s = -nu s t := nu_swap s t
        have hfs : ‖f s - f t‖ ≤ K * nu s t := by
          have hid : f s - f t = nu s t • f' - (f t - f s - nu t s • f') := by
            rw [hswap, neg_smul]; abel
          rw [hid]
          calc _ ≤ ‖nu s t • f'‖ + ‖f t - f s - nu t s • f'‖ := norm_sub_le _ _
            _ ≤ nu s t * M + (K - M) * nu s t := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hνst]
                have habs : |nu t s| = nu s t := by rw [hswap, abs_neg, abs_of_pos hνst]
                rw [habs] at hs
                exact add_le_add (mul_le_mul_of_nonneg_left hf'M hνst.le) hs
            _ = K * nu s t := by ring
        calc ‖f s - f a‖ = ‖(f s - f t) + (f t - f a)‖ := by abel_nf
          _ ≤ ‖f s - f t‖ + ‖f t - f a‖ := norm_add_le _ _
          _ ≤ K * nu s t + K * nu t a := add_le_add hfs (hSt htb.le)
          _ = K * nu s a := by rw [← cocycle s t a]; ring
      · filter_upwards [self_mem_nhdsWithin] with s hs hsb
        exact absurd (lt_of_le_of_lt (not_lt.mp htb) hs) (not_lt.mpr hsb)
    · intro t hat hld hprev htb
      have hcont_t : ContinuousAt f t := by
        rcases htb.eq_or_lt with rfl | hlt
        · exact hcont
        · obtain ⟨f', hf', _⟩ := hderiv t hat.le hlt
          exact hf'.continuousAt
      have := nhdsLT_neBot_of_isLeftDense hld
      have hl : Tendsto (fun s ↦ ‖f s - f a‖) (𝓝[<] t) (𝓝 ‖f t - f a‖) :=
        ((hcont_t.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds).norm
      have hr : Tendsto (fun s ↦ K * nu s a) (𝓝[<] t) (𝓝 (K * nu t a)) :=
        tendsto_const_nhds.mul (((continuous_nu_right a).tendsto t).mono_left nhdsWithin_le_nhds)
      have hev : ∀ᶠ s in 𝓝[<] t, ‖f s - f a‖ ≤ K * nu s a := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hat), self_mem_nhdsWithin]
          with s has hst
        exact hprev s (le_of_lt has) hst (le_of_lt (lt_of_lt_of_le hst htb))
      exact le_of_tendsto_of_tendsto hl hr hev
  calc ‖f b - f a‖ ≤ K * nu b a := key b hab le_rfl
    _ = M * nu b a + ε * (nu b a / (nu b a + 1)) := by ring
    _ ≤ M * nu b a + ε * 1 := by
        gcongr
        exact (div_le_one (by linarith)).mpr (by linarith)
    _ = M * nu b a + ε := by ring

/-- **Corollary 8.11** on an order-connected set: if `G` is differentiable on `U` with
`‖G^Δ‖ ≤ C`, then `‖G(x) - G(y)‖ ≤ C |ν(x, y)|` for `x, y ∈ U`. -/
theorem norm_sub_le_of_ordConnected {U : Set 𝕋} (hU : U.OrdConnected) {G G' : 𝕋 → X}
    (hG : ∀ r ∈ U, HasChainDerivAt G (G' r) r) {C : ℝ} (hC : ∀ r ∈ U, ‖G' r‖ ≤ C) {x y : 𝕋}
    (hx : x ∈ U) (hy : y ∈ U) : ‖G x - G y‖ ≤ C * |nu x y| := by
  have aux : ∀ a b, a ∈ U → b ∈ U → a ≤ b → ‖G b - G a‖ ≤ C * nu b a := fun a b ha hb hab ↦
    norm_sub_le_of_hasChainDerivAt hab
      (fun t hat htb ↦ ⟨_, hG t (hU.out ha hb ⟨hat, htb.le⟩), hC t (hU.out ha hb ⟨hat, htb.le⟩)⟩)
      (hG b hb).continuousAt
  rcases le_total x y with hxy | hyx
  · rw [norm_sub_rev, nu_swap, abs_neg, abs_of_nonneg (nu_nonneg_of_le hxy)]
    exact aux x y hx hy hxy
  · rw [abs_of_nonneg (nu_nonneg_of_le hyx)]
    exact aux y x hy hx hyx

/-- **Theorem 8.12 (i)**: if the derivatives `F_n^Δ` are uniformly Cauchy on a compact interval
`[c, d]` and `F_n(t₀)` converges for some `t₀ ∈ [c, d]`, then `F_n` is uniformly Cauchy on
`[c, d]`. -/
theorem uniformCauchySeqOn_of_hasChainDerivAt {F F' : ℕ → 𝕋 → X} {c d t₀ : 𝕋}
    (ht₀ : t₀ ∈ Icc c d) (hF : ∀ n, ∀ r ∈ Icc c d, HasChainDerivAt (F n) (F' n r) r)
    (hF' : UniformCauchySeqOn F' atTop (Icc c d)) (h0 : CauchySeq fun n ↦ F n t₀) :
    UniformCauchySeqOn F atTop (Icc c d) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hcd : c ≤ d := ht₀.1.trans ht₀.2
  have hνcd : 0 ≤ nu d c := nu_nonneg_of_le hcd
  set W := nu d c + 1
  have hW : 0 < W := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.uniformCauchySeqOn_iff.mp hF') (ε / 2 / W) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp h0 (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun m hm n hn r hr ↦ ?_⟩
  have hb : ‖(F m - F n) r - (F m - F n) t₀‖ ≤ ε / 2 / W * |nu r t₀| :=
    norm_sub_le_of_ordConnected ordConnected_Icc (G' := F' m - F' n)
      (fun r hr ↦ (hF m r hr).sub (hF n r hr))
      (fun r hr ↦ by
        simpa [dist_eq_norm] using (hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
          r hr).le) hr ht₀
  have hν : |nu r t₀| ≤ nu d c := by
    rcases le_total r t₀ with h | h
    · rw [nu_swap, abs_neg, abs_of_nonneg (nu_nonneg_of_le h)]
      have := nu_nonneg_of_le ht₀.2; have := nu_nonneg_of_le hr.1
      linarith [cocycle d t₀ r, cocycle d r c]
    · rw [abs_of_nonneg (nu_nonneg_of_le h)]
      have := nu_nonneg_of_le hr.2; have := nu_nonneg_of_le ht₀.1
      linarith [cocycle d r c, cocycle r t₀ c]
  have h1 : ε / 2 / W * |nu r t₀| < ε / 2 := by
    calc ε / 2 / W * |nu r t₀| ≤ ε / 2 / W * nu d c := by gcongr
      _ < ε / 2 / W * W := by gcongr; linarith
      _ = ε / 2 := by field_simp
  have h2 : dist (F m t₀) (F n t₀) < ε / 2 := hN₂ m (le_of_max_le_right hm) n
    (le_of_max_le_right hn)
  rw [dist_eq_norm] at h2 ⊢
  have hid : F m r - F n r = ((F m - F n) r - (F m - F n) t₀) + (F m t₀ - F n t₀) := by
    simp only [Pi.sub_apply]; abel
  rw [hid]
  calc _ ≤ ‖(F m - F n) r - (F m - F n) t₀‖ + ‖F m t₀ - F n t₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (hb.trans h1.le) h2
    _ = ε := add_halves ε

/-- **Theorem 8.12 (ii)**: if `F_n → G` pointwise on an order-connected set `U` and the
derivatives `F_n^Δ` converge uniformly on `U` to `G'`, then `G^Δ(t) = G'(t)` at every `t` with
`U ∈ 𝓝 t` and `σ(t) ∈ U`. -/
theorem hasChainDerivAt_of_tendstoUniformlyOn {U : Set 𝕋} (hU : U.OrdConnected)
    {F F' : ℕ → 𝕋 → X} {G G' : 𝕋 → X} (hF : ∀ n, ∀ r ∈ U, HasChainDerivAt (F n) (F' n r) r)
    (hF' : TendstoUniformlyOn F' G' atTop U)
    (hFG : ∀ r ∈ U, Tendsto (fun n ↦ F n r) atTop (𝓝 (G r))) {t : 𝕋} (ht : U ∈ 𝓝 t)
    (hσ : sigma t ∈ U) : HasChainDerivAt G (G' t) t := by
  intro ε hε
  set δ := ε / 4 with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hF' δ hδpos)
  have htU : t ∈ U := mem_of_mem_nhds ht
  have hd : ∀ m ≥ N, ∀ r ∈ U, ‖F' m r - F' N r‖ ≤ 2 * δ := fun m hm r hr ↦ by
    have h1 := hN m hm r hr; have h2 := hN N le_rfl r hr
    rw [dist_eq_norm] at h1 h2
    calc ‖F' m r - F' N r‖ = ‖(G' r - F' N r) - (G' r - F' m r)‖ := by congr 1; abel
      _ ≤ ‖G' r - F' N r‖ + ‖G' r - F' m r‖ := norm_sub_le _ _
      _ ≤ 2 * δ := by linarith
  filter_upwards [ht, hF N t htU δ hδpos] with s hs hsN
  set ν := nu (sigma t) s
  have hm : ∀ m ≥ N, ‖(F m (sigma t) - F N (sigma t)) - (F m s - F N s)‖ ≤ 2 * δ * |ν| :=
    fun m hm' ↦ by
      simpa using norm_sub_le_of_ordConnected hU (G' := F' m - F' N)
        (fun r hr ↦ (hF m r hr).sub (hF N r hr)) (fun r hr ↦ hd m hm' r hr) hσ hs
  have hlim : ‖(G (sigma t) - F N (sigma t)) - (G s - F N s)‖ ≤ 2 * δ * |ν| := by
    refine le_of_tendsto (f := fun m ↦ ‖(F m (sigma t) - F N (sigma t)) - (F m s - F N s)‖)
      ?_ (eventually_atTop.mpr ⟨N, hm⟩)
    exact ((((hFG _ hσ).sub tendsto_const_nhds).sub
      ((hFG _ hs).sub tendsto_const_nhds))).norm
  have h3 : ‖F' N t - G' t‖ ≤ δ := by
    have := hN N le_rfl t htU; rw [dist_eq_norm, norm_sub_rev] at this; exact this.le
  have hid : G (sigma t) - G s - ν • G' t = ((G (sigma t) - F N (sigma t)) - (G s - F N s)) +
      (F N (sigma t) - F N s - ν • F' N t) + ν • (F' N t - G' t) := by
    rw [smul_sub]; abel
  rw [hid]
  calc _ ≤ ‖(G (sigma t) - F N (sigma t)) - (G s - F N s)‖ +
        ‖F N (sigma t) - F N s - ν • F' N t‖ + ‖ν • (F' N t - G' t)‖ := norm_add₃_le
    _ ≤ 2 * δ * |ν| + δ * |ν| + |ν| * δ := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
    _ = ε * |ν| := by rw [hδ]; ring

/-! ### Example 8.7 -/

/-- **Example 8.7** (for `T = ℝ`): `ℝ` with `ν(r, s) = r - s` is a measure chain. -/
instance instReal : MeasureChain ℝ where
  nu r s := r - s
  cocycle _ _ _ := by ring
  pos_of_lt h := sub_pos.mpr h
  continuous_nu := continuous_fst.sub continuous_snd

theorem nu_real (r s : ℝ) : nu r s = r - s := rfl

theorem sigma_real (t : ℝ) : sigma t = t := by
  have hne : (Ioi t).Nonempty := ⟨t + 1, by simp⟩
  simp [sigma, hne, csInf_Ioi]

/-- On `ℝ` the measure chain derivative is the delta derivative on the time scale `ℝ`. -/
theorem hasChainDerivAt_real_iff {f : ℝ → X} {f' : X} {t : ℝ} :
    HasChainDerivAt f f' t ↔ reals.HasDeltaDerivAt f f' t := by
  simp only [HasChainDerivAt, TimeScale.HasDeltaDerivAt, sigma_real, nu_real, sigma_reals,
    coe_reals, nhdsWithin_univ]

/-! ### Example 8.7: every time scale is a measure chain -/

section OfTimeScale

variable (T : TimeScale)

/-- A time scale is conditionally complete (Axiom 8.2), since it is closed. -/
noncomputable instance instConditionallyCompleteLinearOrder :
    ConditionallyCompleteLinearOrder T :=
  haveI : Inhabited (T : Set ℝ) := ⟨⟨_, T.nonempty.some_mem⟩⟩
  subsetConditionallyCompleteLinearOrder (T : Set ℝ)
    (fun {_} hne hbdd ↦ closure_minimal (by rintro _ ⟨y, -, rfl⟩; exact y.2) T.isClosed
      (csSup_mem_closure (hne.image _) ((Subtype.mono_coe _).map_bddAbove hbdd)))
    (fun {_} hne hbdd ↦ closure_minimal (by rintro _ ⟨y, -, rfl⟩; exact y.2) T.isClosed
      (csInf_mem_closure (hne.image _) ((Subtype.mono_coe _).map_bddBelow hbdd)))

/-- On a time scale, the subspace topology is the order topology. -/
instance instOrderTopology : OrderTopology T := by
  refine ⟨le_antisymm ?_ ?_⟩
  · refine le_generateFrom fun s hs ↦ ?_
    obtain ⟨a, rfl | rfl⟩ := hs
    · exact isOpen_Ioi.preimage continuous_subtype_val
    · exact isOpen_Iio.preimage continuous_subtype_val
  · refine continuous_iff_le_induced.mp ?_
    let _ : TopologicalSpace T := Preorder.topology T
    have : OrderTopology T := ⟨rfl⟩
    refine continuous_iff_continuousAt.2 fun a ↦ tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · by_cases h : ∃ c ∈ T, b < c ∧ c < a
      · obtain ⟨c, hc, hbc, hca⟩ := h
        filter_upwards [isOpen_Ioi.mem_nhds (show (⟨c, hc⟩ : T) < a from hca)] with x hx
        exact hbc.trans hx
      by_cases hex : ∃ c ∈ T, c < a
      · push Not at h
        set A : Set ℝ := {c | c ∈ T ∧ c < (a : ℝ)}
        have hAne : A.Nonempty := hex
        have hAbdd : BddAbove A := ⟨b, by
          intro c hc; exact not_lt.mp fun hbc ↦ (h c hc.1 hbc).not_gt hc.2⟩
        have hpT : sSup A ∈ T := closure_minimal
          (show A ⊆ (T : Set ℝ) from fun _ hc ↦ hc.1) T.isClosed
          (csSup_mem_closure hAne hAbdd)
        have hpb : sSup A ≤ b := csSup_le hAne fun c hc ↦
          not_lt.mp fun hbc ↦ (h c hc.1 hbc).not_gt hc.2
        have hpa : (⟨sSup A, hpT⟩ : T) < a := show sSup A < (a : ℝ) from hpb.trans_lt hb
        filter_upwards [isOpen_Ioi.mem_nhds hpa] with x hx
        refine hb.trans_le (not_lt.mp fun hxa ↦ ?_)
        exact (not_le.mpr hx) (le_csSup hAbdd ⟨x.2, hxa⟩)
      · push Not at hex
        exact Eventually.of_forall fun x ↦ hb.trans_le (hex x x.2)
    · by_cases h : ∃ c ∈ T, a < c ∧ c < b
      · obtain ⟨c, hc, hac, hcb⟩ := h
        filter_upwards [isOpen_Iio.mem_nhds (show a < (⟨c, hc⟩ : T) from hac)] with x hx
        exact (show (x : ℝ) < c from hx).trans hcb
      by_cases hex : ∃ c ∈ T, a < c
      · push Not at h
        set A : Set ℝ := {c | c ∈ T ∧ (a : ℝ) < c}
        have hAne : A.Nonempty := hex
        have hAbdd : BddBelow A := ⟨b, by
          intro c hc; exact not_lt.mp fun hcb ↦ (h c hc.1 hc.2).not_gt hcb⟩
        have hqT : sInf A ∈ T := closure_minimal
          (show A ⊆ (T : Set ℝ) from fun _ hc ↦ hc.1) T.isClosed
          (csInf_mem_closure hAne hAbdd)
        have hqb : b ≤ sInf A := le_csInf hAne fun c hc ↦
          not_lt.mp fun hcb ↦ (h c hc.1 hc.2).not_gt hcb
        have haq : a < (⟨sInf A, hqT⟩ : T) := show (a : ℝ) < sInf A from hb.trans_le hqb
        filter_upwards [isOpen_Iio.mem_nhds haq] with x hx
        refine (not_lt.mp fun hax ↦ ?_).trans_lt hb
        exact (not_le.mpr hx) (csInf_le hAbdd ⟨x.2, hax⟩)
      · push Not at hex
        exact Eventually.of_forall fun x ↦ (hex x x.2).trans_lt hb

/-- **Example 8.7**: a time scale with `ν(r, s) = r - s` is a measure chain. -/
noncomputable instance instTimeScale : MeasureChain T where
  nu r s := (r : ℝ) - s
  cocycle _ _ _ := by ring
  pos_of_lt h := sub_pos.mpr h
  continuous_nu := (continuous_subtype_val.comp continuous_fst).sub
    (continuous_subtype_val.comp continuous_snd)

theorem nu_timeScale (r s : T) : nu r s = (r : ℝ) - s := rfl

/-- The forward jump of the measure chain `T` is the forward jump of the time scale `T`. -/
theorem coe_sigma_timeScale (t : T) : ((sigma t : T) : ℝ) = T.σ t := by
  by_cases hex : ∃ s ∈ T, (t : ℝ) < s
  · obtain ⟨s, hs, hts⟩ := hex
    have hne : (Ioi t).Nonempty := ⟨⟨s, hs⟩, hts⟩
    have hbdd : BddBelow (Ioi t) := ⟨t, fun _ h ↦ le_of_lt h⟩
    have hglb := isGLB_csInf hne hbdd
    rw [show sigma t = sInf (Ioi t) by simp [sigma, hne], T.sigma_eq_sInf ⟨s, hs, hts⟩]
    have hne' : {s : ℝ | s ∈ T ∧ (t : ℝ) < s}.Nonempty := ⟨s, hs, hts⟩
    have hbdd' : BddBelow {s : ℝ | s ∈ T ∧ (t : ℝ) < s} := ⟨t, fun _ h ↦ le_of_lt h.2⟩
    refine le_antisymm (le_csInf hne' fun r hr ↦ ?_) ?_
    · exact (show sInf (Ioi t) ≤ (⟨r, hr.1⟩ : T) from hglb.1 hr.2)
    · rw [← T.sigma_eq_sInf ⟨s, hs, hts⟩]
      have : (⟨T.σ t, T.sigma_mem t.2⟩ : T) ≤ sInf (Ioi t) :=
        hglb.2 fun r hr ↦ show T.σ t ≤ r from T.sigma_le_of_lt r.2 hr
      exact this
  · have hne : ¬(Ioi t).Nonempty := fun ⟨r, hr⟩ ↦ hex ⟨r, r.2, hr⟩
    rw [T.sigma_eq_self_of_not_exists hex]
    simp only [sigma, hne, ↓reduceIte]

/-- **Example 8.7**: on a time scale `T`, the measure chain derivative of `f` is the delta
derivative of Chapter 1. -/
theorem hasChainDerivAt_timeScale_iff {f : ℝ → X} {f' : X} {t : ℝ} (ht : t ∈ T) :
    HasChainDerivAt (fun s : T ↦ f s) f' ⟨t, ht⟩ ↔ T.HasDeltaDerivAt f f' t := by
  simp only [HasChainDerivAt, TimeScale.HasDeltaDerivAt, nu_timeScale, coe_sigma_timeScale]
  refine forall₂_congr fun ε hε ↦ ?_
  exact eventually_nhds_subtype_iff (T : Set ℝ) ⟨t, ht⟩
    (fun s ↦ ‖f (T.σ t) - f s - (T.σ t - s) • f'‖ ≤ ε * |T.σ t - s|)

end OfTimeScale

end MeasureChain

end TimeScale
