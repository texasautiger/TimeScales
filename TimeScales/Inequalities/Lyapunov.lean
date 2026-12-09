/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Inequalities.Opial
public import TimeScales.Inequalities.Jensen

/-!
# Lyapunov inequalities (Bohner & Peterson, §6.5, scalar case)

We consider the Sturm–Liouville equation (6.8), `x^ΔΔ + q(t) x^σ = 0`, and its quadratic
functional `ℱ(y) = ∫_a^b ((y^Δ)² - q (y^σ)²) Δt`.

## Main definitions

* `TimeScale.Inequalities.IsSLSolution T q x x'`: `x` solves (6.8) with `x^Δ = x'`.
* `TimeScale.Inequalities.lyapunovFunctional T q a b y y'`: the functional `ℱ`.

## Main statements

* `TimeScale.Inequalities.lyapunovFunctional_sub` (Lemma 6.36).
* `TimeScale.Inequalities.sq_sub_div_le_deltaIntegral` (Lemma 6.37).
* `TimeScale.Inequalities.exists_lyapunov_point`: a point `d ∈ [a, b] ∩ T` closest to
  `(a + b)/2`, which maximizes `f(t) = (t - a)(b - t)` on `[a, b] ∩ T`.
* `TimeScale.Inequalities.lyapunov` (Theorem 6.38, Lyapunov's inequality):
  `∫_a^b q Δt ≥ (b - a)/f(d)`.
* `TimeScale.Inequalities.lyapunov_four_div` (Remark 6.41 and Example 6.39 (i)):
  `∫_a^b q Δt ≥ 4/(b - a)`.
* `TimeScale.Inequalities.lyapunov_integers` (Example 6.39 (ii)): the case `T = ℤ`.

## Implementation notes

The text extract lost the display defining `d` in Theorem 6.38; we take `d ∈ [a, b] ∩ T` with
`|(a + b)/2 - d|` minimal, as in Example 6.39, and use only that `f(d)` is the maximum of `f`
on `[a, b] ∩ T` (`TimeScale.Inequalities.lyapunov_point_max`).

Solutions are `C¹_rd` with `x^Δ = x'` and `x'^Δ = -q x^σ` on `T^κ` (so `x'` is itself
`Δ`-differentiable on `T^κ`, which is how (6.8) is read when `p = 1`). "Nontrivial" is taken on
`[a, b]`: `x(t) ≠ 0` for some `t ∈ [a, b] ∩ T`. (By uniqueness of solutions, Theorem 4.5, a
solution vanishing on `[a, b] ∩ T` with `a < b` vanishes everywhere; the proof only uses
nontriviality on `[a, b]`.)

Lemma 6.37 is proved directly from the fundamental theorem of calculus and the Cauchy–Schwarz
inequality, `(y(s) - y(r))² = (∫_r^s y^Δ)² ≤ (s - r) ∫_r^s (y^Δ)²`, rather than from Lemma 6.36
as in the book.

Theorem 6.40 (disconjugacy) and the Hamiltonian-system results (Lemmas 6.42, 6.43 and
Theorems 6.45, 6.47, 6.48) are not formalized; see `FORMALIZATION_NOTES.md`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeScale.Inequalities

open TimeScale

variable {T : TimeScale}

/-- `x` solves the Sturm–Liouville equation (6.8) `x^ΔΔ + q x^σ = 0` on `T`, with `x^Δ = x'`:
both `x` and `x'` are `Δ`-differentiable on `T^κ`, `x^Δ = x'` and `x'^Δ = -q x^σ`. -/
structure IsSLSolution (T : TimeScale) (q x x' : ℝ → ℝ) : Prop where
  hasDeltaDerivAt : ∀ t ∈ T.kappa, T.HasDeltaDerivAt x (x' t) t
  hasDeltaDerivAt_deriv : ∀ t ∈ T.kappa, T.HasDeltaDerivAt x' (-q t * x (T.σ t)) t

/-- The quadratic functional `ℱ(y) = ∫_a^b ((y^Δ)² - q (y^σ)²) Δt` of §6.5 (with `y^Δ = y'`). -/
noncomputable def lyapunovFunctional (T : TimeScale) (q : ℝ → ℝ) (a b : ℝ) (y y' : ℝ → ℝ) :
    ℝ :=
  T.deltaIntegral (fun t ↦ y' t ^ 2 - q t * y (T.σ t) ^ 2) a b

theorem IsSLSolution.continuousOn {q x x' : ℝ → ℝ} (hx : IsSLSolution T q x x') :
    ContinuousOn x (T : Set ℝ) :=
  T.continuousOn_of_hasDeltaDerivAt hx.hasDeltaDerivAt

theorem IsSLSolution.isRdContinuous_deriv {q x x' : ℝ → ℝ} (hx : IsSLSolution T q x x') :
    T.IsRdContinuous x' :=
  IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt hx.hasDeltaDerivAt_deriv)

/-- **Lemma 6.36.** If `x` solves (6.8) and `y ∈ C¹_rd`, then
`ℱ(y) - ℱ(x) = ℱ(y - x) + 2 (y - x)(b) x^Δ(b) - 2 (y - x)(a) x^Δ(a)`. -/
theorem lyapunovFunctional_sub {q x x' y y' : ℝ → ℝ} (hq : T.IsRdContinuous q)
    (hx : IsSLSolution T q x x') (hy' : T.IsRdContinuous y')
    (hy : ∀ t ∈ T.kappa, T.HasDeltaDerivAt y (y' t) t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    lyapunovFunctional T q a b y y' - lyapunovFunctional T q a b x x' =
      lyapunovFunctional T q a b (fun t ↦ y t - x t) (fun t ↦ y' t - x' t) +
        2 * (y b - x b) * x' b - 2 * (y a - x a) * x' a := by
  have hxrd : T.IsRdContinuous x := IsRdContinuous.of_continuousOn hx.continuousOn
  have hyrd : T.IsRdContinuous y :=
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt hy)
  have hx'rd := hx.isRdContinuous_deriv
  -- `((y - x) x')^Δ = (y' - x') x' + (y - x)^σ (-q x^σ)`
  let D : ℝ → ℝ := fun t ↦ (y' t - x' t) * x' t + (y (T.σ t) - x (T.σ t)) * (-q t * x (T.σ t))
  have hD : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (fun s ↦ (y s - x s) * x' s) (D t) t :=
    fun t ht ↦ ((hy t ht).sub (hx.hasDeltaDerivAt t ht)).mul (hx.hasDeltaDerivAt_deriv t ht) ht.1
  have hDrd : T.IsRdContinuous D :=
    ((hy'.sub hx'rd).mul hx'rd).add ((hyrd.sigmaComp.sub hxrd.sigmaComp).mul
      (hq.neg.mul hxrd.sigmaComp))
  have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hDrd hD ha hb
  have h1 : T.IsRdContinuous (fun t ↦ y' t ^ 2 - q t * y (T.σ t) ^ 2) :=
    (hy'.pow 2).sub (hq.mul (hyrd.sigmaComp.pow 2))
  have h2 : T.IsRdContinuous (fun t ↦ x' t ^ 2 - q t * x (T.σ t) ^ 2) :=
    (hx'rd.pow 2).sub (hq.mul (hxrd.sigmaComp.pow 2))
  have h3 : T.IsRdContinuous
      (fun t ↦ (y' t - x' t) ^ 2 - q t * (y (T.σ t) - x (T.σ t)) ^ 2) :=
    ((hy'.sub hx'rd).pow 2).sub (hq.mul ((hyrd.sigmaComp.sub hxrd.sigmaComp).pow 2))
  unfold lyapunovFunctional
  rw [← T.deltaIntegral_sub h1 h2 ha hb]
  have hkey : T.deltaIntegral (fun t ↦ (y' t ^ 2 - q t * y (T.σ t) ^ 2) -
      (x' t ^ 2 - q t * x (T.σ t) ^ 2)) a b =
      T.deltaIntegral (fun t ↦ ((y' t - x' t) ^ 2 - q t * (y (T.σ t) - x (T.σ t)) ^ 2) +
        2 * D t) a b :=
    T.deltaIntegral_congr_on (fun t _ ↦ by simp only [D]; ring) a b
  rw [hkey, T.deltaIntegral_add h3 (hDrd.const_mul 2) ha hb, T.deltaIntegral_const_mul, hftc]
  ring

/-- **Lemma 6.37.** For `y ∈ C¹_rd` and `r < s` in `T`,
`(y(s) - y(r))² / (s - r) ≤ ∫_r^s (y^Δ)² Δt`. -/
theorem sq_sub_div_le_deltaIntegral {y y' : ℝ → ℝ} (hy' : T.IsRdContinuous y')
    (hy : ∀ t ∈ T.kappa, T.HasDeltaDerivAt y (y' t) t) {r s : ℝ} (hr : r ∈ T) (hs : s ∈ T)
    (hrs : r < s) :
    (y s - y r) ^ 2 / (s - r) ≤ T.deltaIntegral (fun t ↦ y' t ^ 2) r s := by
  have h1 := abs_sub_le_deltaIntegral hy' hy hr hs hrs.le
  have h2 := deltaIntegral_abs_sq_le hy' hr hs hrs.le
  rw [div_le_iff₀ (by linarith)]
  have h3 : (y s - y r) ^ 2 ≤ T.deltaIntegral (fun t ↦ |y' t|) r s ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  linarith

/-- There is `d ∈ [a, b] ∩ T` closest to `(a + b)/2`. -/
theorem exists_lyapunov_point {a b : ℝ} (ha : a ∈ T) (hab : a ≤ b) :
    ∃ d ∈ T, a ≤ d ∧ d ≤ b ∧ ∀ t ∈ T, |(a + b) / 2 - d| ≤ |(a + b) / 2 - t| := by
  obtain ⟨d, hd, hdist⟩ := T.isClosed.exists_infDist_eq_dist ⟨a, ha⟩ ((a + b) / 2)
  have hmin : ∀ t ∈ T, |(a + b) / 2 - d| ≤ |(a + b) / 2 - t| := fun t ht ↦ by
    rw [← Real.dist_eq, ← Real.dist_eq, ← hdist]
    exact Metric.infDist_le_dist_of_mem ht
  have hle := hmin a ha
  rw [abs_of_nonneg (a := (a + b) / 2 - a) (by linarith)] at hle
  have := abs_le.mp hle
  exact ⟨d, hd, by linarith, by linarith, hmin⟩

/-- A point `d` closest to `(a + b)/2` maximizes `f(t) = (t - a)(b - t)` on `T`. -/
theorem lyapunov_point_max {a b d : ℝ} (hd : ∀ t ∈ T, |(a + b) / 2 - d| ≤ |(a + b) / 2 - t|)
    {t : ℝ} (ht : t ∈ T) : (t - a) * (b - t) ≤ (d - a) * (b - d) := by
  have h := hd t ht
  have h2 : ((a + b) / 2 - d) ^ 2 ≤ ((a + b) / 2 - t) ^ 2 := by
    rw [← sq_abs, ← sq_abs ((a + b) / 2 - t)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith

/-- `ℱ(x) = 0` for a solution of (6.8) vanishing at `a` and `b` (Lemma 6.36 with `y = 0`). -/
theorem lyapunovFunctional_eq_zero {q x x' : ℝ → ℝ} (hq : T.IsRdContinuous q)
    (hx : IsSLSolution T q x x') {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hxa : x a = 0)
    (hxb : x b = 0) : lyapunovFunctional T q a b x x' = 0 := by
  have h := lyapunovFunctional_sub hq hx (isRdContinuous_const T 0)
    (fun t _ ↦ T.hasDeltaDerivAt_const 0 t) ha hb (y := fun _ ↦ 0)
  simp only [hxa, hxb, sub_zero, mul_zero, zero_sub, zero_mul] at h
  have hneg : lyapunovFunctional T q a b (fun t ↦ -x t) (fun t ↦ -x' t) =
      lyapunovFunctional T q a b x x' :=
    T.deltaIntegral_congr_on (fun t _ ↦ by ring) a b
  have h0 : lyapunovFunctional T q a b (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
    simp [lyapunovFunctional, T.deltaIntegral_const ha hb]
  rw [h0, hneg] at h
  linarith

/-- **Theorem 6.38** (Lyapunov's inequality). Let `q > 0` be rd-continuous and `a < b` in `T`.
If (6.8) has a solution `x` with `x(a) = x(b) = 0` that is nontrivial on `[a, b]`, then
`∫_a^b q Δt ≥ (b - a)/f(d)`, where `f(t) = (t - a)(b - t)` and `d ∈ T` is closest to
`(a + b)/2`. -/
theorem lyapunov {q x x' : ℝ → ℝ} {a b : ℝ} (hq : T.IsRdContinuous q)
    (hqpos : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, 0 < q t)
    (hx : IsSLSolution T q x x') (ha : a ∈ T) (hb : b ∈ T) (hab : a < b)
    (hxa : x a = 0) (hxb : x b = 0) (hnt : ∃ t ∈ (T : Set ℝ) ∩ Icc a b, x t ≠ 0)
    {d : ℝ} (hd : ∀ t ∈ T, |(a + b) / 2 - d| ≤ |(a + b) / 2 - t|) :
    (b - a) / ((d - a) * (b - d)) ≤ T.deltaIntegral q a b := by
  have hxrd : T.IsRdContinuous x := IsRdContinuous.of_continuousOn hx.continuousOn
  have hx'rd := hx.isRdContinuous_deriv
  -- the maximum `M` of `x²` on `[a, b] ∩ T`, attained at `c`
  have hK : IsCompact ((T : Set ℝ) ∩ Icc a b) := isCompact_Icc.inter_left T.isClosed
  obtain ⟨c, hc, hcmax⟩ := hK.exists_isMaxOn ⟨a, ha, le_rfl, hab.le⟩
    ((hx.continuousOn.pow 2).mono inter_subset_left)
  set M := x c ^ 2
  have hMmax : ∀ t ∈ (T : Set ℝ) ∩ Icc a b, x t ^ 2 ≤ M := fun t ht ↦ hcmax ht
  obtain ⟨t₀, ht₀, hxt₀⟩ := hnt
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) (hMmax t₀ ht₀)
  have hca : c ≠ a := fun h ↦ by simp [M, h, hxa] at hMpos
  have hcb : c ≠ b := fun h ↦ by simp [M, h, hxb] at hMpos
  have hac : a < c := lt_of_le_of_ne hc.2.1 (Ne.symm hca)
  have hcb' : c < b := lt_of_le_of_ne hc.2.2 hcb
  -- `ℱ(x) = 0`
  have hF := lyapunovFunctional_eq_zero hq hx ha hb hxa hxb
  unfold lyapunovFunctional at hF
  have hsq : T.IsRdContinuous (fun t ↦ x' t ^ 2) := hx'rd.pow 2
  have hqx : T.IsRdContinuous (fun t ↦ q t * x (T.σ t) ^ 2) := hq.mul (hxrd.sigmaComp.pow 2)
  rw [T.deltaIntegral_sub hsq hqx ha hb, sub_eq_zero] at hF
  -- `∫ q (x^σ)² ≤ M ∫ q`
  have hup : T.deltaIntegral (fun t ↦ q t * x (T.σ t) ^ 2) a b ≤ M * T.deltaIntegral q a b := by
    rw [← T.deltaIntegral_const_mul]
    refine T.deltaIntegral_mono hqx (hq.const_mul M) ha hb hab.le fun t ht ↦ ?_
    have hσ : T.σ t ∈ (T : Set ℝ) ∩ Icc a b :=
      ⟨T.sigma_mem ht.1, ht.2.1.trans (T.le_sigma t), T.sigma_le_of_lt hb ht.2.2⟩
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hMmax _ hσ) (hqpos t ht).le
  -- `∫ (x^Δ)² ≥ M (b - a)/f(c)` by Lemma 6.37 on `[a, c]` and `[c, b]`
  have hlow : M * (b - a) / ((c - a) * (b - c)) ≤ T.deltaIntegral (fun t ↦ x' t ^ 2) a b := by
    rw [← T.deltaIntegral_add_adjacent hsq ha hc.1 hb]
    have h1 := sq_sub_div_le_deltaIntegral hx'rd hx.hasDeltaDerivAt ha hc.1 hac
    have h2 := sq_sub_div_le_deltaIntegral hx'rd hx.hasDeltaDerivAt hc.1 hb hcb'
    rw [hxa, sub_zero] at h1
    rw [hxb, zero_sub, neg_sq] at h2
    have : M * (b - a) / ((c - a) * (b - c)) = M / (c - a) + M / (b - c) := by
      field_simp
      ring
    linarith
  have hfc : (c - a) * (b - c) ≤ (d - a) * (b - d) := lyapunov_point_max hd hc.1
  have hfcpos : 0 < (c - a) * (b - c) := mul_pos (by linarith) (by linarith)
  have hmono : M * (b - a) / ((d - a) * (b - d)) ≤ M * (b - a) / ((c - a) * (b - c)) :=
    div_le_div_of_nonneg_left (by nlinarith) hfcpos hfc
  have hfin : M * ((b - a) / ((d - a) * (b - d))) ≤ M * T.deltaIntegral q a b := by
    rw [← mul_div_assoc]
    linarith
  exact le_of_mul_le_mul_left hfin hMpos

/-- **Remark 6.41** (and Example 6.39 (i) for `T = ℝ`): under the hypotheses of Theorem 6.38,
`∫_a^b q Δt ≥ 4/(b - a)`. -/
theorem lyapunov_four_div {q x x' : ℝ → ℝ} {a b : ℝ} (hq : T.IsRdContinuous q)
    (hqpos : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, 0 < q t)
    (hx : IsSLSolution T q x x') (ha : a ∈ T) (hb : b ∈ T) (hab : a < b)
    (hxa : x a = 0) (hxb : x b = 0) (hnt : ∃ t ∈ (T : Set ℝ) ∩ Icc a b, x t ≠ 0) :
    4 / (b - a) ≤ T.deltaIntegral q a b := by
  obtain ⟨d, -, -, -, hd⟩ := exists_lyapunov_point ha hab.le
  refine le_trans ?_ (lyapunov hq hqpos hx ha hb hab hxa hxb hnt hd)
  obtain ⟨t₀, ht₀, hxt₀⟩ := hnt
  have hmax := lyapunov_point_max hd ht₀.1
  have ht₀a : t₀ ≠ a := fun h ↦ hxt₀ (h ▸ hxa)
  have ht₀b : t₀ ≠ b := fun h ↦ hxt₀ (h ▸ hxb)
  have hpos : 0 < (t₀ - a) * (b - t₀) := mul_pos
    (sub_pos.mpr (lt_of_le_of_ne ht₀.2.1 (Ne.symm ht₀a)))
    (sub_pos.mpr (lt_of_le_of_ne ht₀.2.2 ht₀b))
  have hf : 0 < (d - a) * (b - d) := hpos.trans_le hmax
  have hf4 : (d - a) * (b - d) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (a + b - 2 * d)]
  rw [div_le_div_iff₀ (by linarith) hf]
  nlinarith

/-- **Example 6.39 (ii)** (Lyapunov's inequality on `T = ℤ`). Let `a < b` be integers, `q > 0`
on `[a, b)`, and let `x` solve (6.8) on `ℤ` with `x(a) = x(b) = 0`, nontrivial on `[a, b]`.
If `a + b` is even, then `∑_{t=a}^{b-1} q(t) ≥ 4/(b - a)`; if `a + b` is odd, then
`∑_{t=a}^{b-1} q(t) ≥ 4(b - a)/((b - a)² - 1)`. -/
theorem lyapunov_integers {q x x' : ℝ → ℝ} {a b : ℤ} (hab : a < b)
    (hqpos : ∀ k : ℤ, a ≤ k → k < b → 0 < q k) (hx : IsSLSolution integers q x x')
    (hxa : x a = 0) (hxb : x b = 0) (hnt : ∃ k : ℤ, a ≤ k ∧ k ≤ b ∧ x k ≠ 0) :
    (Even (a + b) → 4 / ((b : ℝ) - a) ≤ ∑ k ∈ Finset.Ico a b, q k) ∧
      (Odd (a + b) → 4 * ((b : ℝ) - a) / (((b : ℝ) - a) ^ 2 - 1) ≤
        ∑ k ∈ Finset.Ico a b, q k) := by
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hqpos' : ∀ t ∈ ((integers : TimeScale) : Set ℝ) ∩ Ico (a : ℝ) b, 0 < q t := by
    rintro t ⟨⟨k, rfl⟩, h1, h2⟩
    exact hqpos k (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hnt' : ∃ t ∈ ((integers : TimeScale) : Set ℝ) ∩ Icc (a : ℝ) b, x t ≠ 0 := by
    obtain ⟨k, h1, h2, h3⟩ := hnt
    exact ⟨k, ⟨intCast_mem_integers k, by exact_mod_cast h1, by exact_mod_cast h2⟩, h3⟩
  have hL := fun {d : ℝ} (hd : ∀ t ∈ integers, |((a : ℝ) + b) / 2 - d| ≤ |((a : ℝ) + b) / 2 - t|) ↦
    lyapunov (isRdContinuous_integers q) hqpos' hx (intCast_mem_integers a)
      (intCast_mem_integers b) habR hxa hxb hnt' hd
  rw [integers_deltaIntegral_eq_sum q hab.le] at hL
  constructor
  · rintro ⟨m, hm⟩
    have hmR : ((a : ℝ) + b) / 2 = m := by
      have : ((a + b : ℤ) : ℝ) = (m + m : ℤ) := by rw [hm]
      push_cast at this; linarith
    have h := @hL (m : ℝ) (fun t _ ↦ by rw [hmR, sub_self, abs_zero]; exact abs_nonneg _)
    refine le_trans (le_of_eq ?_) h
    have hb' : (b : ℝ) = 2 * m - a := by linarith
    have hma : (0 : ℝ) < m - a := by linarith
    rw [hb', div_eq_div_iff (ne_of_gt (by nlinarith)) (ne_of_gt (by nlinarith))]
    ring
  · rintro ⟨m, hm⟩
    have hmR : ((a : ℝ) + b) = 2 * m + 1 := by
      have : ((a + b : ℤ) : ℝ) = (2 * m + 1 : ℤ) := by rw [hm]
      push_cast at this; linarith
    have hd : ∀ t ∈ integers, |((a : ℝ) + b) / 2 - m| ≤ |((a : ℝ) + b) / 2 - t| := by
      rintro t ⟨k, rfl⟩
      rw [hmR, show (2 * (m : ℝ) + 1) / 2 - m = 1 / 2 by ring,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hk : (1 : ℝ) ≤ |2 * (m : ℝ) + 1 - 2 * k| := by
        have hne : 2 * m + 1 - 2 * k ≠ 0 := by omega
        have : (1 : ℤ) ≤ |2 * m + 1 - 2 * k| := Int.one_le_abs hne
        exact_mod_cast this
      rw [show (2 * (m : ℝ) + 1) / 2 - k = (2 * m + 1 - 2 * k) / 2 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hma : a < m := by
      by_contra hcon
      -- `a = m` forces `b = a + 1`, where `x` vanishes at both points of `[a, b]`
      obtain ⟨k, h1k, h2k, h3k⟩ := hnt
      have : k = a ∨ k = b := by omega
      rcases this with rfl | rfl
      · exact h3k hxa
      · exact h3k hxb
    have hmaR : (a : ℝ) + 1 ≤ m := by exact_mod_cast hma
    have h := hL hd
    refine le_trans (le_of_eq ?_) h
    have hb' : (b : ℝ) = 2 * m + 1 - a := by linarith
    rw [hb', div_eq_div_iff (ne_of_gt (by nlinarith)) (ne_of_gt (by nlinarith))]
    ring

end TimeScale.Inequalities
