/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.DeltaIntegral
public import TimeScales.Examples
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlinear dynamic equations (Bohner & Peterson, §8.2)

Existence and uniqueness for the nonlinear initial value problem
`x^Δ = f(t, x)`, `x(t₀) = x₀` (8.3), with values in a real Banach space `X`.

* `TimeScale.Nonlinear.IsRdContinuousFn`, `TimeScale.Nonlinear.IsRegressiveFnAt`
  (Definition 8.14 (i), (ii)); boundedness and Lipschitz continuity (Definition 8.14 (iii), (iv))
  are stated inline as hypotheses.
* `TimeScale.Nonlinear.isRegressiveFnAt_of_lipschitz` (Exercise 8.15).
* `TimeScale.Nonlinear.exists_unique_solution` (Theorem 8.16): local existence and uniqueness,
  proved with Picard iterates `P_{n+1}(t) = x₀ + ∫_{t₀}^t f(s, P_n(s)) Δs`, which converge
  geometrically with ratio `αL < 1`.
* `TimeScale.Nonlinear.example_8_17`: on `ℤ`, `x^Δ = -x` is Lipschitz but not regressive, and its
  solution cannot be continued backward.
* `TimeScale.Nonlinear.eq_of_hasDeltaDerivAt_of_isRegressiveFnAt` (Theorem 8.18): regressivity
  determines a solution one step backward.

Theorem 8.16 is stated for a time scale `S` that lies in `[t₀ - α, t₀ + α]`; in applications `S`
is `T ∩ [c, d]` (`TimeScale.restrictIcc`) for points `c ≤ t₀ ≤ d` of `T` within `α` of `t₀`.
The hypotheses are asked on `S × U_b` with the open ball `U_b = B(x₀, b)`, and `α` must satisfy
`αM < b` and `αL < 1` (the book's `α = min {a, b/M, (1 - c)/L}`, with strict inequalities so that
the closed interval stays inside `I_a` and the iterates stay inside `U_b`).
-/

@[expose] public section

open Set Filter Topology Metric

namespace TimeScale.Nonlinear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section Defs

variable (T : TimeScale) (f : ℝ → X → X)

/-- **Definition 8.14 (i)**: `f : T × X → X` is *rd-continuous* if `t ↦ f(t, x(t))` is
rd-continuous for every continuous `x : T → X`. -/
def IsRdContinuousFn : Prop :=
  ∀ x : ℝ → X, ContinuousOn x T → T.IsRdContinuous fun t ↦ f t (x t)

/-- **Definition 8.14 (ii)**: `f` is *regressive at `t`* if `id + μ(t) f(t, ·) : X → X` is
invertible. -/
def IsRegressiveFnAt (t : ℝ) : Prop :=
  Function.Bijective fun x ↦ x + T.μ t • f t x

/-- **Definition 8.14 (ii)**: `f` is *regressive on `T^κ`*. -/
def IsRegressiveFn : Prop :=
  ∀ t ∈ T.kappa, IsRegressiveFnAt T f t

/-- `x` solves `x^Δ = f(t, x)` on `T^κ`. -/
def IsSolution (x : ℝ → X) : Prop :=
  ∀ t ∈ T.kappa, T.HasDeltaDerivAt x (f t (x t)) t

end Defs

/-- **Exercise 8.15**: if `f(t, ·)` is Lipschitz with constant `L` and `Lμ(t) < 1`, then `f` is
regressive at `t`. -/
theorem isRegressiveFnAt_of_lipschitz [CompleteSpace X] (T : TimeScale) {f : ℝ → X → X}
    {t L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖) (hLμ : L * T.μ t < 1) :
    IsRegressiveFnAt T f t := by
  have hμ : 0 ≤ T.μ t := T.mu_nonneg t
  have hK : ∀ x y, ‖T.μ t • (f t x - f t y)‖ ≤ L * T.μ t * ‖x - y‖ := fun x y ↦ by
    rw [norm_smul, Real.norm_of_nonneg hμ]
    calc T.μ t * ‖f t x - f t y‖ ≤ T.μ t * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hL x y) hμ
      _ = L * T.μ t * ‖x - y‖ := by ring
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · have hxy' : x - y = T.μ t • (f t y - f t x) := by
      simp only at hxy
      rw [smul_sub]
      linear_combination (norm := module) hxy
    have h1 : ‖x - y‖ ≤ L * T.μ t * ‖x - y‖ := by
      calc ‖x - y‖ = ‖T.μ t • (f t y - f t x)‖ := by rw [hxy']
        _ ≤ L * T.μ t * ‖y - x‖ := hK y x
        _ = L * T.μ t * ‖x - y‖ := by rw [norm_sub_rev]
    have h2 : ‖x - y‖ = 0 := by
      nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h2)
  · let g : X → X := fun w ↦ z - T.μ t • f t w
    have hg : ContractingWith (Real.toNNReal (L * T.μ t)) g := by
      refine ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (mul_nonneg hL0 hμ)]; exact hLμ,
        LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      rw [Real.coe_toNNReal _ (mul_nonneg hL0 hμ), dist_eq_norm, dist_eq_norm]
      have : g x - g y = T.μ t • (f t y - f t x) := by
        simp only [g, smul_sub]; abel
      rw [this, norm_sub_rev x y]
      exact hK y x
    have hfix : z - T.μ t • f t (ContractingWith.fixedPoint g hg) =
        ContractingWith.fixedPoint g hg :=
      ContractingWith.fixedPoint_isFixedPt (f := g) hg
    refine ⟨ContractingWith.fixedPoint g hg, ?_⟩
    calc _ = (z - T.μ t • f t (ContractingWith.fixedPoint g hg)) +
          T.μ t • f t (ContractingWith.fixedPoint g hg) := by rw [hfix]
      _ = z := sub_add_cancel _ _

section Local

variable [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
/-- `‖∫_a^t h Δs‖ ≤ C |t - a|` when `‖h‖ ≤ C` on `S`. -/
theorem norm_deltaIntegral_le_mul_abs {S : TimeScale} {h : ℝ → X} {a t C : ℝ} (ha : a ∈ S)
    (ht : t ∈ S) (hC : ∀ s ∈ S, ‖h s‖ ≤ C) : ‖S.deltaIntegral h a t‖ ≤ C * |t - a| := by
  rcases le_total a t with hat | hta
  · rw [abs_of_nonneg (sub_nonneg.mpr hat)]
    exact S.norm_deltaIntegral_le_of_norm_le ha ht hat fun s hs ↦ hC s hs.1
  · rw [S.deltaIntegral_symm, norm_neg, abs_of_nonpos (sub_nonpos.mpr hta), neg_sub]
    exact S.norm_deltaIntegral_le_of_norm_le ht ha hta fun s hs ↦ hC s hs.1

/-- The Picard iterates `P₀ = x₀`, `P_{n+1}(t) = x₀ + ∫_{t₀}^t f(s, P_n(s)) Δs`. -/
noncomputable def picardIter (S : TimeScale) (f : ℝ → X → X) (t₀ : ℝ) (x₀ : X) : ℕ → ℝ → X
  | 0 => fun _ ↦ x₀
  | n + 1 => fun t ↦ x₀ + S.deltaIntegral (fun s ↦ f s (picardIter S f t₀ x₀ n s)) t₀ t

variable {S : TimeScale} {f : ℝ → X → X} {t₀ α b M L : ℝ} {x₀ : X}

omit [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem picardIter_succ (n : ℕ) (t : ℝ) : picardIter S f t₀ x₀ (n + 1) t =
    x₀ + S.deltaIntegral (fun s ↦ f s (picardIter S f t₀ x₀ n s)) t₀ t := rfl

/-- The iterates are continuous and stay within `αM` of `x₀`. -/
theorem picardIter_bound (ht₀ : t₀ ∈ S) (hS : ∀ t ∈ S, |t - t₀| ≤ α)
    (hrd : ∀ x : ℝ → X, ContinuousOn x S → (∀ t ∈ S, x t ∈ ball x₀ b) →
      S.IsRdContinuous fun t ↦ f t (x t))
    (hM : ∀ t ∈ S, ∀ x ∈ ball x₀ b, ‖f t x‖ ≤ M) (hM0 : 0 ≤ M) (hαM : α * M < b) (n : ℕ) :
    ContinuousOn (picardIter S f t₀ x₀ n) S ∧
      ∀ t ∈ S, ‖picardIter S f t₀ x₀ n t - x₀‖ ≤ α * M := by
  have hα : 0 ≤ α := (abs_nonneg _).trans (hS t₀ ht₀)
  induction n with
  | zero => exact ⟨continuousOn_const, fun t _ ↦ by
      simp only [picardIter, sub_self, norm_zero]; exact mul_nonneg hα hM0⟩
  | succ n ih =>
    have hball : ∀ t ∈ S, picardIter S f t₀ x₀ n t ∈ ball x₀ b := fun t ht ↦
      mem_ball_iff_norm.mpr ((ih.2 t ht).trans_lt hαM)
    have hg := hrd _ ih.1 hball
    refine ⟨?_, fun t ht ↦ ?_⟩
    · exact continuousOn_const.add (S.continuousOn_of_hasDeltaDerivAt
        (f' := fun s ↦ f s (picardIter S f t₀ x₀ n s))
        fun t ht ↦ S.hasDeltaDerivAt_deltaIntegral hg ht₀ ht.1)
    · rw [picardIter_succ, add_sub_cancel_left]
      calc _ ≤ M * |t - t₀| := norm_deltaIntegral_le_mul_abs ht₀ ht fun s hs ↦
              hM s hs _ (hball s hs)
        _ ≤ M * α := mul_le_mul_of_nonneg_left (hS t ht) hM0
        _ = α * M := mul_comm _ _

/-- Successive Picard iterates differ by at most `αM (αL)ⁿ`. -/
theorem picardIter_diff (ht₀ : t₀ ∈ S) (hS : ∀ t ∈ S, |t - t₀| ≤ α)
    (hrd : ∀ x : ℝ → X, ContinuousOn x S → (∀ t ∈ S, x t ∈ ball x₀ b) →
      S.IsRdContinuous fun t ↦ f t (x t))
    (hM : ∀ t ∈ S, ∀ x ∈ ball x₀ b, ‖f t x‖ ≤ M)
    (hL : ∀ t ∈ S, ∀ x ∈ ball x₀ b, ∀ y ∈ ball x₀ b, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    (hM0 : 0 ≤ M) (hL0 : 0 ≤ L) (hαM : α * M < b) (n : ℕ) :
    ∀ t ∈ S, ‖picardIter S f t₀ x₀ (n + 1) t - picardIter S f t₀ x₀ n t‖ ≤
      α * M * (α * L) ^ n := by
  have hα : 0 ≤ α := (abs_nonneg _).trans (hS t₀ ht₀)
  have hB := picardIter_bound ht₀ hS hrd hM hM0 hαM (f := f) (x₀ := x₀)
  have hball : ∀ n, ∀ t ∈ S, picardIter S f t₀ x₀ n t ∈ ball x₀ b := fun n t ht ↦
    mem_ball_iff_norm.mpr (((hB n).2 t ht).trans_lt hαM)
  induction n with
  | zero => intro t ht; simpa [picardIter] using (hB 1).2 t ht
  | succ n ih =>
    intro t ht
    have hg1 := hrd _ (hB (n + 1)).1 (hball (n + 1))
    have hg0 := hrd _ (hB n).1 (hball n)
    rw [picardIter_succ (n + 1), picardIter_succ n, add_sub_add_left_eq_sub,
      ← S.deltaIntegral_sub hg1 hg0 ht₀ ht]
    calc _ ≤ (L * (α * M * (α * L) ^ n)) * |t - t₀| :=
          norm_deltaIntegral_le_mul_abs ht₀ ht fun s hs ↦
            (hL s hs _ (hball _ s hs) _ (hball _ s hs)).trans
              (mul_le_mul_of_nonneg_left (ih s hs) hL0)
      _ ≤ (L * (α * M * (α * L) ^ n)) * α := mul_le_mul_of_nonneg_left (hS t ht)
          (by positivity)
      _ = α * M * (α * L) ^ (n + 1) := by ring

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
/-- Uniqueness part of **Theorem 8.16**: two solutions of (8.3) on `S ⊆ [t₀ - α, t₀ + α]` with
values in `U_b`, where `f` is `L`-Lipschitz and `αL < 1`, agree on `S`. -/
theorem eq_of_isSolution [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {x y : ℝ → X} (ht₀ : t₀ ∈ S) (hS : ∀ t ∈ S, |t - t₀| ≤ α)
    (hrd : ∀ x : ℝ → X, ContinuousOn x S → (∀ t ∈ S, x t ∈ ball x₀ b) →
      S.IsRdContinuous fun t ↦ f t (x t))
    (hL : ∀ t ∈ S, ∀ x ∈ ball x₀ b, ∀ y ∈ ball x₀ b, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    (hL0 : 0 ≤ L) (hαL : α * L < 1)
    (hx : IsSolution S f x) (hx0 : x t₀ = x₀) (hxb : ∀ t ∈ S, x t ∈ ball x₀ b)
    (hy : IsSolution S f y) (hy0 : y t₀ = x₀) (hyb : ∀ t ∈ S, y t ∈ ball x₀ b) :
    ∀ t ∈ S, y t = x t := by
  have hα : 0 ≤ α := (abs_nonneg _).trans (hS t₀ ht₀)
  have hb : 0 < b := by
    have := hxb t₀ ht₀; rwa [hx0, mem_ball, dist_self] at this
  have hgx := hrd x (S.continuousOn_of_hasDeltaDerivAt hx) hxb
  have hgy := hrd y (S.continuousOn_of_hasDeltaDerivAt hy) hyb
  have hint : ∀ t ∈ S, y t - x t = S.deltaIntegral (fun s ↦ f s (y s) - f s (x s)) t₀ t := by
    intro t ht
    rw [S.deltaIntegral_sub hgy hgx ht₀ ht, S.deltaIntegral_eq_sub_of_hasDeltaDerivAt hgy hy ht₀ ht,
      S.deltaIntegral_eq_sub_of_hasDeltaDerivAt hgx hx ht₀ ht, hx0, hy0]
    abel
  have key : ∀ n : ℕ, ∀ t ∈ S, ‖y t - x t‖ ≤ 2 * b * (α * L) ^ n := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have h1 := mem_ball_iff_norm.mp (hyb t ht)
      have h2 := mem_ball_iff_norm.mp (hxb t ht)
      calc ‖y t - x t‖ = ‖(y t - x₀) - (x t - x₀)‖ := by congr 1; abel
        _ ≤ ‖y t - x₀‖ + ‖x t - x₀‖ := norm_sub_le _ _
        _ ≤ 2 * b * (α * L) ^ 0 := by rw [pow_zero]; linarith
    | succ n ih =>
      intro t ht
      rw [hint t ht]
      calc _ ≤ (L * (2 * b * (α * L) ^ n)) * |t - t₀| :=
            norm_deltaIntegral_le_mul_abs ht₀ ht fun s hs ↦
              (hL s hs _ (hyb s hs) _ (hxb s hs)).trans (mul_le_mul_of_nonneg_left (ih s hs) hL0)
        _ ≤ (L * (2 * b * (α * L) ^ n)) * α := mul_le_mul_of_nonneg_left (hS t ht)
            (by positivity)
        _ = 2 * b * (α * L) ^ (n + 1) := by ring
  intro t ht
  have hlim : Tendsto (fun n : ℕ ↦ 2 * b * (α * L) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hα hL0) hαL).const_mul (2 * b)
  have : ‖y t - x t‖ ≤ 0 := ge_of_tendsto' hlim fun n ↦ key n t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- **Theorem 8.16 (local existence and uniqueness)**: let `S` be a time scale contained in
`[t₀ - α, t₀ + α]` with `t₀ ∈ S`, and let `f` be rd-continuous, bounded by `M`, and
`L`-Lipschitz on `S × U_b`, where `αM < b` and `αL < 1`. Then (8.3) has exactly one solution
`x : S → U_b`. -/
theorem exists_unique_solution (ht₀ : t₀ ∈ S) (hS : ∀ t ∈ S, |t - t₀| ≤ α)
    (hrd : ∀ x : ℝ → X, ContinuousOn x S → (∀ t ∈ S, x t ∈ ball x₀ b) →
      S.IsRdContinuous fun t ↦ f t (x t))
    (hM : ∀ t ∈ S, ∀ x ∈ ball x₀ b, ‖f t x‖ ≤ M)
    (hL : ∀ t ∈ S, ∀ x ∈ ball x₀ b, ∀ y ∈ ball x₀ b, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    (hM0 : 0 ≤ M) (hL0 : 0 ≤ L) (hαM : α * M < b) (hαL : α * L < 1) :
    ∃ x : ℝ → X, (IsSolution S f x ∧ x t₀ = x₀ ∧ ∀ t ∈ S, x t ∈ ball x₀ b) ∧
      ∀ y : ℝ → X, IsSolution S f y → y t₀ = x₀ → (∀ t ∈ S, y t ∈ ball x₀ b) →
        ∀ t ∈ S, y t = x t := by
  have hα : 0 ≤ α := (abs_nonneg _).trans (hS t₀ ht₀)
  have hq0 : 0 ≤ α * L := mul_nonneg hα hL0
  have hB := picardIter_bound ht₀ hS hrd hM hM0 hαM (f := f) (x₀ := x₀)
  have hball : ∀ {z : X}, ‖z - x₀‖ ≤ α * M → z ∈ ball x₀ b := fun h ↦
    mem_ball_iff_norm.mpr (h.trans_lt hαM)
  have hd : ∀ t ∈ S, ∀ n, dist (picardIter S f t₀ x₀ n t) (picardIter S f t₀ x₀ (n + 1) t) ≤
      α * M * (α * L) ^ n := fun t ht n ↦ by
    rw [dist_comm, dist_eq_norm]
    exact picardIter_diff ht₀ hS hrd hM hL hM0 hL0 hαM n t ht
  let Q : ℝ → X := fun t ↦ limUnder atTop fun n ↦ picardIter S f t₀ x₀ n t
  have hQ : ∀ t ∈ S, Tendsto (fun n ↦ picardIter S f t₀ x₀ n t) atTop (𝓝 (Q t)) :=
    fun t ht ↦ (cauchySeq_of_le_geometric _ _ hαL (hd t ht)).tendsto_limUnder
  obtain ⟨e, he_def⟩ : ∃ e : ℕ → ℝ, e = fun n ↦ α * M * (α * L) ^ n / (1 - α * L) := ⟨_, rfl⟩
  have hQP : ∀ t ∈ S, ∀ n, ‖picardIter S f t₀ x₀ n t - Q t‖ ≤ e n := fun t ht n ↦ by
    rw [← dist_eq_norm, he_def]
    exact dist_le_of_le_geometric_of_tendsto _ _ hαL (hd t ht) (hQ t ht) n
  have he0 : ∀ n, 0 ≤ e n := fun n ↦ by
    rw [he_def]
    exact div_nonneg (mul_nonneg (mul_nonneg hα hM0) (pow_nonneg hq0 n)) (sub_nonneg.2 hαL.le)
  have he : Tendsto e atTop (𝓝 0) := by
    rw [he_def]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hαL).const_mul (α * M)).div_const
      (1 - α * L)
  have hQc : ContinuousOn Q S := by
    refine TendstoUniformlyOn.continuousOn (F := picardIter S f t₀ x₀) (p := atTop) ?_
      (Eventually.of_forall fun n ↦ (hB n).1).frequently
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn t ht
    rw [dist_eq_norm, norm_sub_rev]
    exact (hQP t ht n).trans_lt hn
  have hQb : ∀ t ∈ S, ‖Q t - x₀‖ ≤ α * M := fun t ht ↦
    le_of_tendsto' (((hQ t ht).sub_const x₀).norm) fun n ↦ (hB n).2 t ht
  have hQball : ∀ t ∈ S, Q t ∈ ball x₀ b := fun t ht ↦ hball (hQb t ht)
  have hg := hrd Q hQc hQball
  have hfix : ∀ t ∈ S, Q t = x₀ + S.deltaIntegral (fun s ↦ f s (Q s)) t₀ t := by
    intro t ht
    have h1 : Tendsto (fun n ↦ picardIter S f t₀ x₀ (n + 1) t) atTop (𝓝 (Q t)) :=
      (hQ t ht).comp (tendsto_add_atTop_nat 1)
    refine tendsto_nhds_unique h1 ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n ↦ L * e n * α) atTop (𝓝 0) := by
      simpa using (he.const_mul L).mul_const α
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    have hgn := hrd _ (hB n).1 fun s hs ↦ hball ((hB n).2 s hs)
    calc ‖picardIter S f t₀ x₀ (n + 1) t - (x₀ + S.deltaIntegral (fun s ↦ f s (Q s)) t₀ t)‖
        = ‖S.deltaIntegral (fun s ↦ f s (picardIter S f t₀ x₀ n s) - f s (Q s)) t₀ t‖ := by
          rw [picardIter_succ, add_sub_add_left_eq_sub, S.deltaIntegral_sub hgn hg ht₀ ht]
      _ ≤ (L * e n) * |t - t₀| := norm_deltaIntegral_le_mul_abs ht₀ ht fun s hs ↦
          (hL s hs _ (hball ((hB n).2 s hs)) _ (hQball s hs)).trans
            (mul_le_mul_of_nonneg_left (hQP s hs n) hL0)
      _ ≤ L * e n * α := mul_le_mul_of_nonneg_left (hS t ht) (mul_nonneg hL0 (he0 n))
  have hsol : IsSolution S f Q := fun t ht ↦ by
    have h := (hasDeltaDerivAt_const S x₀ t).add (S.hasDeltaDerivAt_deltaIntegral hg ht₀ ht.1)
    rw [zero_add] at h
    exact h.congr ht.1 fun s hs ↦ (hfix s hs).symm
  have hQ0 : Q t₀ = x₀ := by rw [hfix t₀ ht₀, S.deltaIntegral_self, add_zero]
  exact ⟨Q, ⟨hsol, hQ0, hQball⟩, fun y hy hy0 hyb ↦
    eq_of_isSolution ht₀ hS hrd hL hL0 hαL hsol hQ0 hQball hy hy0 hyb⟩

end Local

/-- **Theorem 8.18**: if `f` is regressive at `s`, a solution of `x^Δ = f(t, x)` at `s` is
determined at `s` by its value at `σ(s)`: `x(s) = (id + μ(s) f(s, ·))⁻¹ x(σ(s))`. -/
theorem eq_of_hasDeltaDerivAt_of_isRegressiveFnAt {T : TimeScale} {f : ℝ → X → X} {s : ℝ}
    {x y : ℝ → X} (hreg : IsRegressiveFnAt T f s) (hs : s ∈ T)
    (hx : T.HasDeltaDerivAt x (f s (x s)) s) (hy : T.HasDeltaDerivAt y (f s (y s)) s)
    (hσ : x (T.σ s) = y (T.σ s)) : x s = y s := by
  apply hreg.1
  simp only
  rw [← hx.apply_sigma hs, ← hy.apply_sigma hs, hσ]

/-- **Theorem 8.18**, existence of the backward value: if `f` is regressive at `s`, then for
every `x₁` there is exactly one `y` with `y + μ(s) f(s, y) = x₁`. -/
theorem existsUnique_backward {T : TimeScale} {f : ℝ → X → X} {s : ℝ}
    (hreg : IsRegressiveFnAt T f s) (x₁ : X) : ∃! y : X, y + T.μ s • f s y = x₁ :=
  hreg.existsUnique x₁

/-- **Example 8.17**: on `T = ℤ`, `f(t, x) = -x` is Lipschitz with `L = 1` but not regressive;
every solution of `x^Δ = -x`, `x(0) = 1` vanishes for `t ≥ 1`, and no solution exists at
`t = -1`. -/
theorem example_8_17 :
    (∀ (_ : ℝ) (x y : ℝ), ‖-x - -y‖ ≤ 1 * ‖x - y‖) ∧
    (∀ n : ℤ, ¬IsRegressiveFnAt integers (fun _ x : ℝ ↦ -x) n) ∧
    (∀ x : ℝ → ℝ, (∀ n : ℕ, integers.HasDeltaDerivAt x (-x n) n) → ∀ n : ℕ, x (n + 1) = 0) ∧
    ¬∃ x : ℝ → ℝ, x 0 = 1 ∧ integers.HasDeltaDerivAt x (-x (-1)) (-1) := by
  refine ⟨fun _ x y ↦ by rw [one_mul, neg_sub_neg]; exact (norm_sub_rev _ _).le, fun n h ↦ ?_,
    fun x hx n ↦ ?_, ?_⟩
  · have := h.1 (a₁ := 0) (a₂ := 1) (by simp [mu_integers])
    norm_num at this
  · have hk : (n : ℝ) ∈ integers.kappa := by
      rw [kappa_integers]; exact_mod_cast intCast_mem_integers n
    have := (hasDeltaDerivAt_integers x n).unique (hx n) (by exact_mod_cast hk)
    push_cast at this
    linarith
  · rintro ⟨x, hx0, hx⟩
    have hk : ((-1 : ℤ) : ℝ) ∈ integers.kappa := by
      rw [kappa_integers]; exact intCast_mem_integers _
    have := (hasDeltaDerivAt_integers x (-1)).unique (by push_cast; exact hx) hk
    push_cast at this
    norm_num [hx0] at this

section Global

variable {T : TimeScale} {f : ℝ → X → X} {x y : ℝ → X}

/-- The local Lipschitz condition of **Theorem 8.20**: every `(t, z) ∈ T × X` has a neighborhood
`I_a(t) × U_b(z)` on which `f` is Lipschitz in its second argument. -/
def IsLocallyLipschitzFn (T : TimeScale) (f : ℝ → X → X) : Prop :=
  ∀ t ∈ T, ∀ z : X, ∃ a > 0, ∃ b > 0, ∃ L ≥ 0, ∀ s ∈ T, |s - t| < a →
    ∀ u ∈ ball z b, ∀ v ∈ ball z b, ‖f s u - f s v‖ ≤ L * ‖u - v‖

omit [NormedSpace ℝ X] in
/-- If a bound can always be halved on `P`, the bounded quantity vanishes there. -/
theorem le_zero_of_halving {P : Set ℝ} {N : ℝ → ℝ} {C : ℝ} (hC : ∀ s ∈ P, N s ≤ C)
    (hstep : ∀ B, (∀ r ∈ P, N r ≤ B) → ∀ s ∈ P, N s ≤ B / 2) : ∀ s ∈ P, N s ≤ 0 := by
  have key : ∀ n : ℕ, ∀ s ∈ P, N s ≤ C * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simpa using hC
    | succ n ih =>
      intro s hs
      calc N s ≤ C * (1 / 2) ^ n / 2 := hstep _ ih s hs
        _ = C * (1 / 2) ^ (n + 1) := by ring
  intro s hs
  have hlim : Tendsto (fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul C
  exact ge_of_tendsto' hlim fun n ↦ key n s hs

/-- Near a point where two solutions agree, both stay in a ball on which `f` is `L`-Lipschitz,
over a time window of length `δ` with `Lδ ≤ 1/2`. -/
theorem exists_local_lipschitz_bound (hf : IsLocallyLipschitzFn T f) (hx : IsSolution T f x)
    (hy : IsSolution T f y) {t : ℝ} (ht : t ∈ T) (hxy : x t = y t) :
    ∃ δ > 0, ∃ L ≥ 0, L * δ ≤ 1 / 2 ∧ ∃ C, ∀ r ∈ T, |r - t| < δ →
      ‖x r - y r‖ ≤ C ∧ ‖f r (x r) - f r (y r)‖ ≤ L * ‖x r - y r‖ := by
  obtain ⟨a, ha, b, hb, L, hL0, hL⟩ := hf t ht (x t)
  obtain ⟨δx, hδx, hx'⟩ :=
    Metric.continuousWithinAt_iff.mp (T.continuousOn_of_hasDeltaDerivAt hx t ht) b hb
  obtain ⟨δy, hδy, hy'⟩ :=
    Metric.continuousWithinAt_iff.mp (T.continuousOn_of_hasDeltaDerivAt hy t ht) b hb
  refine ⟨min (min a δx) (min δy (1 / (2 * (L + 1)))), by positivity, L, hL0, ?_, 2 * b,
    fun r hr hrt ↦ ?_⟩
  · have h1 : min (min a δx) (min δy (1 / (2 * (L + 1)))) ≤ 1 / (2 * (L + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc L * _ ≤ L * (1 / (2 * (L + 1))) := mul_le_mul_of_nonneg_left h1 hL0
      _ ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · have hra : |r - t| < a := hrt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hrx : dist r t < δx := by
      rw [Real.dist_eq]; exact hrt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hry : dist r t < δy := by
      rw [Real.dist_eq]; exact hrt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hxr : x r ∈ ball (x t) b := hx' hr hrx
    have hyr : y r ∈ ball (x t) b := by rw [hxy]; exact hy' hr hry
    refine ⟨?_, hL r hr hra _ hxr _ hyr⟩
    rw [mem_ball_iff_norm] at hxr hyr
    calc ‖x r - y r‖ = ‖(x r - x t) - (y r - x t)‖ := by congr 1; abel
      _ ≤ ‖x r - x t‖ + ‖y r - x t‖ := norm_sub_le _ _
      _ ≤ 2 * b := by linarith

/-- **Theorem 8.20 (uniqueness, forward in time)**: if `f` is locally Lipschitz, two solutions of
`x^Δ = f(t, x)` on `T` that agree at `t₀` agree for all `t ≥ t₀`. -/
theorem eq_of_isSolution_of_le (hf : IsLocallyLipschitzFn T f) (hx : IsSolution T f x)
    (hy : IsSolution T f y) {t₀ : ℝ} (ht₀ : t₀ ∈ T) (h0 : x t₀ = y t₀) :
    ∀ t ∈ T, t₀ ≤ t → x t = y t := by
  have hxc := T.continuousOn_of_hasDeltaDerivAt hx
  have hyc := T.continuousOn_of_hasDeltaDerivAt hy
  refine T.induction ht₀ h0 ?_ ?_ ?_
  · intro t ht _ hrs hxy
    have hk := T.mem_kappa_of_isRightScattered hrs
    rw [(hx t hk).apply_sigma ht, (hy t hk).apply_sigma ht, hxy]
  · intro t ht _ _ hxy
    obtain ⟨δ, hδ, L, hL0, hLδ, C, hloc⟩ := exists_local_lipschitz_bound hf hx hy ht hxy
    refine ⟨δ, hδ, fun s hs hts hsδ ↦ ?_⟩
    let P : Set ℝ := {r | r ∈ T ∧ t ≤ r ∧ r < t + δ}
    have hP : ∀ r ∈ P, |r - t| < δ := fun r hr ↦ by
      rw [abs_of_nonneg (sub_nonneg.2 hr.2.1)]; linarith [hr.2.2]
    have hz := le_zero_of_halving (P := P) (N := fun r ↦ ‖x r - y r‖) (C := C)
      (fun r hr ↦ (hloc r hr.1 (hP r hr)).1) (fun B hB r hr ↦ ?_) s ⟨hs, hts.le, hsδ⟩
    · exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)
    · have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t ⟨ht, le_rfl, by linarith⟩)
      have hmvi := T.norm_sub_le_of_hasDeltaDerivAt (f := fun r ↦ x r - y r) (M := L * B) ht
        hr.1 hr.2.1 (fun u hu htu hur ↦ ⟨_,
          (hx u (T.mem_kappa_of_lt hu hr.1 hur)).sub (hy u (T.mem_kappa_of_lt hu hr.1 hur)),
          (hloc u hu (hP u ⟨hu, htu, hur.trans hr.2.2⟩)).2.trans
            (mul_le_mul_of_nonneg_left (hB u ⟨hu, htu, hur.trans hr.2.2⟩) hL0)⟩)
        (fun _ ↦ (hxc r hr.1).sub (hyc r hr.1))
      simp only [hxy, sub_self, sub_zero] at hmvi
      have hrt : r - t ≤ δ := by linarith [hr.2.2]
      calc ‖x r - y r‖ ≤ L * B * (r - t) := hmvi
        _ ≤ L * B * δ := mul_le_mul_of_nonneg_left hrt (mul_nonneg hL0 hB0)
        _ = (L * δ) * B := by ring
        _ ≤ 1 / 2 * B := mul_le_mul_of_nonneg_right hLδ hB0
        _ = B / 2 := by ring
  · intro t ht ht₀t hld hprev
    have := (T.isLeftDense_iff_nhdsWithin_Iio_neBot ht).mp hld
    have h1 : Tendsto x (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 (x t)) :=
      (hxc t ht).mono inter_subset_left
    have h2 : Tendsto y (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 (y t)) :=
      (hyc t ht).mono inter_subset_left
    have heq : x =ᶠ[𝓝[(T : Set ℝ) ∩ Iio t] t] y := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₀t), self_mem_nhdsWithin]
        with s hs hsT
      exact hprev s hsT.1 (le_of_lt hs) hsT.2
    exact tendsto_nhds_unique (Tendsto.congr' heq h1) h2

/-- **Theorem 8.20 (uniqueness, backward in time; Exercise 8.21)**: if `f` is locally Lipschitz
and regressive on `T^κ`, two solutions that agree at `t₀` agree for all `t ≤ t₀`. -/
theorem eq_of_isSolution_of_ge (hf : IsLocallyLipschitzFn T f) (hreg : IsRegressiveFn T f)
    (hx : IsSolution T f x) (hy : IsSolution T f y) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (h0 : x t₀ = y t₀) : ∀ t ∈ T, t ≤ t₀ → x t = y t := by
  have hxc := T.continuousOn_of_hasDeltaDerivAt hx
  have hyc := T.continuousOn_of_hasDeltaDerivAt hy
  refine T.induction_left ht₀ h0 ?_ ?_ ?_
  · intro t ht _ hls hxy
    have hρ := T.sigma_rho_of_isLeftScattered hls
    have hρT : T.ρ t ∈ T := T.rho_mem ht
    have hk : T.ρ t ∈ T.kappa := T.mem_kappa_of_lt hρT ht hls.rho_lt
    exact eq_of_hasDeltaDerivAt_of_isRegressiveFnAt (hreg _ hk) hρT (hx _ hk) (hy _ hk)
      (by rw [hρ]; exact hxy)
  · intro t ht _ _ hxy
    obtain ⟨δ, hδ, L, hL0, hLδ, C, hloc⟩ := exists_local_lipschitz_bound hf hx hy ht hxy
    refine ⟨δ, hδ, fun s hs hst hsδ ↦ ?_⟩
    let P : Set ℝ := {r | r ∈ T ∧ t - δ < r ∧ r ≤ t}
    have hP : ∀ r ∈ P, |r - t| < δ := fun r hr ↦ by
      rw [abs_of_nonpos (sub_nonpos.2 hr.2.2)]; linarith [hr.2.1]
    have hz := le_zero_of_halving (P := P) (N := fun r ↦ ‖x r - y r‖) (C := C)
      (fun r hr ↦ (hloc r hr.1 (hP r hr)).1) (fun B hB r hr ↦ ?_) s ⟨hs, hst, hsδ.le⟩
    · exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)
    · have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t ⟨ht, by linarith, le_rfl⟩)
      have hmvi := T.norm_sub_le_of_hasDeltaDerivAt (f := fun r ↦ x r - y r) (M := L * B) hr.1
        ht hr.2.2 (fun u hu hru hut ↦ ⟨_,
          (hx u (T.mem_kappa_of_lt hu ht hut)).sub (hy u (T.mem_kappa_of_lt hu ht hut)),
          (hloc u hu (hP u ⟨hu, by linarith [hr.2.1], hut.le⟩)).2.trans
            (mul_le_mul_of_nonneg_left (hB u ⟨hu, by linarith [hr.2.1], hut.le⟩) hL0)⟩)
        (fun _ ↦ (hxc t ht).sub (hyc t ht))
      simp only [hxy, sub_self, zero_sub, norm_neg] at hmvi
      have hrt : t - r ≤ δ := by linarith [hr.2.1]
      calc ‖x r - y r‖ ≤ L * B * (t - r) := hmvi
        _ ≤ L * B * δ := mul_le_mul_of_nonneg_left hrt (mul_nonneg hL0 hB0)
        _ = (L * δ) * B := by ring
        _ ≤ 1 / 2 * B := mul_le_mul_of_nonneg_right hLδ hB0
        _ = B / 2 := by ring
  · intro t ht htt₀ hrd hnext
    have := (T.isRightDense_iff_nhdsWithin_Ioi_neBot ht).mp hrd
    have h1 : Tendsto x (𝓝[(T : Set ℝ) ∩ Ioi t] t) (𝓝 (x t)) :=
      (hxc t ht).mono inter_subset_left
    have h2 : Tendsto y (𝓝[(T : Set ℝ) ∩ Ioi t] t) (𝓝 (y t)) :=
      (hyc t ht).mono inter_subset_left
    have heq : x =ᶠ[𝓝[(T : Set ℝ) ∩ Ioi t] t] y := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htt₀), self_mem_nhdsWithin]
        with s hs hsT
      exact hnext s hsT.1 hsT.2 (le_of_lt hs)
    exact tendsto_nhds_unique (Tendsto.congr' heq h1) h2

/-- **Theorem 8.20 (uniqueness)**: if `f` is locally Lipschitz and regressive on `T^κ`, two
solutions of `x^Δ = f(t, x)` on `T` that agree at one point agree on all of `T`. Applied to the
time scale `J ∩ T` of an interval `J`, this is the uniqueness of solutions on intervals used to
define the maximal solution. -/
theorem eqOn_of_isSolution (hf : IsLocallyLipschitzFn T f) (hreg : IsRegressiveFn T f)
    (hx : IsSolution T f x) (hy : IsSolution T f y) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (h0 : x t₀ = y t₀) : ∀ t ∈ T, x t = y t := fun t ht ↦ by
  rcases le_total t₀ t with h | h
  · exact eq_of_isSolution_of_le hf hx hy ht₀ h0 t ht h
  · exact eq_of_isSolution_of_ge hf hreg hx hy ht₀ h0 t ht h

end Global

end TimeScale.Nonlinear
