/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Inequalities.Lyapunov
public import TimeScales.SelfAdjoint.Disconjugacy

/-!
# Lyapunov-type disconjugacy criterion (Bohner & Peterson, Theorem 6.40)

## Main statements

* `TimeScale.Inequalities.deltaIntegral_eq_sum_pieces`: the `Δ`-integral of a function that
  agrees with an rd-continuous function on each piece of a partition is the sum of the pieces.
* `TimeScale.Inequalities.sq_sub_le_mul_deltaIntegral_of_piecewise` (Lemma 6.37 for piecewise
  `C¹_rd` functions): `(u(s) - u(r))² ≤ (s - r) ∫_r^s (u^Δ)² Δt`.
* `TimeScale.Inequalities.disconjugate_of_deltaIntegral_lt` (Theorem 6.40): if `q ≥ 0` and
  `∫_a^b q Δt < (b - a)/f(d)`, then `x^ΔΔ + q x^σ = 0` is disconjugate on `[a, b]`.

## Implementation notes

Theorem 6.40 goes through Jacobi's condition (Theorem 4.57,
`TimeScale.SelfAdjoint.disconjugate_of_posDefOn`), whose admissible class consists of piecewise
`C¹_rd` functions. The right endpoint is therefore written `σ²(b₀)` with `b₀ ∈ T^{κ²}`, as in
Chapter 4. Lemma 6.37 is extended to piecewise `C¹_rd` functions by splitting `[r, s]` along the
partition (clamped to `[r, s]`) and applying the finite Cauchy–Schwarz inequality.
-/

@[expose] public section

open Set Finset MeasureTheory TimeScale.SelfAdjoint

namespace TimeScale.Inequalities

variable {T : TimeScale}

/-- If `H` agrees on each `[τᵢ, τᵢ₊₁)` with an rd-continuous `Fᵢ`, then `H` is `Δ`-integrable on
`[τ₀, τₙ)` and `∫_{τ₀}^{τₙ} H = ∑ᵢ ∫_{τᵢ}^{τᵢ₊₁} Fᵢ`. -/
theorem deltaIntegral_eq_sum_pieces {H : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {τ : ℕ → ℝ} :
    ∀ n : ℕ, (∀ i ≤ n, τ i ∈ T) → (∀ i < n, τ i ≤ τ (i + 1)) →
      (∀ i < n, T.IsRdContinuous (F i)) →
      (∀ i < n, ∀ t ∈ T, τ i ≤ t → t < τ (i + 1) → H t = F i t) →
      τ 0 ≤ τ n ∧ IntegrableOn H (Ico (τ 0) (τ n)) T.deltaMeasure ∧
        T.deltaIntegral H (τ 0) (τ n) =
          ∑ i ∈ range n, T.deltaIntegral (F i) (τ i) (τ (i + 1)) := by
  intro n
  induction n with
  | zero => intro _ _ _ _; simp [TimeScale.deltaIntegral_self]
  | succ n ih =>
    intro hτT hmono hF hH
    obtain ⟨h0n, hint, heq⟩ := ih (fun i hi ↦ hτT i (by omega)) (fun i hi ↦ hmono i (by omega))
      (fun i hi ↦ hF i (by omega)) (fun i hi ↦ hH i (by omega))
    have hn := hmono n (by omega)
    obtain ⟨hint2, heq2⟩ := deltaIntegral_congr_Ico_ae (hτT n (by omega)) (hτT (n + 1) le_rfl)
      hn (hF n (by omega)) (S := ∅) measure_empty
      (fun t ht h1 h2 _ ↦ hH n (by omega) t ht h1 h2)
    obtain ⟨hint', hadd⟩ := deltaIntegral_add_adjacent_of_integrableOn h0n hn hint hint2
    refine ⟨h0n.trans hn, hint', ?_⟩
    rw [← hadd, heq, heq2, sum_range_succ]

/-- `max r (min x s)`, the clamp of `x` to `[r, s]`. -/
private theorem clamp_cases (r s x : ℝ) :
    max r (min x s) = r ∨ max r (min x s) = x ∨ max r (min x s) = s := by
  rcases le_total x s with h | h
  · rw [min_eq_left h]
    rcases le_total r x with h' | h'
    · exact Or.inr (Or.inl (max_eq_right h'))
    · exact Or.inl (max_eq_left h')
  · rw [min_eq_right h]
    rcases le_total r s with h' | h'
    · exact Or.inr (Or.inr (max_eq_right h'))
    · exact Or.inl (max_eq_left h')

/-- Splitting a piecewise `C¹_rd` function along its partition clamped to `[r, s]`. -/
private theorem piecewise_clamp {u u' : ℝ → ℝ} {α β : ℝ} (hu : IsPiecewiseC1rd T u u' α β)
    {r s : ℝ} (hr : r ∈ T) (hs : s ∈ T) (hαr : α ≤ r) (hrs : r ≤ s) (hsβ : s ≤ β) :
    ∃ (n : ℕ) (τ : ℕ → ℝ) (v v' : ℕ → ℝ → ℝ), τ 0 = r ∧ τ n = s ∧ (∀ i ≤ n, τ i ∈ T) ∧
      (∀ i < n, τ i ≤ τ (i + 1)) ∧
      ∀ i < n, T.IsRdContinuous (v' i) ∧ (∀ t ∈ T.kappa, T.HasDeltaDerivAt (v i) (v' i t) t) ∧
        (τ i < τ (i + 1) → ∀ t ∈ T, τ i ≤ t → t ≤ τ (i + 1) → u t = v i t) ∧
        (∀ t ∈ T, τ i ≤ t → t < τ (i + 1) → u' t = v' i t) := by
  obtain ⟨n, τ, v, v', hτ0, hτn, hτT, hmono, hpc⟩ := hu
  refine ⟨n, fun i ↦ max r (min (τ i) s), v, v', ?_, ?_, ?_, ?_, fun i hi ↦ ?_⟩
  · simp only [hτ0, min_eq_left (hαr.trans hrs), max_eq_left hαr]
  · simp only [hτn, min_eq_right hsβ, max_eq_right hrs]
  · intro i hi
    dsimp only
    rcases clamp_cases r s (τ i) with h | h | h <;> rw [h]
    exacts [hr, hτT i hi, hs]
  · intro i hi
    exact max_le_max le_rfl (min_le_min (hmono i hi) le_rfl)
  obtain ⟨hv'rd, hv, hu, hu'⟩ := hpc i hi
  refine ⟨hv'rd, hv, fun hlt t ht h1 h2 ↦ hu t ht ?_ ?_, fun t ht h1 h2 ↦ hu' t ht ?_ ?_⟩
  · dsimp only at hlt h1
    rcases le_total (τ i) s with h | h
    · rw [min_eq_left h] at h1; exact (le_max_right _ _).trans h1
    · exfalso
      rw [min_eq_right h, max_eq_right hrs] at hlt
      exact absurd hlt (not_lt.mpr (max_le hrs (min_le_right _ _)))
  · dsimp only at hlt h2
    have hr' : r < max r (min (τ (i + 1)) s) := (le_max_left _ _).trans_lt hlt
    rcases lt_max_iff.mp hr' with h | h
    · exact absurd h (lt_irrefl r)
    · rw [max_eq_right h.le] at h2
      exact h2.trans (min_le_left _ _)
  · dsimp only at h1 h2
    rcases le_total (τ i) s with h | h
    · rw [min_eq_left h] at h1; exact (le_max_right _ _).trans h1
    · rw [min_eq_right h] at h1
      have : t < s := h2.trans_le (max_le hrs (min_le_right _ _))
      linarith [(le_max_right r s).trans h1]
  · dsimp only at h1 h2
    have hrt : r ≤ t := (le_max_left _ _).trans h1
    rcases lt_max_iff.mp h2 with h | h
    · linarith
    · exact h.trans_le (min_le_left _ _)

/-- Lemma 6.37 for a `C¹_rd` function: `(v(b) - v(a))² ≤ (b - a) ∫_a^b (v^Δ)² Δt`. -/
theorem sq_sub_le_mul_deltaIntegral {v v' : ℝ → ℝ} (hv' : T.IsRdContinuous v')
    (hv : ∀ t ∈ T.kappa, T.HasDeltaDerivAt v (v' t) t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) :
    (v b - v a) ^ 2 ≤ (b - a) * T.deltaIntegral (fun t ↦ v' t ^ 2) a b := by
  have h1 := abs_sub_le_deltaIntegral hv' hv ha hb hab
  have h2 := deltaIntegral_abs_sq_le hv' ha hb hab
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans h2

/-- **Lemma 6.37** for piecewise `C¹_rd` functions. If `u ∈ C¹_prd([α, β])` with derivative `u'`
and `α ≤ r ≤ s ≤ β` in `T`, then `(u^Δ)²` is `Δ`-integrable on `[r, s)` and
`(u(s) - u(r))² ≤ (s - r) ∫_r^s (u^Δ)² Δt`. -/
theorem sq_sub_le_mul_deltaIntegral_of_piecewise {u u' : ℝ → ℝ} {α β : ℝ}
    (hu : IsPiecewiseC1rd T u u' α β) {r s : ℝ} (hr : r ∈ T) (hs : s ∈ T) (hαr : α ≤ r)
    (hrs : r ≤ s) (hsβ : s ≤ β) :
    IntegrableOn (fun t ↦ u' t ^ 2) (Ico r s) T.deltaMeasure ∧
      (u s - u r) ^ 2 ≤ (s - r) * T.deltaIntegral (fun t ↦ u' t ^ 2) r s := by
  obtain ⟨n, τ, v, v', h0, hn, hτT, hmono, hpc⟩ := piecewise_clamp hu hr hs hαr hrs hsβ
  obtain ⟨-, hint, heq⟩ := deltaIntegral_eq_sum_pieces (H := fun t ↦ u' t ^ 2)
    (F := fun i t ↦ v' i t ^ 2) n hτT hmono (fun i hi ↦ (hpc i hi).1.pow 2)
    (fun i hi t ht h1 h2 ↦ by rw [(hpc i hi).2.2.2 t ht h1 h2])
  rw [h0, hn] at hint heq
  refine ⟨hint, ?_⟩
  have hL : ∑ i ∈ range n, (τ (i + 1) - τ i) = s - r := by
    rw [sum_range_sub τ, hn, h0]
  have hD : ∑ i ∈ range n, (u (τ (i + 1)) - u (τ i)) = u s - u r := by
    rw [sum_range_sub (fun i ↦ u (τ i)), hn, h0]
  rw [heq, ← hL, ← hD]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i hi ↦ by
      linarith [hmono i (mem_range.mp hi)])
    (fun i hi ↦ deltaIntegral_nonneg ((hpc i (mem_range.mp hi)).1.pow 2)
      (hτT i (mem_range.mp hi).le) (hτT (i + 1) (mem_range.mp hi)) (hmono i (mem_range.mp hi))
      fun _ _ ↦ sq_nonneg _) fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  obtain ⟨hv'rd, hv, hu, -⟩ := hpc i hi'
  rcases (hmono i hi').lt_or_eq with hlt | heq'
  · have hTi := hτT i hi'.le
    have hTi1 := hτT (i + 1) hi'
    rw [hu hlt _ hTi le_rfl hlt.le, hu hlt _ hTi1 hlt.le le_rfl]
    exact sq_sub_le_mul_deltaIntegral hv'rd hv hTi hTi1 hlt.le
  · rw [heq']; simp

/-- Monotone chains: `τ i ≤ τ j` for `i ≤ j ≤ n`. -/
theorem chain_le {τ : ℕ → ℝ} {n : ℕ} (hmono : ∀ i < n, τ i ≤ τ (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hjn : j ≤ n) : τ i ≤ τ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (hmono j (by omega))

/-- A piecewise `C¹_rd` function is continuous on `T ∩ [α, β]`. -/
theorem IsPiecewiseC1rd.continuousOn {u u' : ℝ → ℝ} {α β : ℝ}
    (hu : IsPiecewiseC1rd T u u' α β) : ContinuousOn u ((T : Set ℝ) ∩ Icc α β) := by
  obtain ⟨n, τ, v, v', hτ0, hτn, hτT, hmono, hpc⟩ := hu
  rw [← hτ0, ← hτn]
  have key : ∀ k ≤ n, ContinuousOn u ((T : Set ℝ) ∩ Icc (τ 0) (τ k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine (continuousOn_singleton u (τ 0)).mono ?_
      rintro t ⟨-, h1, h2⟩
      exact le_antisymm h2 h1
    | succ k ih =>
      intro hk
      obtain ⟨-, hv, hueq, -⟩ := hpc k (by omega)
      have hvc : ContinuousOn (v k) (T : Set ℝ) := T.continuousOn_of_hasDeltaDerivAt hv
      have h2 : ContinuousOn u ((T : Set ℝ) ∩ Icc (τ k) (τ (k + 1))) :=
        (hvc.mono inter_subset_left).congr fun t ⟨ht, h1, h2⟩ ↦ hueq t ht h1 h2
      refine ((ih (by omega)).union_of_isClosed h2 (T.isClosed.inter isClosed_Icc)
        (T.isClosed.inter isClosed_Icc)).mono ?_
      rintro t ⟨ht, h1, h2⟩
      rcases le_total t (τ k) with h | h
      · exact Or.inl ⟨ht, h1, h⟩
      · exact Or.inr ⟨ht, h, h2⟩
  exact key n le_rfl

/-- A `Δ`-integral of a function that is nonnegative on `[a, b) ∩ T` is nonnegative (no
integrability is needed). -/
theorem deltaIntegral_nonneg_of_forall {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ T, a ≤ t → t < b → 0 ≤ f t) : 0 ≤ T.deltaIntegral f a b := by
  rw [T.deltaIntegral_of_le f hab]
  refine setIntegral_nonneg_of_ae_restrict ?_
  filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure,
    ae_restrict_mem measurableSet_Ico] with t ht hI
  exact h t ht hI.1 hI.2

/-- For admissible `u` (piecewise `C¹_rd` on `[a, σ²(b₀)]`) the quadratic functional of
`x^ΔΔ + q x^σ = 0` splits as `ℱ(u) = ∫ (u^Δ)² - ∫ q (u^σ)²`. -/
theorem quadFunctional_one_eq {q u u' : ℝ → ℝ} (hq : T.IsRdContinuous q) {a b₀ : ℝ}
    (hpw : IsPiecewiseC1rd T u u' a (T.σ (T.σ b₀))) :
    quadFunctional T (fun _ ↦ 1) q a b₀ u u' =
      T.deltaIntegral (fun t ↦ u' t ^ 2) a (T.σ (T.σ b₀)) -
        T.deltaIntegral (fun t ↦ q t * u (T.σ t) ^ 2) a (T.σ (T.σ b₀)) := by
  obtain ⟨n, τ, v, v', hτ0, hτn, hτT, hmono, hpc⟩ := hpw
  have hvrd : ∀ i < n, T.IsRdContinuous (v i) := fun i hi ↦
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt (hpc i hi).2.1)
  have hσ : ∀ i < n, ∀ t ∈ T, τ i ≤ t → t < τ (i + 1) → u (T.σ t) = v i (T.σ t) :=
    fun i hi t ht h1 h2 ↦ (hpc i hi).2.2.1 _ (T.sigma_mem ht) (h1.trans (T.le_sigma t))
      (T.sigma_le_of_lt (hτT (i + 1) hi) h2)
  obtain ⟨-, -, hP⟩ := deltaIntegral_eq_sum_pieces (H := fun t ↦ u' t ^ 2)
    (F := fun i t ↦ v' i t ^ 2) n hτT hmono (fun i hi ↦ (hpc i hi).1.pow 2)
    (fun i hi t ht h1 h2 ↦ by rw [(hpc i hi).2.2.2 t ht h1 h2])
  obtain ⟨-, -, hQ⟩ := deltaIntegral_eq_sum_pieces (H := fun t ↦ q t * u (T.σ t) ^ 2)
    (F := fun i t ↦ q t * v i (T.σ t) ^ 2) n hτT hmono
    (fun i hi ↦ hq.mul ((hvrd i hi).sigmaComp.pow 2))
    (fun i hi t ht h1 h2 ↦ by rw [hσ i hi t ht h1 h2])
  obtain ⟨-, -, hF⟩ := deltaIntegral_eq_sum_pieces
    (H := fun t ↦ (fun _ ↦ (1 : ℝ)) t * u' t ^ 2 - q t * u (T.σ t) ^ 2)
    (F := fun i t ↦ v' i t ^ 2 - q t * v i (T.σ t) ^ 2) n hτT hmono
    (fun i hi ↦ ((hpc i hi).1.pow 2).sub (hq.mul ((hvrd i hi).sigmaComp.pow 2)))
    (fun i hi t ht h1 h2 ↦ by rw [(hpc i hi).2.2.2 t ht h1 h2, hσ i hi t ht h1 h2, one_mul])
  rw [hτ0, hτn] at hP hQ hF
  rw [quadFunctional, hF, hP, hQ, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  exact T.deltaIntegral_sub ((hpc i hi').1.pow 2) (hq.mul ((hvrd i hi').sigmaComp.pow 2))
    (hτT i hi'.le) (hτT (i + 1) hi')

/-- **Theorem 6.40** (sufficient condition for disconjugacy of (6.8)). Let `a ∈ T`,
`b₀ ∈ T^{κ²}`, `b = σ²(b₀)`, let `q ∈ C_rd` be nonnegative on `[a, b)`, and let `d ∈ T` be a
point closest to `(a + b)/2`. If `∫_a^b q Δt < (b - a)/((d - a)(b - d))`, then
`x^ΔΔ + q x^σ = 0` is disconjugate on `[a, b]`. -/
theorem disconjugate_of_deltaIntegral_lt {q : ℝ → ℝ} (hq : T.IsRdContinuous q) {a b₀ : ℝ}
    (ha : a ∈ T) (hb₀ : b₀ ∈ kappa2 T) (hab : a ≤ b₀)
    (hqnn : ∀ t ∈ T, a ≤ t → t < T.σ (T.σ b₀) → 0 ≤ q t) {d : ℝ}
    (hd : ∀ t ∈ T, |(a + T.σ (T.σ b₀)) / 2 - d| ≤ |(a + T.σ (T.σ b₀)) / 2 - t|)
    (hlt : T.deltaIntegral q a (T.σ (T.σ b₀)) <
      (T.σ (T.σ b₀) - a) / ((d - a) * (T.σ (T.σ b₀) - d))) :
    IsDisconjugateOn T (fun _ ↦ 1) q a (T.σ (T.σ b₀)) := by
  have hyp : SelfAdjointHyp T (fun _ ↦ 1) q :=
    ⟨isRdContinuous_const T 1, hq, fun _ _ ↦ one_ne_zero, by
      simpa using isRdContinuous_const T (1 : ℝ)⟩
  refine disconjugate_of_posDefOn hyp ha hb₀ fun u u' ⟨hpw, hua, huB⟩ ↦ ?_
  set B := T.σ (T.σ b₀) with hBdef
  have hb₀T : b₀ ∈ T := T.kappa_subset hb₀.1
  have hBT : B ∈ T := T.sigma_mem (T.sigma_mem hb₀T)
  have haB : a ≤ B := hab.trans ((T.le_sigma b₀).trans (T.le_sigma _))
  -- the maximum `M = u(c)²` of `u²` on `[a, B] ∩ T`
  have hK : IsCompact ((T : Set ℝ) ∩ Icc a B) := isCompact_Icc.inter_left T.isClosed
  obtain ⟨c, hc, hcmax⟩ := hK.exists_isMaxOn ⟨a, ha, le_rfl, haB⟩
    ((IsPiecewiseC1rd.continuousOn (T := T) hpw).pow 2)
  set M := u c ^ 2 with hMdef
  have hMmax : ∀ t ∈ (T : Set ℝ) ∩ Icc a B, u t ^ 2 ≤ M := fun t ht ↦ by
    have := hcmax ht
    simpa using this
  have hM0 : 0 ≤ M := sq_nonneg _
  -- split the functional along the partition
  obtain ⟨n, τ, v, v', hτ0, hτn, hτT, hmono, hpc⟩ := hpw
  have hτab : ∀ i ≤ n, a ≤ τ i ∧ τ i ≤ B := fun i hi ↦
    ⟨hτ0 ▸ chain_le hmono (Nat.zero_le i) hi, hτn ▸ chain_le hmono hi le_rfl⟩
  have hvrd : ∀ i < n, T.IsRdContinuous (v i) := fun i hi ↦
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt (hpc i hi).2.1)
  have hσpiece : ∀ i < n, ∀ t ∈ T, τ i ≤ t → t < τ (i + 1) →
      u (T.σ t) = v i (T.σ t) ∧ T.σ t ∈ (T : Set ℝ) ∩ Icc a B := fun i hi t ht h1 h2 ↦ by
    have hs1 : τ i ≤ T.σ t := h1.trans (T.le_sigma t)
    have hs2 : T.σ t ≤ τ (i + 1) := T.sigma_le_of_lt (hτT (i + 1) hi) h2
    exact ⟨(hpc i hi).2.2.1 _ (T.sigma_mem ht) hs1 hs2, T.sigma_mem ht,
      (hτab i hi.le).1.trans hs1, hs2.trans (hτab (i + 1) hi).2⟩
  obtain ⟨-, -, hQ⟩ := deltaIntegral_eq_sum_pieces (H := fun t ↦ q t * u (T.σ t) ^ 2)
    (F := fun i t ↦ q t * v i (T.σ t) ^ 2) n hτT hmono
    (fun i hi ↦ hq.mul ((hvrd i hi).sigmaComp.pow 2))
    (fun i hi t ht h1 h2 ↦ by rw [(hσpiece i hi t ht h1 h2).1])
  obtain ⟨-, -, hMq⟩ := deltaIntegral_eq_sum_pieces (H := fun t ↦ M * q t)
    (F := fun _ t ↦ M * q t) n hτT hmono (fun _ _ ↦ (isRdContinuous_const T M).mul hq)
    (fun _ _ _ _ _ _ ↦ rfl)
  rw [hτ0, hτn] at hQ hMq
  have hFeq := quadFunctional_one_eq (b₀ := b₀) hq ⟨n, τ, v, v', hτ0, hτn, hτT, hmono, hpc⟩
  have hP0 : 0 ≤ T.deltaIntegral (fun t ↦ u' t ^ 2) a B :=
    deltaIntegral_nonneg_of_forall haB fun _ _ _ _ ↦ sq_nonneg _
  have hQle : T.deltaIntegral (fun t ↦ q t * u (T.σ t) ^ 2) a B ≤
      M * T.deltaIntegral q a B := by
    rw [← T.deltaIntegral_const_mul, hQ, hMq]
    refine sum_le_sum fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    refine T.deltaIntegral_mono (hq.mul ((hvrd i hi').sigmaComp.pow 2))
      ((isRdContinuous_const T M).mul hq) (hτT i hi'.le) (hτT (i + 1) hi') (hmono i hi')
      fun t ⟨ht, h1, h2⟩ ↦ ?_
    obtain ⟨he, hmem⟩ := hσpiece i hi' t ht h1 h2
    have hqt : 0 ≤ q t := hqnn t ht ((hτab i hi'.le).1.trans h1)
      (h2.trans_le (hτab (i + 1) hi').2)
    change q t * v i (T.σ t) ^ 2 ≤ M * q t
    rw [← he, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hMmax _ hmem) hqt
  -- the Lyapunov estimate `∫_a^B (u^Δ)² ≥ M (B - a)/f(d)` when `M > 0`
  rcases hM0.eq_or_lt with hM | hMpos
  · have hu0 : ∀ t ∈ T, a ≤ t → t ≤ B → u t = 0 := fun t ht h1 h2 ↦ by
      have := hMmax t ⟨ht, h1, h2⟩
      rw [← hM] at this
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
    refine ⟨?_, fun _ ↦ hu0⟩
    rw [hFeq]
    have := hQle
    rw [← hM, zero_mul] at this
    linarith
  · have hc0 : u c ≠ 0 := fun h ↦ by rw [hMdef, h] at hMpos; simp at hMpos
    have hca : a < c := lt_of_le_of_ne hc.2.1 fun h ↦ hc0 (h ▸ hua)
    have hcB : c < B := lt_of_le_of_ne hc.2.2 fun h ↦ hc0 (h ▸ huB)
    have hpw : IsPiecewiseC1rd T u u' a B := ⟨n, τ, v, v', hτ0, hτn, hτT, hmono, hpc⟩
    obtain ⟨hi1, hl1⟩ := sq_sub_le_mul_deltaIntegral_of_piecewise hpw ha hc.1 le_rfl hca.le
      hcB.le
    obtain ⟨hi2, hl2⟩ := sq_sub_le_mul_deltaIntegral_of_piecewise hpw hc.1 hBT hca.le hcB.le
      le_rfl
    obtain ⟨-, hsplit⟩ := deltaIntegral_add_adjacent_of_integrableOn hca.le hcB.le hi1 hi2
    rw [hua, sub_zero] at hl1
    rw [huB, zero_sub, neg_sq] at hl2
    have hmax := lyapunov_point_max hd hc.1
    have hf : 0 < (c - a) * (B - c) := mul_pos (by linarith) (by linarith)
    have hfd : 0 < (d - a) * (B - d) := hf.trans_le hmax
    have hlow : M * ((B - a) / ((d - a) * (B - d))) ≤
        T.deltaIntegral (fun t ↦ u' t ^ 2) a B := by
      rw [← hsplit]
      have e1 : M / (c - a) ≤ T.deltaIntegral (fun t ↦ u' t ^ 2) a c := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have e2 : M / (B - c) ≤ T.deltaIntegral (fun t ↦ u' t ^ 2) c B := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have e3 : M * ((B - a) / ((d - a) * (B - d))) ≤ M / (c - a) + M / (B - c) := by
        have : M / (c - a) + M / (B - c) = M * ((B - a) / ((c - a) * (B - c))) := by
          field_simp
          ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith) hf hmax)
          hM0
      linarith
    have hpos : 0 < quadFunctional T (fun _ ↦ 1) q a b₀ u u' := by
      rw [hFeq]
      have := mul_lt_mul_of_pos_left hlt hMpos
      linarith
    exact ⟨hpos.le, fun h ↦ absurd h hpos.ne'⟩

end TimeScale.Inequalities
