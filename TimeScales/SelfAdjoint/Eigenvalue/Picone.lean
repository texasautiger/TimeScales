/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.Eigenvalue.Basic

/-!
# Picone's identity for eigenvalue problems (Bohner & Peterson, Theorems 4.101 and 4.102)

For `α ∈ ℝ` the book writes `α† = 1/α` if `α ≠ 0` and `α† = 0` if `α = 0`; this is Lean's
`α⁻¹`.

## Main statements

* `TimeScale.SelfAdjoint.SLProblem.picone` (Theorem 4.101).
* `TimeScale.SelfAdjoint.SLProblem.extended_picone` (Theorem 4.102, extended Picone identity), and
  its
  inequality form `TimeScale.SelfAdjoint.SLProblem.extended_picone_le`.

## Implementation notes

* Theorem 4.101 (rebuilt from the last lines of its proof): if `x` solves `L(x) + λx^σ = 0`,
  `y ∈ 𝔻`, and `x(t) = 0 ⇒ y(t) = 0`, `x(σ(t)) = 0 ⇒ y(σ(t)) = 0`, then at `t ∈ T^{κ²}`
  `[y x† W(y, x)]^Δ = -y^σ {L(y) + λy^σ} - (x x^σ)† W²(y, x)`. The book's range `[ρ(a), ρ(b)]`
  is replaced by `T^{κ²}`, which contains `[ρ(a), b)`: at `t = b = ρ(b)` the second derivatives
  need not exist.
* Theorem 4.102 asks that `(x x^σ)† W²(X, x)` be rd-continuous on `[ρ(a), b)`, so that its
  integral is linked to the derivative of Picone's identity; the book is silent on this. The
  inequality form `extended_picone_le` assumes instead that `W(X, x) = 0` at the nodes of `x`
  (so the integrand is `≥ 0`), which is all that Theorems 4.103–4.108 use.
* Theorem 4.102: the boundary term `𝒯` is lost in the text extract. From the proof,
  `𝒯(t) = X(t) x†(t) W(X, x)(t) + W(x̂, y)(t)`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

namespace SLProblem

variable {T : TimeScale} (P : SLProblem T)

/-- The Wronskian of `y ∈ 𝔻` and a solution `x` of `L(x) + λx^σ = 0`:
`W(y, x)^Δ = -x^σ {L(y) + λy^σ}` on `T^{κ²}`. -/
theorem hasDeltaDerivAt_wronskian {lam : ℝ} {x y : ℝ → ℝ}
    (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) (hy : IsInD T 1 y) {t : ℝ}
    (ht : t ∈ kappa2 T) :
    T.HasDeltaDerivAt (wronskian T y x)
      (-(x (T.σ t) * (L T 1 P.q y t + lam * y (T.σ t)))) t := by
  have h := lagrange_identity (q := P.q) hy hx.1 ht
  have e : lagrangeBracket T 1 y x = wronskian T y x := funext fun s ↦ by simp [lagrangeBracket]
  rw [e] at h
  have hL := hx.2 t ht
  simp only [L, Pi.zero_apply] at hL h ⊢
  convert h using 1
  linear_combination (-(y (T.σ t))) * hL

/-- Mean value estimate: `|f(s) - f(t) - c (s - t)| ≤ M |s - t|` if `|f^Δ - c| ≤ M` between
`s` and `t`. -/
theorem abs_sub_sub_le {f : ℝ → ℝ} (hf : IsInD T 1 f) {c M t s : ℝ} (ht : t ∈ T) (hs : s ∈ T)
    (hb : ∀ r ∈ T, min s t ≤ r → r < max s t → |T.deltaDeriv f r - c| ≤ M) :
    |f s - f t - c * (s - t)| ≤ M * |s - t| := by
  have hg : ∀ {u v : ℝ}, u ∈ T → v ∈ T → u ≤ v →
      (∀ r ∈ T, u ≤ r → r < v → |T.deltaDeriv f r - c| ≤ M) →
      |(f v - c * v) - (f u - c * u)| ≤ M * (v - u) := fun {u v} hu hv huv hb' ↦ by
    have := T.norm_sub_le_of_hasDeltaDerivAt (f := fun r ↦ f r - c * r) hu hv huv
      (fun r hr h1 h2 ↦ ⟨_, ((hf.1 r (T.mem_kappa_of_lt hr hv h2)).hasDeltaDerivAt).sub
        ((hasDeltaDerivAt_id T r).const_mul c), by
          rw [Real.norm_eq_abs, mul_one]; exact hb' r hr h1 h2⟩)
      (fun _ ↦ (hf.continuousOn v hv).sub (continuousWithinAt_const.mul continuousWithinAt_id))
    simpa only [Real.norm_eq_abs] using this
  rcases le_total s t with h | h
  · have := hg hs ht h (by simpa [min_eq_left h, max_eq_right h] using hb)
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    rw [show f s - f t - c * (s - t) = -((f t - c * t) - (f s - c * s)) by ring, abs_neg]
    linarith
  · have := hg ht hs h (by simpa [min_eq_right h, max_eq_left h] using hb)
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    rw [show f s - f t - c * (s - t) = (f s - c * s) - (f t - c * t) by ring]
    exact this

/-- Near a simple zero `t` of `x` with `y(t) = 0`, the quotient `y x†` is bounded. -/
theorem eventually_abs_mul_inv_le {x y : ℝ → ℝ} (hx : IsInD T 1 x) (hy : IsInD T 1 y) {t : ℝ}
    (ht : t ∈ T.kappa) (hx0 : x t = 0) (hy0 : y t = 0) (hd : T.deltaDeriv x t ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ s in 𝓝[(T : Set ℝ)] t, |y s * (x s)⁻¹| ≤ C := by
  have htT := T.kappa_subset ht
  have hdpos : 0 < |T.deltaDeriv x t| := abs_pos.2 hd
  set K := |T.deltaDeriv y t| + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_deltaDeriv hx ht) (|T.deltaDeriv x t| / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_deltaDeriv hy ht) 1 one_pos
  refine ⟨2 * K / |T.deltaDeriv x t|, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t (lt_min hδ₁ hδ₂))] with s hs hst
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hst
  have hr : ∀ r, min s t ≤ r → r < max s t → |r - t| < δ₁ ∧ |r - t| < δ₂ := by
    intro r hr1 hr2
    simp only [abs_lt] at hst
    have e1 := lt_min (show t - δ₁ < s by linarith [hst.1.1]) (show t - δ₁ < t by linarith)
    have e2 := lt_min (show t - δ₂ < s by linarith [hst.2.1]) (show t - δ₂ < t by linarith)
    have e3 := max_lt (show s < t + δ₁ by linarith [hst.1.2]) (show t < t + δ₁ by linarith)
    have e4 := max_lt (show s < t + δ₂ by linarith [hst.2.2]) (show t < t + δ₂ by linarith)
    exact ⟨by rw [abs_lt]; constructor <;> linarith, by rw [abs_lt]; constructor <;> linarith⟩
  have ex := abs_sub_sub_le hx htT hs (c := T.deltaDeriv x t) (M := |T.deltaDeriv x t| / 2)
    fun r hrT hr1 hr2 ↦ by
      have := h1 hrT (by rw [Real.dist_eq]; exact (hr r hr1 hr2).1)
      rw [Real.dist_eq] at this; exact this.le
  have ey := abs_sub_sub_le hy htT hs (c := 0) (M := K)
    fun r hrT hr1 hr2 ↦ by
      have := h2 hrT (by rw [Real.dist_eq]; exact (hr r hr1 hr2).2)
      rw [Real.dist_eq] at this
      rw [sub_zero]
      calc |T.deltaDeriv y r| = |(T.deltaDeriv y r - T.deltaDeriv y t) + T.deltaDeriv y t| := by
            ring_nf
        _ ≤ |T.deltaDeriv y r - T.deltaDeriv y t| + |T.deltaDeriv y t| := abs_add_le _ _
        _ ≤ K := by rw [hK]; linarith
  rw [hx0, sub_zero] at ex
  rw [hy0, sub_zero, zero_mul, sub_zero] at ey
  by_cases hxs : x s = 0
  · rw [hxs, inv_zero, mul_zero, abs_zero]; positivity
  · have hxs' : 0 < |x s| := abs_pos.2 hxs
    have hlow : |T.deltaDeriv x t| * |s - t| / 2 ≤ |x s| := by
      have := abs_sub_abs_le_abs_sub (T.deltaDeriv x t * (s - t)) (x s)
      rw [abs_sub_comm, abs_mul] at this
      linarith
    rw [abs_mul, abs_inv, ← div_eq_mul_inv, div_le_iff₀ hxs']
    calc |y s| ≤ K * |s - t| := ey
      _ = 2 * K / |T.deltaDeriv x t| * (|T.deltaDeriv x t| * |s - t| / 2) := by
          field_simp
      _ ≤ 2 * K / |T.deltaDeriv x t| * |x s| :=
          mul_le_mul_of_nonneg_left hlow (by positivity)

/-- The function `y x† W(y, x)` of Picone's identity is continuous at `t ∈ T^κ` if
`x(t) = 0 ⇒ y(t) = 0`. -/
theorem continuousWithinAt_picone {lam : ℝ} {x y : ℝ → ℝ}
    (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) (hy : IsInD T 1 y) {t : ℝ}
    (htk : t ∈ T.kappa) (hker : x t = 0 → y t = 0) :
    ContinuousWithinAt (fun s ↦ y s * (x s)⁻¹ * wronskian T y x s) (T : Set ℝ) t := by
  have htT : t ∈ T := T.kappa_subset htk
  have hWc : ContinuousWithinAt (wronskian T y x) (T : Set ℝ) t :=
    ((hy.continuousOn t htT).mul (continuousWithinAt_deltaDeriv hx.1 htk)).sub
      ((continuousWithinAt_deltaDeriv hy htk).mul (hx.1.continuousOn t htT))
  by_cases hxt : x t = 0
  · by_cases hx0 : ∀ s ∈ T, x s = 0
    · exact (continuousWithinAt_const (b := (0 : ℝ))).congr (fun s hs ↦ by simp [hx0 s hs])
        (by simp [hxt])
    push Not at hx0
    have hpos := sq_add_quasiDeriv_sq_pos (P.selfAdjointHyp lam) hx hx0 htk
    simp only [quasiDeriv] at hpos
    have hy0 := hker hxt
    have hd : T.deltaDeriv x t ≠ 0 := fun h' ↦ by rw [hxt, h'] at hpos; norm_num at hpos
    obtain ⟨C, -, hC⟩ := eventually_abs_mul_inv_le hx.1 hy htk hxt hy0 hd
    have hW0 : wronskian T y x t = 0 := by simp [wronskian, hxt, hy0]
    have hft : y t * (x t)⁻¹ * wronskian T y x t = 0 := by rw [hW0, mul_zero]
    rw [ContinuousWithinAt, hft]
    rw [ContinuousWithinAt, hW0] at hWc
    have hn := hWc.norm.const_mul C
    rw [norm_zero, mul_zero] at hn
    refine squeeze_zero_norm' ?_ hn
    filter_upwards [hC] with s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  · exact ((hy.continuousOn t htT).mul ((hx.1.continuousOn t htT).inv₀ hxt)).mul hWc

/-- **Theorem 4.101** (Picone's identity). -/
theorem picone {lam : ℝ} {x y : ℝ → ℝ} (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x)
    (hy : IsInD T 1 y) {t : ℝ} (ht : t ∈ kappa2 T)
    (hker : x t = 0 → y t = 0) (hkerσ : x (T.σ t) = 0 → y (T.σ t) = 0) :
    T.HasDeltaDerivAt (fun s ↦ y s * (x s)⁻¹ * wronskian T y x s)
      (-(y (T.σ t) * (L T 1 P.q y t + lam * y (T.σ t))) -
        (x t * x (T.σ t))⁻¹ * wronskian T y x t ^ 2) t := by
  have htk := ht.1
  have htT : t ∈ T := T.kappa_subset htk
  have hσT : T.σ t ∈ T := T.sigma_mem htT
  set M := L T 1 P.q y t + lam * y (T.σ t) with hM
  have hW := P.hasDeltaDerivAt_wronskian hx hy ht
  have hWt : wronskian T y x t = y t * T.deltaDeriv x t - T.deltaDeriv y t * x t := rfl
  have hWσ := wronskian_eq_sigma htk (hy.1 t htk) (hx.1.1 t htk)
  by_cases hx0 : ∀ s ∈ T, x s = 0
  · have hσ0 := hx0 _ hσT
    have := (hasDeltaDerivAt_const T (0 : ℝ) t).congr htT
      (g := fun s ↦ y s * (x s)⁻¹ * wronskian T y x s) fun s hs ↦ by simp [hx0 s hs]
    convert this using 1
    simp [hσ0, hkerσ hσ0]
  push Not at hx0
  have hpos := sq_add_quasiDeriv_sq_pos (P.selfAdjointHyp lam) hx hx0 htk
  simp only [quasiDeriv] at hpos
  by_cases hA : x t ≠ 0 ∧ x (T.σ t) ≠ 0
  · -- the generic case
    have h := (((hy.1 t htk).hasDeltaDerivAt.mul hW htT).div (hx.1.1 t htk).hasDeltaDerivAt
      htT hA.1 hA.2)
    convert h using 1
    · funext s; ring
    · rw [hWt]
      field_simp [hA.1, hA.2]
      ring
  rw [not_and_or, not_not, not_not] at hA
  rcases T.sigma_eq_self_or_isRightScattered htT with hσ | hrs
  · -- `t` right-dense: `x(t) = 0`
    have hx0' : x t = 0 := by
      rcases hA with h | h
      · exact h
      · rwa [hσ] at h
    have hy0 := hker hx0'
    have hd : T.deltaDeriv x t ≠ 0 := fun h ↦ by rw [hx0', h] at hpos; norm_num at hpos
    have hval : -(y (T.σ t) * M) - (x t * x (T.σ t))⁻¹ * wronskian T y x t ^ 2 = 0 := by
      simp [hσ, hx0', hy0]
    rw [hval, T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ, hasDerivWithinAt_iff_isLittleO]
    obtain ⟨C, -, hC⟩ := eventually_abs_mul_inv_le hx.1 hy htk hx0' hy0 hd
    have hO : (fun s ↦ y s * (x s)⁻¹) =O[𝓝[(T : Set ℝ)] t] (fun _ ↦ (1 : ℝ)) :=
      Asymptotics.IsBigO.of_bound C (hC.mono fun s h ↦ by simpa using h)
    have hW0 : wronskian T y x t = 0 := by rw [hWt, hx0', hy0]; ring
    have hW' : HasDerivWithinAt (wronskian T y x) 0 (T : Set ℝ) t := by
      rw [← T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ]
      convert hW using 1
      rw [hσ, hx0']; ring
    rw [hasDerivWithinAt_iff_isLittleO] at hW'
    have ho := hO.mul_isLittleO hW'
    simp only [hW0, sub_zero, smul_zero, one_mul] at ho
    simp only [hx0', hy0, inv_zero, mul_zero, zero_mul, sub_zero, smul_zero]
    simpa only [mul_assoc] using ho
  · -- `t` right-scattered
    rw [T.hasDeltaDerivAt_iff_of_isRightScattered hrs]
    have hμ : T.μ t ≠ 0 := hrs.mu_pos.ne'
    have hft : y t * (x t)⁻¹ * wronskian T y x t = 0 := by
      rcases hA with h | h
      · rw [h, inv_zero, mul_zero, zero_mul]
      · rw [hWσ, h, hkerσ h]; ring
    refine ⟨?_, ?_⟩
    · exact P.continuousWithinAt_picone hx hy htk hker
    · -- the value
      rw [hft, sub_zero, smul_eq_mul]
      by_cases hσ0 : x (T.σ t) = 0
      · simp [hσ0, hkerσ hσ0]
      · have hx0' : x t = 0 := hA.resolve_right hσ0
        have hy0 := hker hx0'
        have hWs := hW.apply_sigma htT
        rw [smul_eq_mul, hWt, hx0', hy0] at hWs
        rw [hWs, hx0']
        field_simp
        ring

/-! ### Theorem 4.102 -/

theorem isInD_sum {ι : Type*} (s : Finset ι) {y₀ : ℝ → ℝ} (hy₀ : IsInD T 1 y₀) {c : ι → ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i, IsInD T 1 (f i)) :
    IsInD T 1 (fun t ↦ ∑ i ∈ s, c i * f i t) ∧ ∀ t ∈ kappa2 T,
      L T 1 P.q (fun t ↦ ∑ i ∈ s, c i * f i t) t = ∑ i ∈ s, c i * L T 1 P.q (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : (fun t ↦ ∑ i ∈ (∅ : Finset ι), c i * f i t) = fun s ↦ 0 * y₀ s + 0 * y₀ s := by
      funext s; simp
    rw [e]
    refine ⟨hy₀.linear_comb hy₀ 0 0, fun t ht ↦ ?_⟩
    refine (L_linear_comb (q := P.q) hy₀ hy₀ 0 0 ht).trans ?_
    simp
  | insert j s hj ih =>
    have e : (fun t ↦ ∑ i ∈ insert j s, c i * f i t) =
        fun t ↦ c j * f j t + 1 * (fun t ↦ ∑ i ∈ s, c i * f i t) t := by
      funext t; rw [Finset.sum_insert hj, one_mul]
    rw [e]
    refine ⟨(hf j).linear_comb ih.1 (c j) 1, fun t ht ↦ ?_⟩
    refine (L_linear_comb (q := P.q) (hf j) ih.1 (c j) 1 ht).trans ?_
    rw [ih.2 t ht, Finset.sum_insert hj, one_mul]

omit P in
theorem isRdContinuous_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i, T.IsRdContinuous (f i)) : T.IsRdContinuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRdContinuous_const T (0 : ℝ)
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using (hf j).add ih

omit P in
theorem deltaIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i, T.IsRdContinuous (f i)) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.deltaIntegral (fun t ↦ ∑ i ∈ s, f i t) a b = ∑ i ∈ s, T.deltaIntegral (f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deltaIntegral]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [T.deltaIntegral_add (hf j) (isRdContinuous_sum s hf) ha hb, ih]

omit P in
theorem deltaIntegral_sum_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ) {f : ι → ℝ → ℝ}
    (hf : ∀ i, T.IsRdContinuous (f i)) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.deltaIntegral (fun t ↦ ∑ i ∈ s, c i * f i t) a b =
      ∑ i ∈ s, c i * T.deltaIntegral (f i) a b := by
  rw [deltaIntegral_sum s (fun i ↦ (hf i).const_mul (c i)) ha hb]
  simp only [T.deltaIntegral_const_mul]

/-- The algebraic part of Theorem 4.102: with `X = y + x̂`,
`⟨L(X) + λX^σ, X^σ⟩ = ⟨L(y) + λy^σ, y^σ⟩ + ∑ β_ν² (λ - ρ_ν) + W(x̂, y)(b) - W(x̂, y)(ρ(a))`,
where the left side is the integral of an rd-continuous `H`. -/
theorem inner_expand {k : ℕ} (lam : ℝ) {y : ℝ → ℝ} {xs : Fin k → ℝ → ℝ} {ρs βs : Fin k → ℝ}
    (hxs : ∀ i, IsSolution T 1 (fun t ↦ P.q t + ρs i) 0 (xs i)) (hy : IsInD T 1 y)
    (horth : ∀ i, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs i (T.σ t)) = 0)
    (hon : ∀ i j, P.inner (fun t ↦ xs i (T.σ t)) (fun t ↦ xs j (T.σ t)) =
      if i = j then 1 else 0) :
    IsInD T 1 (fun t ↦ y t + ∑ i, βs i * xs i t) ∧ ∃ H : ℝ → ℝ, T.IsRdContinuous H ∧
      (∀ t ∈ T, T.ρ P.a ≤ t → t < P.b →
        H t = (L T 1 P.q (fun t ↦ y t + ∑ i, βs i * xs i t) t +
          lam * (y (T.σ t) + ∑ i, βs i * xs i (T.σ t))) *
            (y (T.σ t) + ∑ i, βs i * xs i (T.σ t))) ∧
      T.deltaIntegral H (T.ρ P.a) P.b =
        P.inner (fun t ↦ L T 1 P.q y t + lam * y (T.σ t)) (fun t ↦ y (T.σ t)) +
          ∑ i, βs i ^ 2 * (lam - ρs i) +
            (wronskian T (fun t ↦ ∑ i, βs i * xs i t) y P.b -
              wronskian T (fun t ↦ ∑ i, βs i * xs i t) y (T.ρ P.a)) := by
  have hab : T.ρ P.a ≤ P.b := P.rho_a_lt_b.le
  have ha₀ := P.rho_a_mem
  have hbT := P.b_mem_T
  have hsum := P.isInD_sum Finset.univ hy (c := βs) (fun i ↦ (hxs i).1)
  have hX' := hy.linear_comb hsum.1 1 1
  have eX : (fun s ↦ 1 * y s + 1 * (fun t ↦ ∑ i, βs i * xs i t) s) =
      fun t ↦ y t + ∑ i, βs i * xs i t := by funext s; simp
  rw [eX] at hX'
  refine ⟨hX', ?_⟩
  obtain ⟨gy, hgy, hgy'⟩ := hy.4
  have rY : T.IsRdContinuous (fun t ↦ y (T.σ t)) := isRdContinuous_sigma hy.continuousOn
  have rXi : ∀ i, T.IsRdContinuous (fun t ↦ xs i (T.σ t)) :=
    fun i ↦ isRdContinuous_sigma (hxs i).1.continuousOn
  have rLY : T.IsRdContinuous (fun t ↦ gy t + P.q t * y (T.σ t)) :=
    hgy.add (P.rdContinuous_q.mul rY)
  have rXH : T.IsRdContinuous (fun t ↦ ∑ i, βs i * xs i (T.σ t)) :=
    isRdContinuous_sum _ fun i ↦ (rXi i).const_mul (βs i)
  have rS1 : T.IsRdContinuous (fun t ↦ ∑ i, (βs i * (lam - ρs i)) * xs i (T.σ t)) :=
    isRdContinuous_sum _ fun i ↦ (rXi i).const_mul _
  have hLy : ∀ t ∈ kappa2 T, L T 1 P.q y t = gy t + P.q t * y (T.σ t) := fun t ht ↦ by
    simp only [L, hgy' t ht]
  have hLxi : ∀ i, ∀ t ∈ kappa2 T, L T 1 P.q (xs i) t = -(ρs i * xs i (T.σ t)) :=
    fun i t ht ↦ by
      have h := (hxs i).2 t ht
      simp only [L, Pi.zero_apply] at h ⊢
      linarith
  have hLX : ∀ t ∈ kappa2 T, L T 1 P.q (fun t ↦ y t + ∑ i, βs i * xs i t) t +
      lam * (y (T.σ t) + ∑ i, βs i * xs i (T.σ t)) =
        (gy t + P.q t * y (T.σ t) + lam * y (T.σ t)) +
          ∑ i, (βs i * (lam - ρs i)) * xs i (T.σ t) := fun t ht ↦ by
    have h1 := L_linear_comb (q := P.q) hy hsum.1 1 1 ht
    rw [eX] at h1
    rw [h1, hsum.2 t ht, hLy t ht]
    simp only [fun i ↦ hLxi i t ht]
    have e : ∑ i, (βs i * (lam - ρs i)) * xs i (T.σ t) =
        ∑ i, βs i * -(ρs i * xs i (T.σ t)) + lam * ∑ i, βs i * xs i (T.σ t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e]; ring
  set A : ℝ → ℝ := fun t ↦ gy t + P.q t * y (T.σ t) + lam * y (T.σ t) with hA
  have rA : T.IsRdContinuous A := rLY.add (rY.const_mul lam)
  refine ⟨fun t ↦ (A t + ∑ i, (βs i * (lam - ρs i)) * xs i (T.σ t)) *
      (y (T.σ t) + ∑ i, βs i * xs i (T.σ t)), (rA.add rS1).mul (rY.add rXH),
    fun t ht hat htb ↦ by rw [hLX t (P.mem_kappa2_of_lt_b ht htb)], ?_⟩
  -- orthogonality relations as integrals
  have hYX : ∀ i, T.deltaIntegral (fun t ↦ xs i (T.σ t) * y (T.σ t)) (T.ρ P.a) P.b = 0 :=
    fun i ↦ by
      rw [← horth i]
      simp only [inner]
      congr 1; funext t; ring
  have hXX : ∀ i j, T.deltaIntegral (fun t ↦ xs i (T.σ t) * xs j (T.σ t)) (T.ρ P.a) P.b =
      if i = j then 1 else 0 := hon
  have hYXH : T.deltaIntegral (fun t ↦ y (T.σ t) * ∑ j, βs j * xs j (T.σ t)) (T.ρ P.a) P.b
      = 0 := by
    have e : (fun t ↦ y (T.σ t) * ∑ j, βs j * xs j (T.σ t)) =
        fun t ↦ ∑ j, βs j * (xs j (T.σ t) * y (T.σ t)) := by
      funext t; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e, deltaIntegral_sum_mul _ _ (fun j ↦ (rXi j).mul rY) ha₀ hbT]
    simp [hYX]
  have hS1Y : T.deltaIntegral (fun t ↦ (∑ i, (βs i * (lam - ρs i)) * xs i (T.σ t)) *
      y (T.σ t)) (T.ρ P.a) P.b = 0 := by
    have e : (fun t ↦ (∑ i, (βs i * (lam - ρs i)) * xs i (T.σ t)) * y (T.σ t)) =
        fun t ↦ ∑ i, (βs i * (lam - ρs i)) * (xs i (T.σ t) * y (T.σ t)) := by
      funext t; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e, deltaIntegral_sum_mul _ _ (fun j ↦ (rXi j).mul rY) ha₀ hbT]
    simp [hYX]
  have hXS : ∀ i, T.deltaIntegral (fun t ↦ xs i (T.σ t) * ∑ j, βs j * xs j (T.σ t))
      (T.ρ P.a) P.b = βs i := fun i ↦ by
    have e : (fun t ↦ xs i (T.σ t) * ∑ j, βs j * xs j (T.σ t)) =
        fun t ↦ ∑ j, βs j * (xs i (T.σ t) * xs j (T.σ t)) := by
      funext t; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e, deltaIntegral_sum_mul _ _ (fun j ↦ (rXi i).mul (rXi j)) ha₀ hbT]
    simp [hXX]
  have hS1S : T.deltaIntegral (fun t ↦ (∑ i, (βs i * (lam - ρs i)) * xs i (T.σ t)) *
      ∑ j, βs j * xs j (T.σ t)) (T.ρ P.a) P.b = ∑ i, βs i ^ 2 * (lam - ρs i) := by
    have e : (fun t ↦ (∑ i, (βs i * (lam - ρs i)) * xs i (T.σ t)) *
        ∑ j, βs j * xs j (T.σ t)) =
        fun t ↦ ∑ i, (βs i * (lam - ρs i)) * (xs i (T.σ t) * ∑ j, βs j * xs j (T.σ t)) := by
      funext t; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e, deltaIntegral_sum_mul _ _ (fun i ↦ (rXi i).mul rXH) ha₀ hbT]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hXS i]; ring
  -- the Green's theorem term
  have hyp : SelfAdjointHyp T 1 P.q :=
    { rdContinuous_p := isRdContinuous_const T 1
      rdContinuous_q := P.rdContinuous_q
      ne_zero := fun _ _ ↦ one_ne_zero
      rdContinuous_inv_p := by simpa using isRdContinuous_const T (1 : ℝ) }
  have hG := green_identity hyp hsum.1 hy ha₀ P.b_mem hab
    fun t ht hat htb ↦ P.mem_kappa2_of_lt_b ht htb
  have rG : T.IsRdContinuous (fun t ↦ (gy t + P.q t * y (T.σ t)) * ∑ j, βs j * xs j (T.σ t) +
      ∑ j, (βs j * ρs j) * (xs j (T.σ t) * y (T.σ t))) :=
    (rLY.mul rXH).add (isRdContinuous_sum _ fun j ↦ ((rXi j).mul rY).const_mul _)
  rw [deltaIntegral_congr_Ico hab (g := fun t ↦ (gy t + P.q t * y (T.σ t)) *
      ∑ j, βs j * xs j (T.σ t) + ∑ j, (βs j * ρs j) * (xs j (T.σ t) * y (T.σ t)))
    fun t ht hat htb ↦ by
      have ht2 := P.mem_kappa2_of_lt_b ht htb
      rw [hLy t ht2, hsum.2 t ht2]
      simp only [fun i ↦ hLxi i t ht2]
      have e : y (T.σ t) * ∑ i, βs i * -(ρs i * xs i (T.σ t)) =
          -∑ j, (βs j * ρs j) * (xs j (T.σ t) * y (T.σ t)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [e]; ring] at hG
  have hLYS : T.deltaIntegral (fun t ↦ (gy t + P.q t * y (T.σ t)) * ∑ j, βs j * xs j (T.σ t))
      (T.ρ P.a) P.b = wronskian T (fun t ↦ ∑ i, βs i * xs i t) y P.b -
        wronskian T (fun t ↦ ∑ i, βs i * xs i t) y (T.ρ P.a) := by
    have e : (fun t ↦ (gy t + P.q t * y (T.σ t)) * ∑ j, βs j * xs j (T.σ t)) =
        fun t ↦ ((gy t + P.q t * y (T.σ t)) * ∑ j, βs j * xs j (T.σ t) +
          ∑ j, (βs j * ρs j) * (xs j (T.σ t) * y (T.σ t))) -
            ∑ j, (βs j * ρs j) * (xs j (T.σ t) * y (T.σ t)) := by
      funext t; ring
    rw [e, T.deltaIntegral_sub rG (isRdContinuous_sum _ fun j ↦ ((rXi j).mul rY).const_mul _)
      ha₀ hbT, hG, deltaIntegral_sum_mul _ _ (fun j ↦ (rXi j).mul rY) ha₀ hbT]
    simp [hYX, lagrangeBracket]
  have hAY : T.deltaIntegral (fun t ↦ A t * y (T.σ t)) (T.ρ P.a) P.b =
      P.inner (fun t ↦ L T 1 P.q y t + lam * y (T.σ t)) (fun t ↦ y (T.σ t)) := by
    simp only [inner]
    refine deltaIntegral_congr_Ico hab fun t ht hat htb ↦ ?_
    rw [hLy t (P.mem_kappa2_of_lt_b ht htb)]
  -- split the integrand
  have e1 : (fun t ↦ (A t + ∑ i, (βs i * (lam - ρs i)) * xs i (T.σ t)) *
      (y (T.σ t) + ∑ i, βs i * xs i (T.σ t))) =
        fun t ↦ ((A t * y (T.σ t) + (gy t + P.q t * y (T.σ t)) * ∑ j, βs j * xs j (T.σ t)) +
          lam * (y (T.σ t) * ∑ j, βs j * xs j (T.σ t))) +
          ((∑ i, (βs i * (lam - ρs i)) * xs i (T.σ t)) * y (T.σ t) +
            (∑ i, (βs i * (lam - ρs i)) * xs i (T.σ t)) * ∑ j, βs j * xs j (T.σ t)) := by
    funext t
    simp only [hA]
    ring
  rw [e1, T.deltaIntegral_add (((rA.mul rY).add (rLY.mul rXH)).add ((rY.mul rXH).const_mul lam))
      ((rS1.mul rY).add (rS1.mul rXH)) ha₀ hbT,
    T.deltaIntegral_add ((rA.mul rY).add (rLY.mul rXH)) ((rY.mul rXH).const_mul lam) ha₀ hbT,
    T.deltaIntegral_add (rA.mul rY) (rLY.mul rXH) ha₀ hbT,
    T.deltaIntegral_add (rS1.mul rY) (rS1.mul rXH) ha₀ hbT, T.deltaIntegral_const_mul,
    hYXH, hS1Y, hS1S, hLYS, hAY]
  ring


/-- Integrated form of Picone's identity: with `Φ = y x† W(y, x) + ∫_{ρ(a)}^· H`, where `H` is an
rd-continuous version of `{L(y) + λy^σ} y^σ`, `Φ^Δ = -(x x^σ)† W²(y, x)` on `[ρ(a), b)`. -/
theorem picone_integral {lam : ℝ} {x y H : ℝ → ℝ}
    (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) (hy : IsInD T 1 y)
    (hker : ∀ t ∈ T, T.ρ P.a ≤ t → t ≤ P.b → x t = 0 → y t = 0)
    (hH : T.IsRdContinuous H)
    (hHe : ∀ t ∈ T, T.ρ P.a ≤ t → t < P.b →
      H t = (L T 1 P.q y t + lam * y (T.σ t)) * y (T.σ t)) :
    (∀ r ∈ T, T.ρ P.a ≤ r → r < P.b → T.HasDeltaDerivAt
      (fun s ↦ y s * (x s)⁻¹ * wronskian T y x s + T.deltaIntegral H (T.ρ P.a) s)
      (-((x r * x (T.σ r))⁻¹ * wronskian T y x r ^ 2)) r) ∧
    ContinuousWithinAt
      (fun s ↦ y s * (x s)⁻¹ * wronskian T y x s + T.deltaIntegral H (T.ρ P.a) s)
      (T : Set ℝ) P.b := by
  have ha₀ := P.rho_a_mem
  refine ⟨fun r hr har hrb ↦ ?_, ?_⟩
  · have hr2 := P.mem_kappa2_of_lt_b hr hrb
    have hσb : T.σ r ≤ P.b := T.sigma_le_of_lt P.b_mem_T hrb
    have h1 := P.picone hx hy hr2 (hker r hr har hrb.le)
      (hker _ (T.sigma_mem hr) (har.trans (T.le_sigma r)) hσb)
    have h2 := T.hasDeltaDerivAt_deltaIntegral hH ha₀ hr
    convert h1.add h2 using 1
    rw [hHe r hr har hrb]; ring
  · exact (P.continuousWithinAt_picone hx hy P.b_mem
      (hker _ P.b_mem_T P.rho_a_lt_b.le le_rfl)).add
      ((T.hasDeltaDerivAt_deltaIntegral hH ha₀ P.b_mem_T).continuousWithinAt P.b_mem_T)

/-- **Theorem 4.102** (extended Picone identity). Let `x` solve `L(x) + λx^σ = 0` and
`x_ν` solve `L(x_ν) + ρ_ν x_ν^σ = 0` (`ν < k`), with `x_ν^σ` orthonormal. Let `y ∈ 𝔻` with
`y^σ ⊥ x_ν^σ`, `x̂ = ∑ β_ν x_ν`, `X = y + x̂`, and `x(t) = 0 ⇒ X(t) = 0` on `[ρ(a), b]`. Then
`-⟨L(y) + λy^σ, y^σ⟩ = ∫_{ρ(a)}^b (x x^σ)† W²(X, x) Δt + ∑ β_ν² (λ - ρ_ν) + 𝒯(b) - 𝒯(ρ(a))`
with `𝒯 = bdry = X x† W(X, x) + W(x̂, y)`. The integrand is assumed to be rd-continuous on
`[ρ(a), b)` (implicit in the book); `extended_picone_le` needs no such assumption. -/
theorem extended_picone {k : ℕ} {lam : ℝ} {x y : ℝ → ℝ} {xs : Fin k → ℝ → ℝ}
    {ρs βs : Fin k → ℝ} (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x)
    (hxs : ∀ i, IsSolution T 1 (fun t ↦ P.q t + ρs i) 0 (xs i)) (hy : IsInD T 1 y)
    (horth : ∀ i, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs i (T.σ t)) = 0)
    (hon : ∀ i j, P.inner (fun t ↦ xs i (T.σ t)) (fun t ↦ xs j (T.σ t)) = if i = j then 1 else 0)
    (hker : ∀ t ∈ T, T.ρ P.a ≤ t → t ≤ P.b → x t = 0 →
      y t + ∑ i, βs i * xs i t = 0)
    (hg : ∃ G : ℝ → ℝ, T.IsRdContinuous G ∧ ∀ t ∈ T, T.ρ P.a ≤ t → t < P.b →
      G t = (x t * x (T.σ t))⁻¹ * wronskian T (fun s ↦ y s + ∑ i, βs i * xs i s) x t ^ 2) :
    let xh : ℝ → ℝ := fun t ↦ ∑ i, βs i * xs i t
    let X : ℝ → ℝ := fun t ↦ y t + xh t
    let bdry : ℝ → ℝ := fun t ↦ X t * (x t)⁻¹ * wronskian T X x t + wronskian T xh y t;
    -P.inner (fun t ↦ L T 1 P.q y t + lam * y (T.σ t)) (fun t ↦ y (T.σ t)) =
      T.deltaIntegral (fun t ↦ (x t * x (T.σ t))⁻¹ * wronskian T X x t ^ 2) (T.ρ P.a) P.b +
        ∑ i, βs i ^ 2 * (lam - ρs i) + bdry P.b - bdry (T.ρ P.a) := by
  dsimp only
  have hab : T.ρ P.a ≤ P.b := P.rho_a_lt_b.le
  have ha₀ := P.rho_a_mem
  have hbT := P.b_mem_T
  obtain ⟨hX, H, hH, hHe, hint⟩ := P.inner_expand lam (βs := βs) hxs hy horth hon
  obtain ⟨G, hG, hGe⟩ := hg
  obtain ⟨hd, hc⟩ := P.picone_integral hx hX hker hH hHe
  have hftc := deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico hG.neg ha₀ hbT hab
    (fun r hr h1 h2 ↦ by
      rw [hGe r hr h1 h2]; exact hd r hr h1 h2) hc
  simp only [T.deltaIntegral_neg, T.deltaIntegral_self, add_zero] at hftc
  rw [deltaIntegral_congr_Ico hab (g := G) fun t ht h1 h2 ↦ (hGe t ht h1 h2).symm]
  linarith

/-- **Theorem 4.102**, inequality form: if `W(X, x)` vanishes at the nodes of `x` in
`[ρ(a), b)` (the points `t` with `x(t) x(σ(t)) < 0`), then the integrand of Theorem 4.102 is
nonnegative and `-⟨L(y) + λy^σ, y^σ⟩ ≥ ∑ β_ν² (λ - ρ_ν) + 𝒯(b) - 𝒯(ρ(a))`. -/
theorem extended_picone_le {k : ℕ} {lam : ℝ} {x y : ℝ → ℝ} {xs : Fin k → ℝ → ℝ}
    {ρs βs : Fin k → ℝ} (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x)
    (hxs : ∀ i, IsSolution T 1 (fun t ↦ P.q t + ρs i) 0 (xs i)) (hy : IsInD T 1 y)
    (horth : ∀ i, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs i (T.σ t)) = 0)
    (hon : ∀ i j, P.inner (fun t ↦ xs i (T.σ t)) (fun t ↦ xs j (T.σ t)) = if i = j then 1 else 0)
    (hker : ∀ t ∈ T, T.ρ P.a ≤ t → t ≤ P.b → x t = 0 →
      y t + ∑ i, βs i * xs i t = 0)
    (hnode : ∀ t ∈ T, T.ρ P.a ≤ t → t < P.b → x t * x (T.σ t) < 0 →
      wronskian T (fun s ↦ y s + ∑ i, βs i * xs i s) x t = 0) :
    let xh : ℝ → ℝ := fun t ↦ ∑ i, βs i * xs i t
    let X : ℝ → ℝ := fun t ↦ y t + xh t
    let bdry : ℝ → ℝ := fun t ↦ X t * (x t)⁻¹ * wronskian T X x t + wronskian T xh y t;
    ∑ i, βs i ^ 2 * (lam - ρs i) + bdry P.b - bdry (T.ρ P.a) ≤
      -P.inner (fun t ↦ L T 1 P.q y t + lam * y (T.σ t)) (fun t ↦ y (T.σ t)) := by
  dsimp only
  have hab : T.ρ P.a ≤ P.b := P.rho_a_lt_b.le
  have ha₀ := P.rho_a_mem
  have hbT := P.b_mem_T
  obtain ⟨hX, H, hH, hHe, hint⟩ := P.inner_expand lam (βs := βs) hxs hy horth hon
  obtain ⟨hd, hc⟩ := P.picone_integral hx hX hker hH hHe
  have hle := le_of_hasDeltaDerivAt_nonpos ha₀ hbT hab (fun r hr h1 h2 ↦ ⟨hd r hr h1 h2, by
    by_cases hneg : x r * x (T.σ r) < 0
    · rw [hnode r hr h1 h2 hneg]; simp
    · exact neg_nonpos.2 (mul_nonneg (inv_nonneg.2 (not_lt.1 hneg)) (sq_nonneg _))⟩) hc
  simp only [T.deltaIntegral_self, add_zero] at hle
  linarith

end SLProblem

end TimeScale.SelfAdjoint
