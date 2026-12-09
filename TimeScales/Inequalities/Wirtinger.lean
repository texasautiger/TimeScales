/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Inequalities.Opial

/-!
# A Wirtinger type inequality (Bohner & Peterson, Theorem 6.33)

## Main statements

* `TimeScale.Inequalities.wirtinger` (Theorem 6.33): for `M > 0` with `M^Δ` of one sign and
  `y ∈ C¹_rd` with `y(a) = y(b) = 0`,
  `∫_a^b |M^Δ| (y^σ)² Δt ≤ ψ ∫_a^b (M M^σ / |M^Δ|) (y^Δ)² Δt`, with
  `ψ = (√K₁ + √(K₁ + K₂))²`, where `M/M^σ ≤ K₁` and `μ |M^Δ|/M^σ ≤ K₂` on `[a, b)`.

## Implementation notes

The book takes `K₁ = sup M/M^σ` and `K₂ = sup μ|M^Δ|/M^σ` over `[a, b]`; any upper bounds on
`[a, b)` give the same conclusion (and the book's constant is the case of the least bounds).
The book assumes `M` positive and strictly monotone with `M ∈ C¹_rd`, and its proof divides by
`|M^Δ|` after assuming "without loss of generality" that `M^Δ` has one sign. We assume what the
proof uses: `M > 0` on `[a, b]`, `M^Δ` nonzero of one sign on `[a, b)`, and `1/M^Δ ∈ C_rd` (so
that the weight `M M^σ/|M^Δ|` is rd-continuous). Strict monotonicity alone does not give
`M^Δ ≠ 0` (e.g. `M(t) = t³` at `0` on `T = ℝ`).

The proof replaces the Cauchy–Schwarz step of the book by the pointwise inequality
`2 M |y^Δ| |y^σ| ≤ λ (M M^σ/|M^Δ|) (y^Δ)² + (K₁/λ) |M^Δ| (y^σ)²` with the optimal
`λ = K₁ + √K₁ √(K₁ + K₂)`; this gives the same constant `ψ` and avoids square roots of
rd-continuous functions.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeScale.Inequalities

open TimeScale

variable {T : TimeScale}

/-- The constant `ψ = (√K₁ + √(K₁ + K₂))²` of Theorem 6.33. -/
noncomputable def wirtingerConst (K₁ K₂ : ℝ) : ℝ :=
  (Real.sqrt K₁ + Real.sqrt (K₁ + K₂)) ^ 2

/-- Pointwise inequality behind Theorem 6.33: for `M, Mσ, m, λ > 0` and `M/Mσ ≤ K₁`,
`2 M p q ≤ λ (M Mσ/m) p² + (K₁/λ) m q²`. -/
theorem wirtinger_pointwise {M Mσ m lam K₁ p q : ℝ} (hM : 0 < M) (hMσ : 0 < Mσ) (hm : 0 < m)
    (hl : 0 < lam) (hK : M / Mσ ≤ K₁) :
    2 * M * p * q ≤ lam * (M * Mσ / m) * p ^ 2 + K₁ / lam * m * q ^ 2 := by
  have hsq : 0 ≤ M / (lam * m * Mσ) * (lam * Mσ * p - m * q) ^ 2 := by positivity
  have hexp : M / (lam * m * Mσ) * (lam * Mσ * p - m * q) ^ 2 =
      lam * (M * Mσ / m) * p ^ 2 - 2 * M * p * q + M / Mσ / lam * m * q ^ 2 := by
    field_simp
    ring
  have h2 : M / Mσ / lam * m * q ^ 2 ≤ K₁ / lam * m * q ^ 2 := by
    gcongr
  linarith

/-- Pointwise bound in the proof of Theorem 6.33: with `y^σ = y + μ y^Δ`, `m = |M^Δ| > 0`,
`M/M^σ ≤ K₁` and `μ m/M^σ ≤ K₂`, for every `λ > 0`,
`|M (y + y^σ) y^Δ| ≤ (λ + K₂) (M M^σ/m) (y^Δ)² + (K₁/λ) m (y^σ)²`. -/
theorem wirtinger_pointwise_bound {M Mσ m μ y yσ y' K₁ K₂ lam : ℝ} (hM : 0 < M) (hMσ : 0 < Mσ)
    (hm : 0 < m) (hl : 0 < lam) (hμ0 : 0 ≤ μ) (hK₁ : M / Mσ ≤ K₁) (hK₂ : μ * m / Mσ ≤ K₂)
    (hσ : yσ = y + μ * y') :
    |M * ((y + yσ) * y')| ≤ (lam + K₂) * (M * Mσ / m * y' ^ 2) + K₁ / lam * (m * yσ ^ 2) := by
  have hpw := wirtinger_pointwise (p := |y'|) (q := |yσ|) hM hMσ hm hl hK₁
  have hμ : μ * M * y' ^ 2 ≤ K₂ * (M * Mσ / m * y' ^ 2) := by
    have hW : 0 ≤ M * Mσ / m * y' ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right hK₂ hW
    calc μ * M * y' ^ 2 = μ * m / Mσ * (M * Mσ / m * y' ^ 2) := by field_simp
      _ ≤ _ := this
  have hyt : y = yσ - μ * y' := by linarith
  have hD1t : |M * ((y + yσ) * y')| ≤ 2 * M * |y'| * |yσ| + μ * M * y' ^ 2 := by
    rw [hyt]
    have e : M * ((yσ - μ * y' + yσ) * y') = M * (2 * (y' * yσ) - μ * y' ^ 2) := by ring
    rw [e, abs_mul, abs_of_pos hM]
    have h1 := abs_sub (2 * (y' * yσ)) (μ * y' ^ 2)
    have h2 : |2 * (y' * yσ)| = 2 * (|y'| * |yσ|) := by rw [abs_mul, abs_mul, abs_two]
    have h3 : |μ * y' ^ 2| = μ * y' ^ 2 := abs_of_nonneg (mul_nonneg hμ0 (sq_nonneg _))
    rw [h2, h3] at h1
    nlinarith
  rw [sq_abs, sq_abs] at hpw
  nlinarith

/-- The final step of Theorem 6.33: if `A ≤ (λ + K₂) B + (K₁/λ) A` for every `λ > 0`, then
`A ≤ (√K₁ + √(K₁ + K₂))² B`. -/
theorem le_wirtingerConst_mul {A B K₁ K₂ : ℝ} (hK₁pos : 0 < K₁)
    (hK₂nn : 0 ≤ K₂) (hmain : ∀ lam > 0, A ≤ (lam + K₂) * B + K₁ / lam * A) :
    A ≤ wirtingerConst K₁ K₂ * B := by
  set s := Real.sqrt K₁
  set r := Real.sqrt (K₁ + K₂)
  have hs : 0 < s := Real.sqrt_pos.mpr hK₁pos
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = K₁ := Real.sq_sqrt hK₁pos.le
  have hr2 : r ^ 2 = K₁ + K₂ := Real.sq_sqrt (by linarith)
  set lam := K₁ + s * r
  have hlam : 0 < lam := by positivity
  have hfac : (1 - K₁ / lam) * A ≤ (lam + K₂) * B := by linarith [hmain lam hlam]
  have h1 : 1 - K₁ / lam = s * r / lam := by
    field_simp
    simp only [lam]
    ring
  rw [h1] at hfac
  have key : s * r * A ≤ lam * (lam + K₂) * B := by
    have := mul_le_mul_of_nonneg_left hfac hlam.le
    field_simp at this
    linarith
  have hval : lam * (lam + K₂) = s * r * (s + r) ^ 2 := by
    simp only [lam]
    nlinarith [hs2, hr2]
  rw [hval] at key
  unfold wirtingerConst
  have hsr : 0 < s * r := mul_pos hs hr
  nlinarith [mul_le_mul_of_nonneg_left key (inv_pos.mpr hsr).le]

/-- **Theorem 6.33** (Wirtinger type inequality). Let `a ≤ b` in `T`, `M ∈ C¹_rd` with
`M^Δ = M'`, `M > 0` on `[a, b]`, `M'` of one sign on `[a, b)`, and `1/M' ∈ C_rd`. Suppose
`M/M^σ ≤ K₁` and `μ |M'|/M^σ ≤ K₂` on `[a, b)`. Then for `y ∈ C¹_rd` with `y(a) = y(b) = 0`,
`∫_a^b |M'| (y^σ)² Δt ≤ ψ ∫_a^b (M M^σ/|M'|) (y^Δ)² Δt`, `ψ = (√K₁ + √(K₁ + K₂))²`. -/
theorem wirtinger {M M' y y' : ℝ → ℝ} (hM' : T.IsRdContinuous M')
    (hM : ∀ t ∈ T.kappa, T.HasDeltaDerivAt M (M' t) t)
    (hinv : T.IsRdContinuous (fun t ↦ (M' t)⁻¹))
    (hy' : T.IsRdContinuous y') (hy : ∀ t ∈ T.kappa, T.HasDeltaDerivAt y (y' t) t)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hMpos : ∀ t ∈ (T : Set ℝ) ∩ Icc a b, 0 < M t)
    (hsign : (∀ t ∈ (T : Set ℝ) ∩ Ico a b, 0 < M' t) ∨ (∀ t ∈ (T : Set ℝ) ∩ Ico a b, M' t < 0))
    {K₁ K₂ : ℝ} (hK₁ : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, M t / M (T.σ t) ≤ K₁)
    (hK₂ : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, T.μ t * |M' t| / M (T.σ t) ≤ K₂)
    (hya : y a = 0) (hyb : y b = 0) :
    T.deltaIntegral (fun t ↦ |M' t| * y (T.σ t) ^ 2) a b ≤
      wirtingerConst K₁ K₂ *
        T.deltaIntegral (fun t ↦ M t * M (T.σ t) / |M' t| * y' t ^ 2) a b := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hMrd : T.IsRdContinuous M :=
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt hM)
  have hyrd : T.IsRdContinuous y :=
    IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt hy)
  have hm : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, 0 < |M' t| := fun t ht ↦ by
    rcases hsign with h | h
    · exact abs_pos.mpr (h t ht).ne'
    · exact abs_pos.mpr (h t ht).ne
  have hMσ : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, 0 < M (T.σ t) := fun t ⟨htT, hat, htb⟩ ↦
    hMpos _ ⟨T.sigma_mem htT, hat.trans (T.le_sigma t), T.sigma_le_of_lt hb htb⟩
  have hMt : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, 0 < M t := fun t ⟨htT, hat, htb⟩ ↦
    hMpos _ ⟨htT, hat, htb.le⟩
  -- rd-continuity of the integrands
  have hWrd : T.IsRdContinuous (fun t ↦ M t * M (T.σ t) / |M' t| * y' t ^ 2) := by
    have : T.IsRdContinuous (fun t ↦ M t * M (T.σ t) * |(M' t)⁻¹| * (y' t * y' t)) :=
      ((hMrd.mul hMrd.sigmaComp).mul hinv.abs).mul (hy'.mul hy')
    refine this.congr fun t _ ↦ ?_
    rw [abs_inv, div_eq_mul_inv, sq]
  have hArd : T.IsRdContinuous (fun t ↦ |M' t| * y (T.σ t) ^ 2) :=
    hM'.abs.mul (hyrd.sigmaComp.pow 2)
  set A := T.deltaIntegral (fun t ↦ |M' t| * y (T.σ t) ^ 2) a b
  set B := T.deltaIntegral (fun t ↦ M t * M (T.σ t) / |M' t| * y' t ^ 2) a b
  -- Step 1: `∫ M' (y^σ)² = -∫ M (y + y^σ) y'` from `(M y²)^Δ`
  let D1 : ℝ → ℝ := fun t ↦ M t * ((y t + y (T.σ t)) * y' t)
  let D2 : ℝ → ℝ := fun t ↦ M' t * y (T.σ t) ^ 2
  have hD1 : T.IsRdContinuous D1 := hMrd.mul ((hyrd.add hyrd.sigmaComp).mul hy')
  have hD2 : T.IsRdContinuous D2 := hM'.mul (hyrd.sigmaComp.pow 2)
  have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt (hD1.add hD2)
    (fun t ht ↦ (hM t ht).mul' (hasDeltaDerivAt_sq (hy t ht) ht.1) ht.1) ha hb
  rw [hya, hyb, T.deltaIntegral_add hD1 hD2 ha hb] at hftc
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self]
    at hftc
  have hA_le : A ≤ T.deltaIntegral (fun t ↦ |D1 t|) a b := by
    have hnorm := T.norm_deltaIntegral_le_deltaIntegral_norm (f := D1) hab
    simp only [Real.norm_eq_abs] at hnorm
    have hAeq : A = T.deltaIntegral D2 a b ∨ A = -T.deltaIntegral D2 a b := by
      rcases hsign with h | h
      · left
        refine T.deltaIntegral_congr_Ico fun t ht ↦ ?_
        rw [min_eq_left hab, max_eq_right hab] at ht
        simp only [D2, abs_of_pos (h t ht)]
      · right
        rw [← T.deltaIntegral_neg]
        refine T.deltaIntegral_congr_Ico fun t ht ↦ ?_
        rw [min_eq_left hab, max_eq_right hab] at ht
        simp only [D2, abs_of_neg (h t ht)]
        ring
    have hD2eq : T.deltaIntegral D2 a b = -T.deltaIntegral D1 a b := by linarith
    rcases hAeq with h | h <;> rw [h, hD2eq] <;>
      [exact (neg_le_abs _).trans hnorm; exact (le_abs_self _).trans (by simpa using hnorm)]
  -- Step 2: pointwise bound, for every `λ > 0`
  have hK₁pos : 0 < K₁ := by
    have := hK₁ a ⟨ha, le_rfl, hab'⟩
    exact lt_of_lt_of_le (div_pos (hMt a ⟨ha, le_rfl, hab'⟩) (hMσ a ⟨ha, le_rfl, hab'⟩)) this
  have hK₂nn : 0 ≤ K₂ := by
    have := hK₂ a ⟨ha, le_rfl, hab'⟩
    exact le_trans (div_nonneg (mul_nonneg (T.mu_nonneg a) (abs_nonneg _))
      (hMσ a ⟨ha, le_rfl, hab'⟩).le) this
  refine le_wirtingerConst_mul hK₁pos hK₂nn fun lam hlam ↦ hA_le.trans ?_
  have hpt : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, |D1 t| ≤
      (lam + K₂) * (M t * M (T.σ t) / |M' t| * y' t ^ 2) +
        K₁ / lam * (|M' t| * y (T.σ t) ^ 2) := by
    intro t ht
    have htk : t ∈ T.kappa := T.mem_kappa_of_lt ht.1 hb ht.2.2
    have hσ := (hy t htk).apply_sigma ht.1
    rw [smul_eq_mul] at hσ
    exact wirtinger_pointwise_bound (hMt t ht) (hMσ t ht) (hm t ht) hlam (T.mu_nonneg t)
      (hK₁ t ht) (by simpa [mul_div_assoc] using hK₂ t ht) hσ
  have hrhs : T.IsRdContinuous (fun t ↦ (lam + K₂) *
      (M t * M (T.σ t) / |M' t| * y' t ^ 2) + K₁ / lam * (|M' t| * y (T.σ t) ^ 2)) :=
    (hWrd.const_mul _).add (hArd.const_mul _)
  have h := T.deltaIntegral_mono hD1.abs hrhs ha hb hab hpt
  rwa [T.deltaIntegral_add (hWrd.const_mul _) (hArd.const_mul _) ha hb,
    T.deltaIntegral_const_mul, T.deltaIntegral_const_mul] at h

end TimeScale.Inequalities
