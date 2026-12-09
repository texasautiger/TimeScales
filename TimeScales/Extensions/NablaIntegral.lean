/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.DeltaIntegral
public import TimeScales.Extensions.Nabla

/-!
# Nabla Integrals (Bohner & Peterson, §8.4, Definition 8.42–Theorem 8.49)

We define the nabla integral through the dual time scale:
`∫_a^b f(t) ∇t = ∫_{-b}^{-a} f(-x) Δx` on `-T`. The fundamental theorem
(`TimeScale.nablaIntegral_eq_sub_of_hasNablaDerivAt`) shows that this is the integral of
Definition 8.42, `∫_a^b f(t) ∇t = F(b) - F(a)` for any nabla antiderivative `F` of `f`.

## Main results

* `TimeScale.nablaIntegral_eq_sub_of_hasNablaDerivAt`: Definition 8.42 is consistent.
* `TimeScale.hasNablaDerivAt_nablaIntegral` (Theorem 8.45): every ld-continuous function has a
  nabla antiderivative.
* `TimeScale.nablaIntegral_rho` (Theorem 8.46): `∫_{ρ(t)}^t f(τ) ∇τ = ν(t) f(t)`.
* Theorem 8.47: `TimeScale.nablaIntegral_add`, `TimeScale.nablaIntegral_const_smul`,
  `TimeScale.nablaIntegral_symm`, `TimeScale.nablaIntegral_add_adjacent`,
  `TimeScale.nablaIntegral_mul_deriv_rho`, `TimeScale.nablaIntegral_mul_deriv`,
  `TimeScale.nablaIntegral_self`.
* Theorem 8.48: `TimeScale.reals_nablaIntegral_eq_intervalIntegral`,
  `TimeScale.integers_nablaIntegral_eq_sum`, `TimeScale.hIntegers_nablaIntegral_eq_sum`.
* Theorem 8.49: `TimeScale.hasNablaDerivAt_of_hasDeltaDerivAt` and
  `TimeScale.hasDeltaDerivAt_of_hasNablaDerivAt`, the relation between delta and nabla
  derivatives.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Pointwise

namespace TimeScale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : TimeScale} {f g : ℝ → E}

/-- The nabla integral `∫_a^b f(t) ∇t`, defined as `∫_{-b}^{-a} f(-x) Δx` on the dual time
scale `-T`. -/
noncomputable def nablaIntegral (T : TimeScale) (f : ℝ → E) (a b : ℝ) : E :=
  T.dual.deltaIntegral (fun x ↦ f (-x)) (-b) (-a)

/-- **Theorem 8.47 (vii)**. -/
@[simp]
theorem nablaIntegral_self (a : ℝ) : T.nablaIntegral f a a = 0 :=
  T.dual.deltaIntegral_self _ _

/-- **Theorem 8.47 (iii)**. -/
theorem nablaIntegral_symm (a b : ℝ) : T.nablaIntegral f a b = -T.nablaIntegral f b a :=
  T.dual.deltaIntegral_symm _ _ _

/-- **Theorem 8.47 (ii)**. -/
theorem nablaIntegral_const_smul (c : ℝ) (f : ℝ → E) (a b : ℝ) :
    T.nablaIntegral (fun t ↦ c • f t) a b = c • T.nablaIntegral f a b :=
  T.dual.deltaIntegral_const_smul c _ _ _

theorem nablaIntegral_neg (f : ℝ → E) (a b : ℝ) :
    T.nablaIntegral (fun t ↦ -f t) a b = -T.nablaIntegral f a b :=
  T.dual.deltaIntegral_neg _ _ _

theorem nablaIntegral_congr_on (hfg : ∀ t ∈ T, f t = g t) (a b : ℝ) :
    T.nablaIntegral f a b = T.nablaIntegral g a b :=
  T.dual.deltaIntegral_congr_on (fun x hx ↦ hfg (-x) hx) _ _

section Complete

variable [CompleteSpace E]

/-- **Theorem 8.46**: `∫_{ρ(t)}^t f(τ) ∇τ = ν(t) f(t)`. -/
theorem nablaIntegral_rho {t : ℝ} (ht : t ∈ T) : T.nablaIntegral f (T.ρ t) t = T.ν t • f t := by
  have h := T.dual.deltaIntegral_sigma (f := fun x ↦ f (-x)) (t := -t) (by simpa using ht)
  rw [sigma_dual, neg_neg, mu_dual, neg_neg] at h
  exact h

variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] in
/-- **Theorem 8.47 (i)**. -/
theorem nablaIntegral_add (hf : T.IsLdContinuous f) (hg : T.IsLdContinuous g) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) :
    T.nablaIntegral (fun t ↦ f t + g t) a b = T.nablaIntegral f a b + T.nablaIntegral g a b :=
  T.dual.deltaIntegral_add hf.dual hg.dual (by simpa using hb) (by simpa using ha)

omit [CompleteSpace E] in
theorem nablaIntegral_sub (hf : T.IsLdContinuous f) (hg : T.IsLdContinuous g) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) :
    T.nablaIntegral (fun t ↦ f t - g t) a b = T.nablaIntegral f a b - T.nablaIntegral g a b :=
  T.dual.deltaIntegral_sub hf.dual hg.dual (by simpa using hb) (by simpa using ha)

omit [CompleteSpace E] in
/-- **Theorem 8.47 (iv)**. -/
theorem nablaIntegral_add_adjacent (hf : T.IsLdContinuous f) {a b c : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hc : c ∈ T) :
    T.nablaIntegral f a b + T.nablaIntegral f b c = T.nablaIntegral f a c := by
  unfold nablaIntegral
  rw [add_comm]
  exact T.dual.deltaIntegral_add_adjacent hf.dual (by simpa using hc) (by simpa using hb)
    (by simpa using ha)

/-- **Theorem 8.45 (existence of nabla antiderivatives)**: for ld-continuous `f` and `t₀ ∈ T`,
`F(t) = ∫_{t₀}^t f(τ) ∇τ` satisfies `F^∇(t) = f(t)` for every `t ∈ T`. -/
theorem hasNablaDerivAt_nablaIntegral (hf : T.IsLdContinuous f) {t₀ t : ℝ} (ht₀ : t₀ ∈ T)
    (ht : t ∈ T) : T.HasNablaDerivAt (fun s ↦ T.nablaIntegral f t₀ s) (f t) t := by
  rw [hasNablaDerivAt_iff_dual]
  have h := (T.dual.hasDeltaDerivAt_deltaIntegral hf.dual (t₀ := -t₀) (t := -t)
    (by simpa using ht₀) (by simpa using ht)).neg
  simp only [neg_neg] at h
  refine h.congr (by simpa using ht) fun x _ ↦ ?_
  simp only [nablaIntegral, neg_neg]
  rw [T.dual.deltaIntegral_symm, neg_neg]

/-- **Definition 8.42 (consistency)**: if `F^∇ = f` on `T_κ` and `f` is ld-continuous, then
`∫_a^b f(t) ∇t = F(b) - F(a)`. -/
theorem nablaIntegral_eq_sub_of_hasNablaDerivAt {F : ℝ → E} (hf : T.IsLdContinuous f)
    (hF : ∀ t ∈ T.kappaSub, T.HasNablaDerivAt F (f t) t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.nablaIntegral f a b = F b - F a := by
  have hG : ∀ x ∈ T.dual.kappa, T.dual.HasDeltaDerivAt (fun x ↦ -F (-x)) (f (-x)) x := by
    intro x hx
    have := ((hF (-x) ((mem_kappa_dual T).mp hx)).dual).neg
    simpa using this
  have := T.dual.deltaIntegral_eq_sub_of_hasDeltaDerivAt hf.dual hG (a := -b) (b := -a)
    (by simpa using hb) (by simpa using ha)
  rw [nablaIntegral, this]
  simp only [neg_neg]
  abel

end Complete

section ByParts

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂] [CompleteSpace 𝕂]
  [SecondCountableTopology 𝕂] [MeasurableSpace 𝕂] [BorelSpace 𝕂]
  {f g f' g' : ℝ → 𝕂}

/-- **Theorem 8.47 (v)** (integration by parts):
`∫_a^b f(ρ(t)) g^∇(t) ∇t = (fg)(b) - (fg)(a) - ∫_a^b f^∇(t) g(t) ∇t`. -/
theorem nablaIntegral_mul_deriv_rho (hf' : T.IsLdContinuous f') (hg' : T.IsLdContinuous g')
    (hdf : ∀ t ∈ T.kappaSub, T.HasNablaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappaSub, T.HasNablaDerivAt g (g' t) t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.nablaIntegral (fun t ↦ f (T.ρ t) * g' t) a b =
      (f b * g b - f a * g a) - T.nablaIntegral (fun t ↦ f' t * g t) a b := by
  have h := T.dual.deltaIntegral_mul_deriv_sigma (f := fun x ↦ f (-x)) (g := fun x ↦ g (-x))
    (f' := fun x ↦ -f' (-x)) (g' := fun x ↦ -g' (-x)) hf'.dual.neg hg'.dual.neg
    (fun x hx ↦ by simpa using (hdf (-x) ((mem_kappa_dual T).mp hx)).dual)
    (fun x hx ↦ by simpa using (hdg (-x) ((mem_kappa_dual T).mp hx)).dual)
    (a := -b) (b := -a) (by simpa using hb) (by simpa using ha)
  simp only [neg_neg, sigma_dual, mul_neg, neg_mul, T.dual.deltaIntegral_neg] at h
  unfold nablaIntegral
  rw [← neg_neg (T.dual.deltaIntegral _ (-b) (-a)), h]
  ring

/-- **Theorem 8.47 (vi)** (integration by parts):
`∫_a^b f(t) g^∇(t) ∇t = (fg)(b) - (fg)(a) - ∫_a^b f^∇(t) g(ρ(t)) ∇t`. -/
theorem nablaIntegral_mul_deriv (hf' : T.IsLdContinuous f') (hg' : T.IsLdContinuous g')
    (hdf : ∀ t ∈ T.kappaSub, T.HasNablaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappaSub, T.HasNablaDerivAt g (g' t) t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.nablaIntegral (fun t ↦ f t * g' t) a b =
      (f b * g b - f a * g a) - T.nablaIntegral (fun t ↦ f' t * g (T.ρ t)) a b := by
  have h := T.dual.deltaIntegral_mul_deriv (f := fun x ↦ f (-x)) (g := fun x ↦ g (-x))
    (f' := fun x ↦ -f' (-x)) (g' := fun x ↦ -g' (-x)) hf'.dual.neg hg'.dual.neg
    (fun x hx ↦ by simpa using (hdf (-x) ((mem_kappa_dual T).mp hx)).dual)
    (fun x hx ↦ by simpa using (hdg (-x) ((mem_kappa_dual T).mp hx)).dual)
    (a := -b) (b := -a) (by simpa using hb) (by simpa using ha)
  simp only [neg_neg, sigma_dual, mul_neg, neg_mul, T.dual.deltaIntegral_neg] at h
  unfold nablaIntegral
  rw [← neg_neg (T.dual.deltaIntegral _ (-b) (-a)), h]
  ring

end ByParts

/-! ### Theorem 8.48: examples -/

@[simp]
theorem dual_reals : reals.dual = reals := TimeScale.ext fun _ ↦ by simp

@[simp]
theorem dual_integers : integers.dual = integers := TimeScale.ext fun x ↦ by
  simp only [mem_dual]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨-n, by push_cast; linarith⟩
  · rintro ⟨n, hn⟩; exact ⟨-n, by push_cast; linarith⟩

@[simp]
theorem dual_hIntegers {h : ℝ} (hh : 0 < h) : (hIntegers h hh).dual = hIntegers h hh :=
  TimeScale.ext fun x ↦ by
    simp only [mem_dual]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨-n, by push_cast; linarith⟩
    · rintro ⟨n, hn⟩; exact ⟨-n, by push_cast; linarith⟩

/-- **Theorem 8.48 (i)**: on `T = ℝ` the nabla integral is the Riemann (interval) integral. -/
theorem reals_nablaIntegral_eq_intervalIntegral (f : ℝ → E) (a b : ℝ) :
    reals.nablaIntegral f a b = ∫ t in a..b, f t := by
  rw [nablaIntegral, dual_reals, reals_deltaIntegral_eq_intervalIntegral,
    intervalIntegral.integral_comp_neg, neg_neg, neg_neg]

/-- Reindexing `k ↦ -k` sends `[-n, -m)` to `(m, n]`. -/
theorem sum_Ico_neg_eq_sum_Ioc {M : Type*} [AddCommMonoid M] (u : ℤ → M) (m n : ℤ) :
    ∑ k ∈ Finset.Ico (-n) (-m), u (-k) = ∑ k ∈ Finset.Ioc m n, u k := by
  refine Finset.sum_nbij' (fun k ↦ -k) (fun k ↦ -k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hk ⊢; omega
  all_goals intro k _; simp

variable [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 8.48 (iv)**: on `T = ℤ`, `∫_m^n f(t) ∇t = ∑_{t = m + 1}^n f(t)` for `m ≤ n`. -/
theorem integers_nablaIntegral_eq_sum (f : ℝ → E) {m n : ℤ} (hmn : m ≤ n) :
    integers.nablaIntegral f m n = ∑ k ∈ Finset.Ioc m n, f k := by
  rw [nablaIntegral, dual_integers]
  have := integers_deltaIntegral_eq_sum (fun x ↦ f (-x)) (m := -n) (n := -m) (by omega)
  push_cast at this
  rw [this, ← sum_Ico_neg_eq_sum_Ioc (fun k : ℤ ↦ f k)]
  simp

/-- **Theorem 8.48 (iii)**: on `T = hℤ`, `∫_{hm}^{hn} f(t) ∇t = ∑_{k = m + 1}^n f(kh) h`
for `m ≤ n`. -/
theorem hIntegers_nablaIntegral_eq_sum {h : ℝ} (hh : 0 < h) (f : ℝ → E) {m n : ℤ}
    (hmn : m ≤ n) :
    (hIntegers h hh).nablaIntegral f (h * m) (h * n) = h • ∑ k ∈ Finset.Ioc m n, f (h * k) := by
  rw [nablaIntegral, dual_hIntegers]
  have := hIntegers_deltaIntegral_eq_sum hh (fun x ↦ f (-x)) (m := -n) (n := -m) (by omega)
  push_cast at this
  rw [show -(h * n) = h * -(n : ℝ) by ring, show -(h * m) = h * -(m : ℝ) by ring, this,
    ← sum_Ico_neg_eq_sum_Ioc (fun k : ℤ ↦ f (h * k))]
  simp

/-! ### Time scales of isolated points (Theorem 8.48 (ii)) -/

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- A bounded piece `T ∩ [a, b]` of a time scale whose points are all isolated is finite. -/
theorem finite_inter_Icc_of_isolated (T : TimeScale) {a b : ℝ}
    (hiso : ∀ t ∈ T, a ≤ t → t ≤ b → ∃ ε > 0, ∀ s ∈ T, |s - t| < ε → s = t) :
    ((T : Set ℝ) ∩ Icc a b).Finite := by
  by_contra hinf
  obtain ⟨x, ⟨hxT, hxab⟩, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_Icc.inter_left T.isClosed) subset_rfl
  obtain ⟨ε, hε, hball⟩ := hiso x hxT hxab.1 hxab.2
  rw [accPt_iff_frequently] at hacc
  obtain ⟨y, ⟨hne, hyS⟩, hyb⟩ := (hacc.and_eventually (Metric.ball_mem_nhds x hε)).exists
  rw [Real.dist_eq] at hyb
  exact hne (hball y hyS.1 hyb)

/-- **Theorem 1.79 (ii)**, delta form of Theorem 8.48 (ii): if every point of `T ∩ [a, b]` is
isolated, then `∫_a^b f(t) Δt = ∑_{t ∈ [a, b)} μ(t) f(t)`. -/
theorem deltaIntegral_eq_finsum_of_isolated (T : TimeScale) {f : ℝ → E}
    (hf : T.IsRdContinuous f) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hiso : ∀ t ∈ T, a ≤ t → t ≤ b → ∃ ε > 0, ∀ s ∈ T, |s - t| < ε → s = t) :
    T.deltaIntegral f a b = ∑ᶠ t ∈ (T : Set ℝ) ∩ Ico a b, T.μ t • f t := by
  have hfin := T.finite_inter_Icc_of_isolated hiso
  suffices key : ∀ n : ℕ, ∀ c ∈ T, a ≤ c → c ≤ b → ((T : Set ℝ) ∩ Ico c b).ncard = n →
      T.deltaIntegral f c b = ∑ᶠ t ∈ (T : Set ℝ) ∩ Ico c b, T.μ t • f t from
    key _ a ha le_rfl hab rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hc hac hcb hn
  rcases hcb.eq_or_lt with rfl | hcb'
  · simp
  have hrs : T.IsRightScattered c := by
    rcases T.sigma_eq_self_or_isRightScattered hc with hσ | hrs
    · exfalso
      obtain ⟨ε, hε, hball⟩ := hiso c hc hac hcb
      obtain ⟨s, hs, hcs, hsε⟩ := (T.isRightDense_iff hc).mp ⟨hc, hσ, b, hb, hcb'⟩ ε hε
      have := hball s hs (by rw [abs_of_pos (sub_pos.2 hcs)]; linarith)
      linarith
    · exact hrs
  have hσT := T.sigma_mem hc
  have hset : (T : Set ℝ) ∩ Ico c b = insert c ((T : Set ℝ) ∩ Ico (T.σ c) b) := by
    ext t
    simp only [mem_inter_iff, mem_Ico, mem_insert_iff]
    constructor
    · rintro ⟨htT, hct, htb⟩
      rcases hct.eq_or_lt with rfl | hct'
      · left; rfl
      · right; exact ⟨htT, not_lt.mp fun h ↦ T.not_mem_of_lt_of_lt_sigma hct' h htT, htb⟩
    · rintro (rfl | ⟨htT, hσt, htb⟩)
      · exact ⟨hc, le_rfl, hcb'⟩
      · exact ⟨htT, hrs.lt_sigma.le.trans hσt, htb⟩
  have hnot : c ∉ (T : Set ℝ) ∩ Ico (T.σ c) b := fun h ↦ (not_le.mpr hrs.lt_sigma) h.2.1
  have hfin' : ((T : Set ℝ) ∩ Ico (T.σ c) b).Finite := hfin.subset fun t ht ↦
    ⟨ht.1, hac.trans (hrs.lt_sigma.le.trans ht.2.1), ht.2.2.le⟩
  have hcard : ((T : Set ℝ) ∩ Ico (T.σ c) b).ncard < n := by
    rw [← hn, hset, Set.ncard_insert_of_notMem hnot hfin']; omega
  rw [← T.deltaIntegral_add_adjacent hf hc hσT hb, T.deltaIntegral_sigma f hc,
    ih _ hcard _ hσT (hac.trans hrs.lt_sigma.le) (T.sigma_le_of_lt hb hcb') rfl, hset,
    finsum_mem_insert _ hnot hfin']

/-- **Theorem 8.48 (ii)**: if every point of `T ∩ [a, b]` is isolated and `f` is ld-continuous,
then `∫_a^b f(t) ∇t = ∑_{t ∈ (a, b]} ν(t) f(t)`. -/
theorem nablaIntegral_eq_finsum_of_isolated (hf : T.IsLdContinuous f) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≤ b)
    (hiso : ∀ t ∈ T, a ≤ t → t ≤ b → ∃ ε > 0, ∀ s ∈ T, |s - t| < ε → s = t) :
    T.nablaIntegral f a b = ∑ᶠ t ∈ (T : Set ℝ) ∩ Ioc a b, T.ν t • f t := by
  have hiso' : ∀ x ∈ T.dual, -b ≤ x → x ≤ -a → ∃ ε > 0, ∀ s ∈ T.dual, |s - x| < ε → s = x := by
    intro x hx hbx hxa
    obtain ⟨ε, hε, hball⟩ := hiso (-x) ((mem_dual T).mp hx) (by linarith) (by linarith)
    refine ⟨ε, hε, fun s hs hsx ↦ ?_⟩
    have := hball (-s) ((mem_dual T).mp hs) (by rw [← abs_neg]; convert hsx using 2; ring)
    linarith
  rw [nablaIntegral, T.dual.deltaIntegral_eq_finsum_of_isolated hf.dual (by simpa using hb)
    (by simpa using ha) (by linarith) hiso']
  have himg : (T.dual : Set ℝ) ∩ Ico (-b) (-a) = (fun t ↦ -t) '' ((T : Set ℝ) ∩ Ioc a b) := by
    ext x
    simp only [mem_inter_iff, mem_Ico, mem_image, mem_Ioc, SetLike.mem_coe]
    constructor
    · rintro ⟨hx, hbx, hxa⟩
      exact ⟨-x, ⟨(mem_dual T).mp hx, by linarith, by linarith⟩, neg_neg x⟩
    · rintro ⟨t, ⟨ht, hat, htb⟩, rfl⟩
      exact ⟨(mem_dual T).mpr (by simpa using ht), by linarith, by linarith⟩
  rw [himg, finsum_mem_image neg_injective.injOn]
  refine finsum_mem_congr rfl fun t _ ↦ ?_
  rw [mu_dual]
  simp

end TimeScale
