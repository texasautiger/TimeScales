/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Extensions.MeasureChain
public import TimeScales.PreDifferentiable

/-!
# Pre-differentiability on measure chains (Bohner & Peterson, Exercise 8.10, Corollary 8.11,
Theorem 8.12)

Exercise 8.10 asks to carry pre-differentiability and the mean value theorem (Theorem 1.67) over
to measure chains, and to prove Corollary 8.11 from it. Theorem 8.12 is then stated for
pre-differentiable functions.

* `TimeScale.MeasureChain.HasPreChainDeriv f f' D`: `f` is continuous, `D ⊆ 𝕋^κ`, `𝕋^κ \ D` is
  countable and contains no right-scattered point, and `f^Δ(t) = f'(t)` for `t ∈ D`.
* `TimeScale.MeasureChain.norm_sub_le_of_countable` and `HasPreChainDeriv.norm_sub_le`:
  Theorem 1.67 on a measure chain, `‖f(s) - f(r)‖ ≤ g(s) - g(r)`.
* `HasPreChainDeriv.norm_sub_le_mul` and `HasPreChainDeriv.norm_sub_le_abs`: Corollary 8.11,
  `‖f(s) - f(r)‖ ≤ (sup_{U^κ ∩ D} ‖f^Δ‖) |ν(s, r)|`, with the supremum replaced by a bound `M`.
* `uniformCauchySeqOn_of_hasPreChainDeriv`, `cauchySeq_of_hasPreChainDeriv`,
  `hasPreChainDeriv_of_tendstoUniformlyOn`: Theorem 8.12 (i)–(iii) for pre-differentiable `F_n`.

## Implementation notes

Theorem 8.12 assumes that every `t ∈ 𝕋^κ` has a compact interval neighborhood `U(t)` on which
`F_n^Δ` converges uniformly on `U(t) ∩ D`. Lean asks for uniform convergence on `[c, d] ∩ D` for
every compact interval `[c, d]`. Part (ii) then follows from part (i) on the interval between
`t₀` and `t`, without the induction of the book.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.MeasureChain

variable {𝕋 : Type*} [ConditionallyCompleteLinearOrder 𝕋] [TopologicalSpace 𝕋]
  [OrderTopology 𝕋] [MeasureChain 𝕋]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [TopologicalSpace 𝕋] [OrderTopology 𝕋] [MeasureChain 𝕋] in
theorem mem_kappa_of_lt {t s : 𝕋} (h : t < s) : t ∈ kappa 𝕋 :=
  fun hmax ↦ (hmax.1.not_lt h)

/-! ### Pre-differentiability (Exercise 8.10) -/

/-- **Exercise 8.10 (Definition 1.62 on a measure chain).** `f` is pre-differentiable with region
of differentiation `D` and derivative `f'` on `D`. -/
structure HasPreChainDeriv (f f' : 𝕋 → X) (D : Set 𝕋) : Prop where
  /-- `f` is continuous. -/
  continuous : Continuous f
  /-- The region of differentiation lies in `𝕋^κ`. -/
  subset_kappa : D ⊆ kappa 𝕋
  /-- Only countably many points of `𝕋^κ` are missing from `D`. -/
  countable_diff : (kappa 𝕋 \ D).Countable
  /-- No right-scattered point is missing from `D`. -/
  sigma_eq : ∀ t ∈ kappa 𝕋 \ D, sigma t = t
  /-- `f` is differentiable with derivative `f' t` at every `t ∈ D`. -/
  hasChainDerivAt : ∀ t ∈ D, HasChainDerivAt f (f' t) t

variable {f g f' g' : 𝕋 → X} {D D₁ D₂ : Set 𝕋}

theorem HasPreChainDeriv.sub (hf : HasPreChainDeriv f f' D₁) (hg : HasPreChainDeriv g g' D₂) :
    HasPreChainDeriv (f - g) (f' - g') (D₁ ∩ D₂) where
  continuous := hf.continuous.sub hg.continuous
  subset_kappa := fun _ h ↦ hf.subset_kappa h.1
  countable_diff := (hf.countable_diff.union hg.countable_diff).mono fun t ⟨htk, ht⟩ ↦ by
    by_cases h1 : t ∈ D₁
    · exact Or.inr ⟨htk, fun h2 ↦ ht ⟨h1, h2⟩⟩
    · exact Or.inl ⟨htk, h1⟩
  sigma_eq := fun t ⟨htk, ht⟩ ↦ by
    by_cases h1 : t ∈ D₁
    · exact hg.sigma_eq t ⟨htk, fun h2 ↦ ht ⟨h1, h2⟩⟩
    · exact hf.sigma_eq t ⟨htk, h1⟩
  hasChainDerivAt := fun t ht ↦ (hf.hasChainDerivAt t ht.1).sub (hg.hasChainDerivAt t ht.2)

/-! ### Theorem 1.67 on a measure chain -/

/-- **Theorem 1.67 on a measure chain (Exercise 8.10), local form.** Let `r ≤ s` and let `C` be
countable. Suppose `f` and `g` are continuous on `[r, s]`, `σ(t) = t` for `t ∈ C ∩ [r, s)`, and
at every other `t ∈ [r, s)` both are differentiable with `‖f^Δ(t)‖ ≤ g^Δ(t)`. Then
`‖f(s) - f(r)‖ ≤ g(s) - g(r)`. -/
theorem norm_sub_le_of_countable {f f' : 𝕋 → X} {g g' : 𝕋 → ℝ} {C : Set 𝕋} (hC : C.Countable)
    {r s : 𝕋} (hrs : r ≤ s)
    (hfc : ∀ t, r ≤ t → t ≤ s → ContinuousAt f t) (hgc : ∀ t, r ≤ t → t ≤ s → ContinuousAt g t)
    (hCσ : ∀ t, r ≤ t → t < s → t ∈ C → sigma t = t)
    (hderiv : ∀ t, r ≤ t → t < s → t ∉ C →
      HasChainDerivAt f (f' t) t ∧ HasChainDerivAt g (g' t) t ∧ ‖f' t‖ ≤ g' t) :
    ‖f s - f r‖ ≤ g s - g r := by
  obtain ⟨φ, B, hφmono, hφnn, hφB, hφjump⟩ := exists_weight_of_countable hC
  have hB : 0 ≤ B := (hφnn r).trans (hφB r)
  have hνsr : 0 ≤ nu s r := nu_nonneg_of_le hrs
  have key : ∀ ε > 0, ∀ t, r ≤ t → t ≤ s →
      ‖f t - f r‖ ≤ g t - g r + ε * (nu t r + φ t) := by
    intro ε hε
    refine induction (S := fun t ↦ t ≤ s → ‖f t - f r‖ ≤ g t - g r + ε * (nu t r + φ t))
      (fun _ ↦ by simpa [nu_self] using mul_nonneg hε.le (hφnn r)) ?_ ?_ ?_
    · -- Right-scattered step
      intro t hrt htσ hSt hσs
      have hts : t < s := htσ.trans_le hσs
      have htC : t ∉ C := fun htC ↦ htσ.ne' (hCσ t hrt hts htC)
      obtain ⟨hf', hg', hle⟩ := hderiv t hrt hts htC
      have hσf := hf'.apply_sigma
      have hσg := hg'.apply_sigma
      rw [smul_eq_mul] at hσg
      have hμ : 0 ≤ mu t := mu_nonneg t
      have hcoc : nu (sigma t) r = mu t + nu t r := (cocycle (sigma t) t r).symm
      have hφσ : φ t ≤ φ (sigma t) := hφmono (le_sigma t)
      have h1 : ‖f (sigma t) - f r‖ ≤ ‖f t - f r‖ + mu t * ‖f' t‖ := by
        rw [hσf]
        calc ‖f t + mu t • f' t - f r‖ = ‖(f t - f r) + mu t • f' t‖ := by abel_nf
          _ ≤ ‖f t - f r‖ + ‖mu t • f' t‖ := norm_add_le _ _
          _ = ‖f t - f r‖ + mu t * ‖f' t‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]
      have h2 : mu t * ‖f' t‖ ≤ mu t * g' t := mul_le_mul_of_nonneg_left hle hμ
      have h3 : ε * (nu t r + φ t) ≤ ε * (nu (sigma t) r + φ (sigma t)) := by
        apply mul_le_mul_of_nonneg_left _ hε.le
        linarith
      have hSt' := hSt hts.le
      rw [hσg]
      linarith
    · -- Right-dense step
      intro t hrt hσ hSt
      by_cases hts : t < s
      · have hSt' := hSt hts.le
        by_cases htC : t ∈ C
        · obtain ⟨w, hw, hwjump⟩ := hφjump t htC
          have hη : 0 < ε * w / 2 := by positivity
          have hcf := Metric.tendsto_nhds.mp (hfc t hrt hts.le) _ hη
          have hcg := Metric.tendsto_nhds.mp (hgc t hrt hts.le) _ hη
          filter_upwards [nhdsWithin_le_nhds hcf, nhdsWithin_le_nhds hcg, self_mem_nhdsWithin]
            with u hfu hgu htu _
          rw [dist_eq_norm] at hfu
          rw [Real.dist_eq] at hgu
          have hgu' := (abs_lt.mp hgu).1
          have hjump : φ t + w ≤ φ u := hwjump u htu
          have hνu : nu u r = nu u t + nu t r := (cocycle u t r).symm
          have hνut : 0 < nu u t := pos_of_lt htu
          have h1 : ‖f u - f r‖ ≤ ‖f u - f t‖ + ‖f t - f r‖ := by
            calc ‖f u - f r‖ = ‖(f u - f t) + (f t - f r)‖ := by abel_nf
              _ ≤ _ := norm_add_le _ _
          have h3 : ε * (nu t r + φ t + w) ≤ ε * (nu u r + φ u) := by
            apply mul_le_mul_of_nonneg_left _ hε.le
            linarith
          have h4 : ε * (nu t r + φ t + w) = ε * (nu t r + φ t) + ε * w := by ring
          linarith
        · obtain ⟨hf', hg', hle⟩ := hderiv t hrt hts htC
          have hε2 : 0 < ε / 2 := by positivity
          filter_upwards [nhdsWithin_le_nhds (hf' _ hε2), nhdsWithin_le_nhds (hg' _ hε2),
            self_mem_nhdsWithin] with u hbf hbg htu _
          rw [hσ] at hbf hbg
          have hνut : 0 < nu u t := pos_of_lt htu
          have hswap : nu t u = -nu u t := nu_swap u t
          have habs : |nu t u| = nu u t := by rw [hswap, abs_neg, abs_of_pos hνut]
          rw [habs] at hbf hbg
          rw [Real.norm_eq_abs, smul_eq_mul, hswap] at hbg
          have hbg' := (abs_le.mp hbg).2
          have hfu : ‖f u - f t‖ ≤ nu u t * ‖f' t‖ + ε / 2 * nu u t := by
            have hid : f u - f t = nu u t • f' t - (f t - f u - nu t u • f' t) := by
              rw [hswap, neg_smul]; abel
            rw [hid]
            calc ‖nu u t • f' t - (f t - f u - nu t u • f' t)‖
                ≤ ‖nu u t • f' t‖ + ‖f t - f u - nu t u • f' t‖ := norm_sub_le _ _
              _ ≤ nu u t * ‖f' t‖ + ε / 2 * nu u t := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hνut]
                exact add_le_add le_rfl hbf
          have h1 : ‖f u - f r‖ ≤ ‖f u - f t‖ + ‖f t - f r‖ := by
            calc ‖f u - f r‖ = ‖(f u - f t) + (f t - f r)‖ := by abel_nf
              _ ≤ _ := norm_add_le _ _
          have h2 : nu u t * ‖f' t‖ ≤ nu u t * g' t := mul_le_mul_of_nonneg_left hle hνut.le
          have hνu : nu u r = nu u t + nu t r := (cocycle u t r).symm
          have h3 : ε * (nu u r + φ t) ≤ ε * (nu u r + φ u) := by
            apply mul_le_mul_of_nonneg_left _ hε.le
            linarith [hφmono htu.le]
          have h5 : ε * (nu u r + φ t) =
              ε * (nu t r + φ t) + ε / 2 * nu u t + ε / 2 * nu u t := by
            rw [hνu]; ring
          have h6 : -nu u t * g' t = -(nu u t * g' t) := by ring
          rw [h6] at hbg'
          linarith
      · filter_upwards [self_mem_nhdsWithin] with u hu hus
        exact absurd (lt_of_le_of_lt (not_lt.mp hts) hu) (not_lt.mpr hus)
    · -- Left-dense step
      intro t hrt hld hprev hts
      have hcf := hfc t hrt.le hts
      have hcg := hgc t hrt.le hts
      have := nhdsLT_neBot_of_isLeftDense hld
      have hl : Tendsto (fun x ↦ ‖f x - f r‖) (𝓝[<] t) (𝓝 ‖f t - f r‖) :=
        ((hcf.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds).norm
      have hr : Tendsto (fun x ↦ g x - g r + ε * (nu x r + φ t)) (𝓝[<] t)
          (𝓝 (g t - g r + ε * (nu t r + φ t))) :=
        ((hcg.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds).add
          (tendsto_const_nhds.mul ((((continuous_nu_right r).tendsto t).mono_left
            nhdsWithin_le_nhds).add_const _))
      have hev : ∀ᶠ x in 𝓝[<] t, ‖f x - f r‖ ≤ g x - g r + ε * (nu x r + φ t) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hrt), self_mem_nhdsWithin]
          with x hrx hxt
        have hS := hprev x (le_of_lt hrx) hxt (le_of_lt (lt_of_lt_of_le hxt hts))
        have : ε * (nu x r + φ x) ≤ ε * (nu x r + φ t) :=
          mul_le_mul_of_nonneg_left (by linarith [hφmono (le_of_lt hxt)]) hε.le
        linarith
      exact le_of_tendsto_of_tendsto hl hr hev
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hden : 0 < nu s r + B + 1 := by linarith
  have hε : 0 < δ / (nu s r + B + 1) := div_pos hδ hden
  have hS := key _ hε s hrs le_rfl
  have hφs := hφB s
  have h1 : δ / (nu s r + B + 1) * (nu s r + φ s) ≤ δ / (nu s r + B + 1) * (nu s r + B + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hε.le
  have h2 : δ / (nu s r + B + 1) * (nu s r + B + 1) = δ := div_mul_cancel₀ δ hden.ne'
  linarith

/-- **Theorem 1.67 on a measure chain.** If `f` and `g` are pre-differentiable with `D` and
`‖f^Δ‖ ≤ g^Δ` on `D`, then `‖f(s) - f(r)‖ ≤ g(s) - g(r)` for `r ≤ s`. -/
theorem HasPreChainDeriv.norm_sub_le {g g' : 𝕋 → ℝ} (hf : HasPreChainDeriv f f' D)
    (hg : HasPreChainDeriv g g' D) (hle : ∀ t ∈ D, ‖f' t‖ ≤ g' t) {r s : 𝕋} (hrs : r ≤ s) :
    ‖f s - f r‖ ≤ g s - g r := by
  refine norm_sub_le_of_countable (f' := f') (g' := g') hf.countable_diff hrs
    (fun t _ _ ↦ hf.continuous.continuousAt) (fun t _ _ ↦ hg.continuous.continuousAt)
    (fun t _ _ htC ↦ hf.sigma_eq t htC) fun t _ hts htC ↦ ?_
  have htD : t ∈ D := by
    by_contra htD
    exact htC ⟨mem_kappa_of_lt hts, htD⟩
  exact ⟨hf.hasChainDerivAt t htD, hg.hasChainDerivAt t htD, hle t htD⟩

/-- **Corollary 8.11.** If `f` is pre-differentiable with `D` and `‖f^Δ(t)‖ ≤ M` for
`t ∈ D ∩ [r, s)`, then `‖f(s) - f(r)‖ ≤ M ν(s, r)`. -/
theorem HasPreChainDeriv.norm_sub_le_mul (hf : HasPreChainDeriv f f' D) {r s : 𝕋} {M : ℝ}
    (hrs : r ≤ s) (hM : ∀ t ∈ D, r ≤ t → t < s → ‖f' t‖ ≤ M) :
    ‖f s - f r‖ ≤ M * nu s r := by
  have hgd : ∀ t, HasChainDerivAt (fun x ↦ M * nu x r) M t := fun t ↦ by
    have h := (hasChainDerivAt_nu r t).const_smul M
    rw [smul_eq_mul, mul_one] at h
    exact h
  have h := norm_sub_le_of_countable (f' := f') (g := fun x ↦ M * nu x r) (g' := fun _ ↦ M)
    hf.countable_diff hrs (fun t _ _ ↦ hf.continuous.continuousAt)
    (fun t _ _ ↦ (hgd t).continuousAt) (fun t _ _ htC ↦ hf.sigma_eq t htC)
    fun t hrt hts htC ↦ by
      have htD : t ∈ D := by
        by_contra htD
        exact htC ⟨mem_kappa_of_lt hts, htD⟩
      exact ⟨hf.hasChainDerivAt t htD, hgd t, hM t htD hrt hts⟩
  simpa [nu_self] using h

/-- **Corollary 8.11**, for a compact interval `[c, d]` containing both endpoints:
`‖f(s) - f(r)‖ ≤ M |ν(s, r)|` when `‖f^Δ‖ ≤ M` on `[c, d] ∩ D`. -/
theorem HasPreChainDeriv.norm_sub_le_abs (hf : HasPreChainDeriv f f' D) {c d r s : 𝕋} {M : ℝ}
    (hr : r ∈ Icc c d) (hs : s ∈ Icc c d) (hM : ∀ t ∈ Icc c d ∩ D, ‖f' t‖ ≤ M) :
    ‖f s - f r‖ ≤ M * |nu s r| := by
  rcases le_total r s with hrs | hsr
  · rw [abs_of_nonneg (nu_nonneg_of_le hrs)]
    exact hf.norm_sub_le_mul hrs fun t ht hrt hts ↦
      hM t ⟨⟨hr.1.trans hrt, hts.le.trans hs.2⟩, ht⟩
  · rw [norm_sub_rev, nu_swap, abs_neg, abs_of_nonneg (nu_nonneg_of_le hsr)]
    exact hf.norm_sub_le_mul hsr fun t ht hst htr ↦
      hM t ⟨⟨hs.1.trans hst, htr.le.trans hr.2⟩, ht⟩

/-- **Corollary 8.11 (constant function).** If `f^Δ = 0` on `D`, then `f` is constant. -/
theorem HasPreChainDeriv.eq_of_zero (hf : HasPreChainDeriv f f' D) (h0 : ∀ t ∈ D, f' t = 0)
    (r s : 𝕋) : f r = f s := by
  wlog hrs : r ≤ s generalizing r s
  · exact (this s r (le_of_not_ge hrs)).symm
  have h := hf.norm_sub_le_mul hrs (M := 0) fun t ht _ _ ↦ by simp [h0 t ht]
  rw [zero_mul] at h
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))).symm

/-! ### Theorem 8.12 for pre-differentiable functions -/

/-- **Theorem 8.12 (i)** for pre-differentiable `F_n` (with a common `D`): if `F_n^Δ` is uniformly
Cauchy on `[c, d] ∩ D` and `F_n(t₀)` converges for some `t₀ ∈ [c, d]`, then `F_n` is uniformly
Cauchy on `[c, d]`. -/
theorem uniformCauchySeqOn_of_hasPreChainDeriv {F F' : ℕ → 𝕋 → X} {c d t₀ : 𝕋}
    (ht₀ : t₀ ∈ Icc c d) (hF : ∀ n, HasPreChainDeriv (F n) (F' n) D)
    (hF' : UniformCauchySeqOn F' atTop (Icc c d ∩ D)) (h0 : CauchySeq fun n ↦ F n t₀) :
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
  have hb : ‖(F m - F n) r - (F m - F n) t₀‖ ≤ ε / 2 / W * |nu r t₀| := by
    have h := ((hF m).sub (hF n)).norm_sub_le_abs ht₀ hr (M := ε / 2 / W) fun t ht ↦ by
      have := (hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn) t ⟨ht.1, ht.2.1⟩).le
      simpa [dist_eq_norm] using this
    simpa using h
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

/-- **Theorem 8.12 (ii)** for pre-differentiable `F_n`: if `F_n^Δ` is uniformly Cauchy on
`[c, d] ∩ D` for every compact interval and `F_n(t₀)` converges, then `F_n(t)` converges for
every `t`. -/
theorem cauchySeq_of_hasPreChainDeriv {F F' : ℕ → 𝕋 → X} {t₀ : 𝕋}
    (hF : ∀ n, HasPreChainDeriv (F n) (F' n) D)
    (hF' : ∀ c d, UniformCauchySeqOn F' atTop (Icc c d ∩ D)) (h0 : CauchySeq fun n ↦ F n t₀)
    (t : 𝕋) : CauchySeq fun n ↦ F n t :=
  (uniformCauchySeqOn_of_hasPreChainDeriv (c := min t₀ t) (d := max t₀ t)
    ⟨min_le_left _ _, le_max_left _ _⟩ hF (hF' _ _) h0).cauchySeq
    ⟨min_le_right _ _, le_max_right _ _⟩

omit [MeasureChain 𝕋] in
/-- For any `t` there are `c ≤ t ≤ d` with `[c, d]` a neighborhood of `t`; `d` may be chosen
as any given point `e > t`. -/
theorem exists_Icc_mem_nhds_of_lt {t e : 𝕋} (hte : t < e) : ∃ c, c ≤ t ∧ Icc c e ∈ 𝓝 t := by
  by_cases hc : ∃ c, c < t
  · obtain ⟨c, hct⟩ := hc
    exact ⟨c, hct.le, mem_of_superset (Ioo_mem_nhds hct hte) Ioo_subset_Icc_self⟩
  · push Not at hc
    refine ⟨t, le_rfl, mem_of_superset (Iio_mem_nhds hte) fun x hx ↦ ⟨hc x, hx.le⟩⟩

omit [MeasureChain 𝕋] in
/-- For any `t` there are `c ≤ t ≤ d` with `[c, d]` a neighborhood of `t`. -/
theorem exists_Icc_mem_nhds (t : 𝕋) : ∃ c d, c ≤ t ∧ t ≤ d ∧ Icc c d ∈ 𝓝 t := by
  by_cases hd : ∃ d, t < d
  · obtain ⟨d, htd⟩ := hd
    obtain ⟨c, hct, hU⟩ := exists_Icc_mem_nhds_of_lt htd
    exact ⟨c, d, hct, htd.le, hU⟩
  · push Not at hd
    by_cases hc : ∃ c, c < t
    · obtain ⟨c, hct⟩ := hc
      exact ⟨c, t, hct.le, le_rfl, mem_of_superset (Ioi_mem_nhds hct) fun x hx ↦
        ⟨hx.le, hd x⟩⟩
    · push Not at hc
      exact ⟨t, t, le_rfl, le_rfl, Filter.mem_of_superset univ_mem fun x _ ↦
        ⟨hc x, hd x⟩⟩

/-- **Theorem 8.12 (iii)** for pre-differentiable `F_n`: if `F_n → G` pointwise and `F_n^Δ → G'`
uniformly on `[c, d] ∩ D` for every compact interval, then `G` is pre-differentiable with `D` and
`G^Δ = G'` on `D`. -/
theorem hasPreChainDeriv_of_tendstoUniformlyOn {F F' : ℕ → 𝕋 → X} {G G' : 𝕋 → X}
    (hF : ∀ n, HasPreChainDeriv (F n) (F' n) D)
    (hF' : ∀ c d, TendstoUniformlyOn F' G' atTop (Icc c d ∩ D))
    (hFG : ∀ t, Tendsto (fun n ↦ F n t) atTop (𝓝 (G t))) : HasPreChainDeriv G G' D := by
  have hD0 := hF 0
  -- Uniform convergence of `F_n` on every compact interval.
  have hunif : ∀ c d, c ≤ d → TendstoUniformlyOn F G atTop (Icc c d) := fun c d hcd ↦ by
    have hC := uniformCauchySeqOn_of_hasPreChainDeriv (t₀ := c) ⟨le_rfl, hcd⟩ hF
      (hF' c d).uniformCauchySeqOn (hFG c).cauchySeq
    exact hC.tendstoUniformlyOn_of_tendsto fun t _ ↦ hFG t
  refine
    { continuous := continuous_iff_continuousAt.mpr fun t ↦ ?_
      subset_kappa := hD0.subset_kappa
      countable_diff := hD0.countable_diff
      sigma_eq := hD0.sigma_eq
      hasChainDerivAt := fun t ht ↦ ?_ }
  · obtain ⟨c, d, hct, htd, hU⟩ := exists_Icc_mem_nhds t
    have hcont : ContinuousOn G (Icc c d) :=
      (hunif c d (hct.trans htd)).continuousOn
        (Eventually.of_forall fun n ↦ (hF n).continuous.continuousOn).frequently
    exact hcont.continuousAt hU
  · -- The derivative at `t ∈ D`, on an interval `[c, d]` that is a neighborhood of `t` and
    -- contains `σ(t)`.
    have htk := hD0.subset_kappa ht
    obtain ⟨c, d, hct, htd, hU, hσd⟩ : ∃ c d, c ≤ t ∧ t ≤ d ∧ Icc c d ∈ 𝓝 t ∧ sigma t ≤ d := by
      by_cases hσ : sigma t = t
      · obtain ⟨c, d, hct, htd, hU⟩ := exists_Icc_mem_nhds t
        exact ⟨c, d, hct, htd, hU, by rw [hσ]; exact htd⟩
      · have hlt : t < sigma t := lt_of_le_of_ne (le_sigma t) (Ne.symm hσ)
        obtain ⟨c, hct, hU⟩ := exists_Icc_mem_nhds_of_lt hlt
        exact ⟨c, sigma t, hct, hlt.le, hU, le_rfl⟩
    have hcd : c ≤ d := hct.trans htd
    have hσU : sigma t ∈ Icc c d := ⟨hct.trans (le_sigma t), hσd⟩
    have htU : t ∈ Icc c d := ⟨hct, htd⟩
    intro ε hε
    set δ := ε / 4 with hδ
    have hδpos : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hF' c d) δ hδpos)
    have hd : ∀ m ≥ N, ∀ r ∈ Icc c d ∩ D, ‖F' m r - F' N r‖ ≤ 2 * δ := fun m hm r hr ↦ by
      have h1 := hN m hm r hr; have h2 := hN N le_rfl r hr
      rw [dist_eq_norm] at h1 h2
      calc ‖F' m r - F' N r‖ = ‖(G' r - F' N r) - (G' r - F' m r)‖ := by congr 1; abel
        _ ≤ ‖G' r - F' N r‖ + ‖G' r - F' m r‖ := norm_sub_le _ _
        _ ≤ 2 * δ := by linarith
    filter_upwards [hU, (hF N).hasChainDerivAt t ht δ hδpos] with s hs hsN
    set ν := nu (sigma t) s
    have hm : ∀ m ≥ N, ‖(F m (sigma t) - F N (sigma t)) - (F m s - F N s)‖ ≤ 2 * δ * |ν| :=
      fun m hm' ↦ by
        simpa using ((hF m).sub (hF N)).norm_sub_le_abs hs hσU (M := 2 * δ)
          fun r hr ↦ hd m hm' r ⟨hr.1, hr.2.1⟩
    have hlim : ‖(G (sigma t) - F N (sigma t)) - (G s - F N s)‖ ≤ 2 * δ * |ν| := by
      refine le_of_tendsto (f := fun m ↦ ‖(F m (sigma t) - F N (sigma t)) - (F m s - F N s)‖)
        ?_ (eventually_atTop.mpr ⟨N, hm⟩)
      exact ((((hFG _).sub tendsto_const_nhds).sub ((hFG _).sub tendsto_const_nhds))).norm
    have h3 : ‖F' N t - G' t‖ ≤ δ := by
      have := hN N le_rfl t ⟨htU, ht⟩; rw [dist_eq_norm, norm_sub_rev] at this; exact this.le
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

end TimeScale.MeasureChain
