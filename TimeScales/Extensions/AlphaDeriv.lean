/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.DeltaDeriv

/-!
# Alpha Derivatives (Bohner & Peterson, §8.3)

Following Ahlbrandt, Bohner and Ridenhour, a *generalized time scale* is a pair `(T, α)`
where `T ⊆ ℝ` is nonempty, every Cauchy sequence in `T` converges to a point of `T` or to a
finite infimum or supremum of `T`, and `α` maps `T` into `T`. The *alpha derivative*
`f^α(t)` replaces `σ` in the definition of the delta derivative by `α`:
`|f(α t) - f(s) - (α t - s) f^α(t)| ≤ ε |α t - s|` for `s` near `t`.

## Main definitions

* `TimeScale.Alpha.GenTimeScale`: a generalized time scale `(T, α)`.
* `TimeScale.Alpha.alphaInterior T α`: the interior `T^{κ_α}` of `T` relative to `α`: the
  points `t ∈ T` with `α(t) ≠ t`, or `α(t) = t` and `t` not isolated.
* `TimeScale.Alpha.HasAlphaDerivAt T α f f' t`: `f` has alpha derivative `f'` at `t`
  (Definition 8.26, without the uniqueness clause, which is Lemma 8.30).
* `TimeScale.Alpha.AlphaDifferentiableAt T α f t`: Definition 8.26 in full: `t ∈ T^{κ_α}` and an
  alpha derivative exists (it is then unique).

## Main results

* `TimeScale.Alpha.hasAlphaDerivAt_of_not_mem_alphaInterior` (Remark 8.29) and
  `TimeScale.Alpha.HasAlphaDerivAt.unique` (Lemma 8.30).
* `TimeScale.Alpha.HasAlphaDerivAt.continuousWithinAt` (Theorem 8.31).
* `TimeScale.Alpha.hasAlphaDerivAt_of_ne` (Theorem 8.32) and
  `TimeScale.Alpha.HasAlphaDerivAt.apply_alpha` (formula (8.7)).
* `TimeScale.Alpha.HasAlphaDerivAt.mul`, `.mul'` (Theorem 8.33), `.inv`, `.div` (Exercise 8.34).
* `TimeScale.Alpha.HasAlphaDerivAt.comp` (Theorem 8.35, chain rule) and
  `TimeScale.Alpha.HasAlphaDerivAt.of_leftInverse` (Theorem 8.37, inverse functions).
* `TimeScale.Alpha.hasAlphaDerivAt_sigma_iff`: with `α = σ` the alpha derivative is the delta
  derivative.
* Examples 8.27 and 8.36.

## Implementation notes

Functions are total maps `ℝ → E`; neighborhoods are taken within `T`. The alpha derivative is
defined for an arbitrary set `T ⊆ ℝ` and map `α`: none of the results of §8.3 uses the
completeness axiom (i), and the "induced time scale" `(g(T), α̃)` of Theorem 8.37 need not
satisfy it (see `FORMALIZATION_NOTES.md`).
-/

@[expose] public section

open Set Filter Topology Asymptotics

namespace TimeScale.Alpha

/-! ### Generalized time scales -/

/-- A *generalized time scale* `(T, α)` (Ahlbrandt, Bohner and Ridenhour; Bohner & Peterson,
§8.3): `T ⊆ ℝ` is nonempty, every Cauchy sequence in `T` converges to a point of `T` or to a
finite infimum or supremum of `T`, and `α` maps `T` into `T`. -/
structure GenTimeScale where
  /-- The underlying set. -/
  carrier : Set ℝ
  /-- The set is nonempty. -/
  nonempty : carrier.Nonempty
  /-- Cauchy sequences in `T` converge in `T`, or to the infimum or the supremum of `T`. -/
  complete : ∀ u : ℕ → ℝ, (∀ n, u n ∈ carrier) → CauchySeq u →
    ∃ x, Tendsto u atTop (𝓝 x) ∧ (x ∈ carrier ∨ IsGLB carrier x ∨ IsLUB carrier x)
  /-- The (generalized) jump function. -/
  α : ℝ → ℝ
  /-- The jump function maps `T` into `T`. -/
  mapsTo : MapsTo α carrier carrier

/-- A time scale with jump function `σ`, or any `α` mapping `T` into `T`, is a generalized time
scale. -/
def _root_.TimeScale.toGenTimeScale (T : TimeScale) (α : ℝ → ℝ)
    (hα : MapsTo α (T : Set ℝ) (T : Set ℝ)) : GenTimeScale where
  carrier := T
  nonempty := T.nonempty
  complete u hu hc := by
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨x, hx, Or.inl (T.isClosed.mem_of_tendsto hx (Eventually.of_forall hu))⟩
  α := α
  mapsTo := hα

/-- The jump operator `σ` maps a time scale into itself. -/
theorem _root_.TimeScale.mapsTo_sigma (T : TimeScale) : MapsTo T.σ (T : Set ℝ) (T : Set ℝ) :=
  fun _ ht ↦ T.sigma_mem ht

/-- The jump operator `ρ` maps a time scale into itself. -/
theorem _root_.TimeScale.mapsTo_rho (T : TimeScale) : MapsTo T.ρ (T : Set ℝ) (T : Set ℝ) :=
  fun _ ht ↦ T.rho_mem ht

/-! ### The interior relative to `α` -/

/-- The interior `T^{κ_α}` of `T` relative to `α`: points `t ∈ T` with `α(t) ≠ t`, or with
`α(t) = t` and `t` not isolated in `T`. -/
def alphaInterior (T : Set ℝ) (α : ℝ → ℝ) : Set ℝ :=
  {t | t ∈ T ∧ (α t ≠ t ∨ AccPt t (𝓟 T))}

/-- **Example 8.27.** For `T = [0, 1] ∪ {-1, 2, 3}`, the point `3` is not in the interior of `T`
relative to `σ`, and `-1` is not in the interior of `T` relative to `ρ`. -/
theorem example_8_27 :
    let T : TimeScale :=
      ⟨Icc 0 1 ∪ {-1, 2, 3}, isClosed_Icc.union (Set.toFinite _).isClosed,
        ⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩⟩
    (3 : ℝ) ∉ alphaInterior T T.σ ∧ (-1 : ℝ) ∉ alphaInterior T T.ρ := by
  intro T
  have hmem : ∀ x, x ∈ T ↔ x ∈ Icc (0 : ℝ) 1 ∪ {-1, 2, 3} := fun _ ↦ Iff.rfl
  -- In a neighborhood of `3` (resp. `-1`) of radius `1/2`, `T` is just that point.
  have hiso : ∀ c : ℝ, (c = 3 ∨ c = -1) → ∀ x ∈ T, |x - c| < 1 / 2 → x = c := by
    intro c hc x hx hxc
    rw [hmem] at hx
    rcases abs_lt.mp hxc with ⟨h1, h2⟩
    rcases hx with ⟨hx0, hx1⟩ | hx
    · rcases hc with rfl | rfl <;> linarith
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hc with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;>
        first | rfl | linarith
  have hnacc : ∀ c : ℝ, (c = 3 ∨ c = -1) → ¬ AccPt c (𝓟 (T : Set ℝ)) := by
    intro c hc hacc
    rw [accPt_iff_nhds] at hacc
    obtain ⟨x, ⟨hxU, hxT⟩, hxne⟩ :=
      hacc (Metric.ball c (1 / 2)) (Metric.ball_mem_nhds _ (by norm_num))
    exact hxne (hiso c hc x hxT (by simpa [Real.dist_eq] using hxU))
  have h3 : (3 : ℝ) ∈ T := by rw [hmem]; simp
  have hm1 : (-1 : ℝ) ∈ T := by rw [hmem]; simp
  have hσ : T.σ 3 = 3 := by
    refine T.sigma_eq_self_of_not_exists ?_
    rintro ⟨s, hs, hlt⟩
    rw [hmem] at hs
    rcases hs with ⟨_, h⟩ | hs
    · linarith
    · simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl <;> norm_num at hlt
  have hρ : T.ρ (-1) = -1 := by
    refine T.rho_eq_self_of_not_exists ?_
    rintro ⟨s, hs, hlt⟩
    rw [hmem] at hs
    rcases hs with ⟨h, _⟩ | hs
    · linarith
    · simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl <;> norm_num at hlt
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h.2 with h | h
    · exact h hσ
    · exact hnacc 3 (Or.inl rfl) h
  · rcases h.2 with h | h
    · exact h hρ
    · exact hnacc (-1) (Or.inr rfl) h

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : Set ℝ} {α : ℝ → ℝ} {f g : ℝ → E} {f' g' : E} {t : ℝ}

/-! ### The alpha derivative -/

/-- `f` has *alpha derivative* `f'` at `t` with respect to `(T, α)` (Bohner & Peterson,
Definition 8.26, (8.5)): for every `ε > 0`, eventually for `s ∈ T` near `t`,
`‖f(α t) - f(s) - (α t - s) • f'‖ ≤ ε |α t - s|`. The uniqueness required in Definition 8.26
holds on `alphaInterior T α` (Lemma 8.30); see `AlphaDifferentiableAt`. -/
def HasAlphaDerivAt (T : Set ℝ) (α : ℝ → ℝ) (f : ℝ → E) (f' : E) (t : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ s in 𝓝[T] t, ‖f (α t) - f s - (α t - s) • f'‖ ≤ ε * |α t - s|

/-- `f` is *alpha differentiable* at `t` (Definition 8.26): `t ∈ T^{κ_α}` and `f` has an alpha
derivative at `t`. -/
def AlphaDifferentiableAt (T : Set ℝ) (α : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : Prop :=
  t ∈ alphaInterior T α ∧ ∃ f', HasAlphaDerivAt T α f f' t

/-- The alpha derivative `f^α(t)` (junk value `0` if `f` is not alpha differentiable at `t`). -/
noncomputable def alphaDeriv (T : Set ℝ) (α : ℝ → ℝ) (f : ℝ → E) (t : ℝ) : E :=
  open scoped Classical in
  if h : AlphaDifferentiableAt T α f t then h.2.choose else 0

/-- The alpha derivative as a little-o statement. -/
theorem hasAlphaDerivAt_iff_isLittleO :
    HasAlphaDerivAt T α f f' t ↔
      (fun s ↦ f (α t) - f s - (α t - s) • f') =o[𝓝[T] t] fun s ↦ α t - s := by
  rw [isLittleO_iff]
  simp only [Real.norm_eq_abs]
  rfl

alias ⟨HasAlphaDerivAt.isLittleO, HasAlphaDerivAt.of_isLittleO⟩ := hasAlphaDerivAt_iff_isLittleO

/-- With `α = σ` on a time scale, the alpha derivative is the delta derivative. -/
theorem hasAlphaDerivAt_sigma_iff (T : TimeScale) :
    HasAlphaDerivAt (T : Set ℝ) T.σ f f' t ↔ T.HasDeltaDerivAt f f' t :=
  Iff.rfl

theorem HasAlphaDerivAt.congr_of_eventuallyEq (h : HasAlphaDerivAt T α f f' t)
    (heq : f =ᶠ[𝓝[T] t] g) (hα : f (α t) = g (α t)) : HasAlphaDerivAt T α g f' t := by
  intro ε hε
  filter_upwards [h ε hε, heq] with s hs hfg
  rwa [← hα, ← hfg]

theorem HasAlphaDerivAt.congr (h : HasAlphaDerivAt T α f f' t) (hαt : α t ∈ T)
    (heq : ∀ s ∈ T, f s = g s) : HasAlphaDerivAt T α g f' t :=
  h.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall heq) (heq _ hαt)

theorem hasAlphaDerivAt_const (c : E) : HasAlphaDerivAt T α (fun _ ↦ c) 0 t := by
  intro ε hε
  filter_upwards with s
  simp only [sub_self, smul_zero, norm_zero]
  positivity

theorem hasAlphaDerivAt_id : HasAlphaDerivAt T α (fun s : ℝ ↦ s) 1 t := by
  intro ε hε
  filter_upwards with s
  simp only [smul_eq_mul, mul_one, sub_self, norm_zero]
  positivity

theorem HasAlphaDerivAt.add (hf : HasAlphaDerivAt T α f f' t) (hg : HasAlphaDerivAt T α g g' t) :
    HasAlphaDerivAt T α (f + g) (f' + g') t := by
  refine HasAlphaDerivAt.of_isLittleO ?_
  refine (hf.isLittleO.add hg.isLittleO).congr_left fun s ↦ ?_
  simp only [Pi.add_apply, smul_add]
  abel

theorem HasAlphaDerivAt.const_smul (c : ℝ) (hf : HasAlphaDerivAt T α f f' t) :
    HasAlphaDerivAt T α (c • f) (c • f') t := by
  refine HasAlphaDerivAt.of_isLittleO ?_
  refine (hf.isLittleO.const_smul_left c).congr_left fun s ↦ ?_
  simp only [Pi.smul_apply, smul_sub, smul_comm c (α t - s)]

theorem HasAlphaDerivAt.neg (hf : HasAlphaDerivAt T α f f' t) :
    HasAlphaDerivAt T α (-f) (-f') t := by
  simpa using hf.const_smul (-1)

theorem HasAlphaDerivAt.sub (hf : HasAlphaDerivAt T α f f' t) (hg : HasAlphaDerivAt T α g g' t) :
    HasAlphaDerivAt T α (f - g) (f' - g') t := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- **Formula (8.7)**: if `f` has alpha derivative `f'` at `t ∈ T`, then
`f(α t) = f(t) + (α t - t) • f'`. -/
theorem HasAlphaDerivAt.apply_alpha (h : HasAlphaDerivAt T α f f' t) (ht : t ∈ T) :
    f (α t) = f t + (α t - t) • f' := by
  have hnorm : ‖f (α t) - f t - (α t - t) • f'‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rcases eq_or_ne (α t - t) 0 with h0 | h0
    · have : α t = t := sub_eq_zero.mp h0
      simp [this, hε.le]
    · have hpos : 0 < |α t - t| := abs_pos.mpr h0
      have := (h (ε / |α t - t|) (div_pos hε hpos)).self_of_nhdsWithin ht
      rw [div_mul_cancel₀ _ hpos.ne'] at this
      linarith
  rw [norm_eq_zero, sub_sub, sub_eq_zero] at hnorm
  exact hnorm

/-- **Remark 8.29**: at an isolated point `t ∈ T` with `α(t) = t`, every value is an alpha
derivative, so no function is alpha differentiable at a point of `T \ T^{κ_α}`. -/
theorem hasAlphaDerivAt_of_not_mem_alphaInterior (ht : t ∈ T) (hnt : t ∉ alphaInterior T α)
    (f : ℝ → E) (L : E) : HasAlphaDerivAt T α f L t := by
  simp only [alphaInterior, mem_ofPred_eq, not_and, not_or, not_not] at hnt
  obtain ⟨hα, hacc⟩ := hnt ht
  rw [accPt_iff_frequently, not_frequently] at hacc
  intro ε hε
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hacc] with s hs hsT
  have : s = t := by by_contra hne; exact hs ⟨hne, hsT⟩
  subst this
  simp [hα]

/-- **Lemma 8.30 (uniqueness)**: on `T^{κ_α}` the alpha derivative is unique. -/
theorem HasAlphaDerivAt.unique (h1 : HasAlphaDerivAt T α f f' t)
    (h2 : HasAlphaDerivAt T α f g' t) (ht : t ∈ alphaInterior T α) : f' = g' := by
  rcases ne_or_eq (α t) t with hα | hα
  · have e2 := h2.apply_alpha ht.1
    rw [h1.apply_alpha ht.1] at e2
    exact smul_right_injective E (sub_ne_zero.mpr hα) (add_left_cancel e2)
  have hacc : AccPt t (𝓟 T) := ht.2.resolve_left (not_not.mpr hα)
  have hnorm : ‖f' - g'‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    have hev : ∀ᶠ s in 𝓝[T] t, ‖(α t - s) • (f' - g')‖ ≤ ε * |α t - s| := by
      filter_upwards [h1 (ε / 2) (half_pos hε), h2 (ε / 2) (half_pos hε)] with s hs1 hs2
      have hid : (α t - s) • (f' - g') =
          (f (α t) - f s - (α t - s) • g') - (f (α t) - f s - (α t - s) • f') := by
        rw [smul_sub]; abel
      rw [hid]
      calc _ ≤ ‖f (α t) - f s - (α t - s) • g'‖ + ‖f (α t) - f s - (α t - s) • f'‖ :=
            norm_sub_le _ _
        _ ≤ ε / 2 * |α t - s| + ε / 2 * |α t - s| := add_le_add hs2 hs1
        _ = ε * |α t - s| := by ring
    rw [eventually_nhdsWithin_iff] at hev
    rw [accPt_iff_frequently] at hacc
    obtain ⟨s, ⟨hsne, hsT⟩, hs⟩ := (hacc.and_eventually hev).exists
    have hs := hs hsT
    rw [norm_smul, Real.norm_eq_abs] at hs
    have hpos : 0 < |α t - s| := abs_pos.mpr (by rw [hα]; exact sub_ne_zero.mpr hsne.symm)
    exact le_of_mul_le_mul_left (by linarith) hpos
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

theorem HasAlphaDerivAt.alphaDeriv_eq (h : HasAlphaDerivAt T α f f' t)
    (ht : t ∈ alphaInterior T α) : alphaDeriv T α f t = f' := by
  have hd : AlphaDifferentiableAt T α f t := ⟨ht, f', h⟩
  simp only [alphaDeriv, hd, ↓reduceDIte]
  exact hd.2.choose_spec.unique h ht

/-- **Lemma 8.30 (existence part)**: at a point of `T^{κ_α}`, a single value satisfying (8.5)
makes `f` alpha differentiable in the sense of Definition 8.26. -/
theorem HasAlphaDerivAt.alphaDifferentiableAt (h : HasAlphaDerivAt T α f f' t)
    (ht : t ∈ alphaInterior T α) : AlphaDifferentiableAt T α f t :=
  ⟨ht, f', h⟩

/-- **Theorem 8.31**: if `f` has an alpha derivative at `t ∈ T`, then `f` is continuous within
`T` at `t`. -/
theorem HasAlphaDerivAt.continuousWithinAt (h : HasAlphaDerivAt T α f f' t) (ht : t ∈ T) :
    ContinuousWithinAt f T t := by
  have hg : Tendsto (fun s : ℝ ↦ α t - s) (𝓝[T] t) (𝓝 (α t - t)) :=
    tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have hR : Tendsto (fun s ↦ f (α t) - f s - (α t - s) • f') (𝓝[T] t) (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp (h.isLittleO.trans_isBigO (hg.isBigO_one ℝ))
  have hlin := (tendsto_const_nhds (x := f (α t))).sub (hg.smul_const f') |>.sub hR
  have he : f (α t) - (α t - t) • f' - 0 = f t := by rw [h.apply_alpha ht]; abel
  rw [he] at hlin
  exact hlin.congr fun s ↦ by abel

/-- **Theorem 8.32**: if `α(t) ≠ t` and `f` is continuous within `T` at `t`, then `f` is alpha
differentiable at `t` with `f^α(t) = (f(α t) - f(t)) / (α t - t)` (8.6). -/
theorem hasAlphaDerivAt_of_ne (hα : α t ≠ t) (hf : ContinuousWithinAt f T t) :
    HasAlphaDerivAt T α f ((α t - t)⁻¹ • (f (α t) - f t)) t := by
  set c := (α t - t)⁻¹ • (f (α t) - f t)
  have hne : α t - t ≠ 0 := sub_ne_zero.mpr hα
  -- `f(α t) - f(s) - (α t - s) c = (f t - f s) + (s - t) c`, and `|α t - s|` stays away from `0`.
  have hid : ∀ s, f (α t) - f s - (α t - s) • c = (f t - f s) + (s - t) • c := by
    intro s
    have : (α t - t) • c = f (α t) - f t := by
      simp only [c, smul_smul, mul_inv_cancel₀ hne, one_smul]
    have h1 : (α t - s) • c = (α t - t) • c - (s - t) • c := by rw [← sub_smul]; ring_nf
    rw [h1, this]; abel
  refine HasAlphaDerivAt.of_isLittleO ?_
  have h0 : Tendsto (fun s ↦ (f t - f s) + (s - t) • c) (𝓝[T] t) (𝓝 0) := by
    have h1 : Tendsto (fun s ↦ f t - f s) (𝓝[T] t) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := f t)).sub hf.tendsto
    have h2 : Tendsto (fun s : ℝ ↦ (s - t) • c) (𝓝[T] t) (𝓝 0) := by
      have : Tendsto (fun s : ℝ ↦ s - t) (𝓝[T] t) (𝓝 0) := by
        simpa using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub_const t :
          Tendsto (fun s : ℝ ↦ s - t) (𝓝[T] t) (𝓝 (t - t)))
      simpa using this.smul_const c
    simpa using h1.add h2
  have hlow : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[T] t] fun s ↦ α t - s := by
    have hg : Tendsto (fun s : ℝ ↦ α t - s) (𝓝[T] t) (𝓝 (α t - t)) :=
      tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    refine (isBigO_const_left_iff_pos_le_norm one_ne_zero).mpr
      ⟨‖α t - t‖ / 2, by positivity, ?_⟩
    exact (hg.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hne)))).mono
      fun _ h ↦ h.le
  simp_rw [hid]
  exact ((isLittleO_one_iff ℝ).mpr h0).trans_isBigO hlow

/-! ### Chain rule and inverse functions -/

/-- **Theorem 8.35 (chain rule)**: let `(T, α)` and `(T₂, α₂)` be related by `g`, mapping `T`
into `T₂`, with `g(α t) = α₂(g t)`. If `g^α(t)` and `w^{α₂}(g t)` exist, then
`(w ∘ g)^α(t) = g^α(t) • w^{α₂}(g t)`. -/
theorem HasAlphaDerivAt.comp {T₂ : Set ℝ} {α₂ : ℝ → ℝ} {g : ℝ → ℝ} {g' : ℝ} {w : ℝ → E}
    {w' : E} (hw : HasAlphaDerivAt T₂ α₂ w w' (g t)) (hg : HasAlphaDerivAt T α g g' t)
    (ht : t ∈ T) (hmaps : MapsTo g T T₂) (hcomm : g (α t) = α₂ (g t)) :
    HasAlphaDerivAt T α (w ∘ g) (g' • w') t := by
  refine HasAlphaDerivAt.of_isLittleO ?_
  have htend : Tendsto g (𝓝[T] t) (𝓝[T₂] (g t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hg.continuousWithinAt ht,
      eventually_nhdsWithin_of_forall fun s hs ↦ hmaps hs⟩
  have h1 := hw.isLittleO.comp_tendsto htend
  -- `α₂(g t) - g s = A_g(s) + (α t - s) g'` is `O(α t - s)`.
  have hB : (fun s ↦ α₂ (g t) - g s) =O[𝓝[T] t] fun s ↦ α t - s := by
    have := hg.isLittleO.isBigO.add ((isBigO_refl (fun s ↦ α t - s) (𝓝[T] t)).const_mul_left g')
    refine this.congr_left fun s ↦ ?_
    simp only [smul_eq_mul, ← hcomm]
    ring
  have h1' := h1.trans_isBigO hB
  have h2 := (hg.isLittleO.smul_isBigO (isBigO_const_one ℝ w' (𝓝[T] t))).congr_right
    fun s ↦ (smul_eq_mul _ _).trans (mul_one _)
  refine (h1'.add h2).congr_left fun s ↦ ?_
  simp only [Function.comp_apply, ← hcomm, smul_smul, sub_mul, sub_smul]
  abel

/-- **Theorem 8.37 (derivative of the inverse function)**: let `T₂ ⊇ g(T)` carry a jump
function `α₂` with `α₂(g t) = g(α t)`, and let `f` be a left inverse of `g` on `T`. If
`t ∈ T^{κ_α}`, `α t ∈ T`, and `g^α(t)` and `f^{α₂}(g t)` exist, then `g^α(t) ≠ 0` and
`f^{α₂}(g t) = 1 / g^α(t)` (8.8). Strict monotonicity of `g` is only needed to define `f`. -/
theorem HasAlphaDerivAt.of_leftInverse {T₂ : Set ℝ} {α₂ : ℝ → ℝ} {g f : ℝ → ℝ} {g' f' : ℝ}
    (hg : HasAlphaDerivAt T α g g' t) (hf : HasAlphaDerivAt T₂ α₂ f f' (g t))
    (ht : t ∈ alphaInterior T α) (hαt : α t ∈ T) (hmaps : MapsTo g T T₂)
    (hcomm : g (α t) = α₂ (g t)) (hfg : ∀ s ∈ T, f (g s) = s) :
    g' ≠ 0 ∧ f' = g'⁻¹ := by
  have h1 : HasAlphaDerivAt T α (fun s ↦ s) (g' • f') t :=
    (hf.comp hg ht.1 hmaps hcomm).congr hαt fun s hs ↦ hfg s hs
  have h2 := h1.unique hasAlphaDerivAt_id ht
  rw [smul_eq_mul] at h2
  exact ⟨left_ne_zero_of_mul_eq_one h2, eq_inv_of_mul_eq_one_right h2⟩

end NormedSpace

/-! ### Product and quotient rules -/

section Ring

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {T : Set ℝ} {α : ℝ → ℝ} {f g : ℝ → A} {f' g' : A} {t : ℝ}

/-- **Theorem 8.33 (product rule)**: `(f g)^α = f^α g(α t) + f g^α` at `t ∈ T`. The functions
take values in any normed `ℝ`-algebra (for instance matrices), as discussed after
Theorem 8.33. -/
theorem HasAlphaDerivAt.mul (hf : HasAlphaDerivAt T α f f' t) (hg : HasAlphaDerivAt T α g g' t)
    (ht : t ∈ T) : HasAlphaDerivAt T α (f * g) (f' * g (α t) + f t * g') t := by
  refine HasAlphaDerivAt.of_isLittleO ?_
  have hfc := hf.continuousWithinAt ht
  have t1 := (hf.isLittleO.mul_isBigO (isBigO_const_one ℝ (g (α t)) (𝓝[T] t))).congr_right
    fun s ↦ mul_one _
  have t2 := ((hfc.tendsto.isBigO_one ℝ).mul_isLittleO hg.isLittleO).congr_right
    fun s ↦ one_mul _
  have h0 : Tendsto (fun s ↦ (f s - f t) * g') (𝓝[T] t) (𝓝 0) := by
    simpa using (hfc.tendsto.sub_const (f t)).mul_const g'
  have t3 := ((isBigO_refl (fun s ↦ α t - s) (𝓝[T] t)).smul_isLittleO
    ((isLittleO_one_iff ℝ).mpr h0)).congr_right fun s ↦ (smul_eq_mul _ _).trans (mul_one _)
  refine ((t1.add t2).add t3).congr_left fun s ↦ ?_
  simp only [Pi.mul_apply, smul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
    smul_sub]
  abel

/-- **Theorem 8.33 (second product rule)**: `(f g)^α = f^α g + f(α t) g^α` at `t ∈ T`. -/
theorem HasAlphaDerivAt.mul' (hf : HasAlphaDerivAt T α f f' t) (hg : HasAlphaDerivAt T α g g' t)
    (ht : t ∈ T) : HasAlphaDerivAt T α (f * g) (f' * g t + f (α t) * g') t := by
  convert hf.mul hg ht using 1
  rw [hf.apply_alpha ht, hg.apply_alpha ht]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  abel

end Ring

section Field

variable {𝕂 : Type*} [NormedField 𝕂] [NormedAlgebra ℝ 𝕂]
variable {T : Set ℝ} {α : ℝ → ℝ} {f g : ℝ → 𝕂} {f' g' : 𝕂} {t : ℝ}

/-- **Exercise 8.34 (reciprocal rule)**: if `g(t) g(α t) ≠ 0`, then
`(1/g)^α = -g^α / (g g(α t))` at `t ∈ T`. -/
theorem HasAlphaDerivAt.inv (hg : HasAlphaDerivAt T α g g' t) (ht : t ∈ T) (hgt : g t ≠ 0)
    (hgα : g (α t) ≠ 0) :
    HasAlphaDerivAt T α (fun s ↦ (g s)⁻¹) (-(g' / (g t * g (α t)))) t := by
  refine HasAlphaDerivAt.of_isLittleO ?_
  have hgc := (hg.continuousWithinAt ht).tendsto
  have hne : ∀ᶠ s in 𝓝[T] t, g s ≠ 0 := hgc.eventually_ne hgt
  have hc : Tendsto (fun s ↦ -(g s * g (α t))⁻¹) (𝓝[T] t) (𝓝 (-(g t * g (α t))⁻¹)) :=
    ((hgc.mul_const _).inv₀ (mul_ne_zero hgt hgα)).neg
  have t1 := ((hc.isBigO_one ℝ).mul_isLittleO hg.isLittleO).congr_right fun s ↦ one_mul _
  have h0 : Tendsto (fun s ↦ g' * ((g t * g (α t))⁻¹ - (g s * g (α t))⁻¹)) (𝓝[T] t) (𝓝 0) := by
    have h := ((hgc.mul_const (g (α t))).inv₀ (mul_ne_zero hgt hgα))
    have := ((tendsto_const_nhds (x := (g t * g (α t))⁻¹)).sub h).const_mul g'
    simpa only [sub_self, mul_zero] using this
  have t2 := ((isBigO_refl (fun s ↦ α t - s) (𝓝[T] t)).smul_isLittleO
    ((isLittleO_one_iff ℝ).mpr h0)).congr_right fun s ↦ (smul_eq_mul _ _).trans (mul_one _)
  refine (t1.add t2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hne] with s hs
  simp only [Algebra.smul_def]
  field_simp
  ring

/-- **Exercise 8.34 (quotient rule)**: if `g(t) g(α t) ≠ 0`, then
`(f/g)^α = (f^α g - f g^α) / (g g(α t))` at `t ∈ T`. -/
theorem HasAlphaDerivAt.div (hf : HasAlphaDerivAt T α f f' t) (hg : HasAlphaDerivAt T α g g' t)
    (ht : t ∈ T) (hgt : g t ≠ 0) (hgα : g (α t) ≠ 0) :
    HasAlphaDerivAt T α (fun s ↦ f s / g s) ((f' * g t - f t * g') / (g t * g (α t))) t := by
  have := hf.mul (hg.inv ht hgt hgα) ht
  convert this using 1
  · ext s; simp [div_eq_mul_inv]
  · field_simp
    ring

end Field

/-! ### Example 8.36 (the discrete chain rule) -/

/-- **Example 8.36**: on `T = ℕ` (as `{1, 2, …}`) with `α(t) = t + 1`, `g(t) = 1/t`, the
induced time scale `g(T) = {1/t}` with `α₂(x) = x / (x + 1)`, and `w(x) = x²`, the chain rule
gives `z^α(t) = w^{α₂}(g t) g^α(t)` for `z = w ∘ g = 1/t²`, where
`w^{α₂}(1/t) = 1/(t + 1) + 1/t` and `g^α(t) = 1/(t + 1) - 1/t`. -/
theorem example_8_36 {t : ℝ} (ht : 1 ≤ t) :
    let T : Set ℝ := Set.range fun n : ℕ ↦ (n : ℝ) + 1
    let α : ℝ → ℝ := fun t ↦ t + 1
    let α₂ : ℝ → ℝ := fun x ↦ x / (x + 1)
    HasAlphaDerivAt T α (fun t ↦ 1 / t) (1 / (t + 1) - 1 / t) t ∧
      HasAlphaDerivAt ((fun t ↦ 1 / t) '' T) α₂ (fun x ↦ x ^ 2) (1 / (t + 1) + 1 / t) (1 / t) ∧
      (t ∈ T → HasAlphaDerivAt T α (fun t ↦ 1 / t ^ 2)
        ((1 / (t + 1) - 1 / t) • (1 / (t + 1) + 1 / t)) t) ∧
      (1 / (t + 1) - 1 / t) * (1 / (t + 1) + 1 / t) = 1 / (t + 1) ^ 2 - 1 / t ^ 2 := by
  intro T α α₂
  have ht0 : t ≠ 0 := by positivity
  have ht1 : t + 1 ≠ 0 := by positivity
  have hg : HasAlphaDerivAt T α (fun t ↦ 1 / t) (1 / (t + 1) - 1 / t) t := by
    have := hasAlphaDerivAt_of_ne (T := T) (α := α) (t := t) (f := fun t : ℝ ↦ 1 / t)
      (by simp [α]) (by simpa [one_div] using (continuousAt_inv₀ ht0).continuousWithinAt)
    simpa [α, smul_eq_mul] using this
  have hcomm : α₂ (1 / t) = 1 / (t + 1) := by
    simp only [α₂]; field_simp; ring
  have hw : HasAlphaDerivAt ((fun t ↦ 1 / t) '' T) α₂ (fun x ↦ x ^ 2) (1 / (t + 1) + 1 / t)
      (1 / t) := by
    have hne : α₂ (1 / t) ≠ 1 / t := by
      rw [hcomm]; intro h; field_simp at h; linarith
    have := hasAlphaDerivAt_of_ne (T := (fun t ↦ 1 / t) '' T) (f := fun x : ℝ ↦ x ^ 2) hne
      (continuous_pow 2).continuousWithinAt
    convert this using 1
    rw [hcomm, smul_eq_mul]
    field_simp
    ring
  refine ⟨hg, hw, fun htT ↦ ?_, by field_simp; ring⟩
  have := hw.comp hg htT (mapsTo_image _ _) (by simp only [α]; rw [hcomm])
  convert this using 1
  ext s; simp [one_div]

/-! ### Exercise 8.28 -/

/-- **Exercise 8.28**: on `T = ℝ`, the jump `α(t) = t` gives the ordinary derivative, while
`α(t) = t + 1` gives the forward difference `f(t + 1) - f(t)` for continuous `f`; mixing both
gives differential-difference operators. -/
theorem exercise_8_28 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {f' : E}
    {t : ℝ} :
    (HasAlphaDerivAt univ id f f' t ↔ HasDerivAt f f' t) ∧
      (ContinuousAt f t → HasAlphaDerivAt univ (· + 1) f (f (t + 1) - f t) t) := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · have e1 : ∀ s, f t - f s - (t - s) • f' = -(f s - f t - (s - t) • f') := fun s ↦ by
      rw [show t - s = -(s - t) by ring, neg_smul]; abel
    have e2 : ∀ s : ℝ, t - s = -(s - t) := fun s ↦ by ring
    rw [hasAlphaDerivAt_iff_isLittleO, hasDerivAt_iff_isLittleO, nhdsWithin_univ]
    simp only [id]
    simp_rw [e1, e2, isLittleO_neg_left, isLittleO_neg_right]
  · have := hasAlphaDerivAt_of_ne (T := univ) (α := (· + 1)) (t := t) (by simp)
      hf.continuousWithinAt
    simpa using this

end TimeScale.Alpha
