/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.TaylorMonomials

/-!
# Higher derivatives and Taylor polynomials on time scales

This file develops real-valued higher delta derivatives and the generalized Taylor
polynomials from Bohner & Peterson, §1.6.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

variable (T : TimeScale)

/-- The `n`-th truncated time scale, using the jump-operator characterization of
`T^{κ^n}`: every one of the first `n` forward shifts belongs to `T^κ`. -/
noncomputable def kappaN : ℕ → Set ℝ
  | 0 => T
  | n + 1 => {t ∈ T | ∀ k < n + 1, (T.σ)^[k] t ∈ T.kappa}

/-- Points of `T^κ` whose forward jump also lies in `T^κ`. -/
def kappa2 : Set ℝ := {t ∈ T.kappa | T.σ t ∈ T.kappa}

/-- The two equivalent descriptions of the twice-truncated time scale. -/
theorem kappa2_eq_kappaN : kappa2 T = kappaN T 2 := by
  ext t
  constructor
  · intro ht
    rcases ht with ⟨htκ, hσκ⟩
    refine ⟨htκ.1, ?_⟩
    intro k hk
    interval_cases k
    · simpa using htκ
    · simpa using hσκ
  · intro ht
    rcases ht with ⟨_, h⟩
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    exact ⟨by simpa using h0, by simpa using h1⟩

variable {T}

/-- Points of `T` below a point of `T^{κ²}` lie in `T^{κ²}`. -/
theorem mem_kappa2_of_le {t t₀ : ℝ} (ht : t ∈ T) (ht₀ : t₀ ∈ kappa2 T) (h : t ≤ t₀) :
    t ∈ kappa2 T := by
  rcases h.lt_or_eq with h | rfl
  · have ht₀T : t₀ ∈ T := ht₀.1.1
    refine ⟨T.mem_kappa_of_lt ht ht₀T h, ?_⟩
    rcases (T.sigma_le_of_lt ht₀T h).lt_or_eq with h' | h'
    · exact T.mem_kappa_of_lt (T.sigma_mem ht) ht₀T h'
    · rw [h']; exact ht₀.1
  · exact ht₀

/-- Points of `T^κ` have a `T`-neighbourhood inside `T^κ`. -/
theorem eventually_mem_kappa {t : ℝ} (ht : t ∈ T.kappa) :
    ∀ᶠ s in 𝓝[(T : Set ℝ)] t, s ∈ T.kappa := by
  by_cases hm : ∃ m ∈ T, m ∉ T.kappa
  · obtain ⟨m, hmT, hmk⟩ := hm
    have hne : t ≠ m := fun h ↦ hmk (h ▸ ht)
    have hmax : ∀ s ∈ T, s ∉ T.kappa → s = m := by
      intro s hs hsk
      have h1 : IsGreatest (T : Set ℝ) s := by
        by_contra h
        exact hsk ⟨hs, fun h' ↦ h h'.1⟩
      have h2 : IsGreatest (T : Set ℝ) m := by
        by_contra h
        exact hmk ⟨hmT, fun h' ↦ h h'.1⟩
      exact le_antisymm (h2.2 h1.1) (h1.2 h2.1)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_ne_nhds hne).filter_mono nhdsWithin_le_nhds] with s hs hsm
    by_contra hk
    exact hsm (hmax s hs hk)
  · push Not at hm
    filter_upwards [self_mem_nhdsWithin] with s hs using hm s hs

variable (T)

/-- The `n`-th iterated delta derivative. -/
noncomputable def iterDeltaDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : ℝ → E) : ℝ → E :=
  (T.deltaDeriv)^[n] f

/-- The generalized Taylor polynomial `g_k(t, s)` (Bohner & Peterson, (1.7)). -/
noncomputable def gPoly : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, t, s => T.deltaIntegral (fun τ ↦ gPoly k (T.σ τ) s) s t

/-- The generalized Taylor polynomial `h_k(t, s)` (Bohner & Peterson, (1.9)). -/
noncomputable def hPoly : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, t, s => T.deltaIntegral (fun τ ↦ hPoly k τ s) s t

@[simp]
theorem kappaN_zero : kappaN T 0 = T :=
  rfl

@[simp]
theorem mem_kappaN_one_iff {t : ℝ} : t ∈ kappaN T 1 ↔ t ∈ T.kappa := by
  simp only [kappaN, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h0 := h.2 0 (by omega)
    simpa [Function.iterate_zero] using h0
  · intro h
    exact ⟨h.1, fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst k
      simpa [Function.iterate_zero] using h⟩

@[simp]
theorem iterDeltaDeriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : iterDeltaDeriv T 0 f = f := by
  simp [iterDeltaDeriv]

@[simp]
theorem iterDeltaDeriv_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : ℝ → E) :
    iterDeltaDeriv T (n + 1) f = iterDeltaDeriv T n (T.deltaDeriv f) := by
  simp [iterDeltaDeriv, Function.iterate_succ_apply]

@[simp]
theorem gPoly_zero_apply (t s : ℝ) : gPoly T 0 t s = 1 :=
  rfl

@[simp]
theorem gPoly_succ_apply (k : ℕ) (t s : ℝ) :
    gPoly T (k + 1) t s = T.deltaIntegral (fun τ ↦ gPoly T k (T.σ τ) s) s t :=
  rfl

@[simp]
theorem hPoly_zero_apply (t s : ℝ) : hPoly T 0 t s = 1 :=
  rfl

@[simp]
theorem hPoly_succ_apply (k : ℕ) (t s : ℝ) :
    hPoly T (k + 1) t s = T.deltaIntegral (fun τ ↦ hPoly T k τ s) s t :=
  rfl

@[simp]
theorem gPoly_succ_self (k : ℕ) (t : ℝ) : gPoly T (k + 1) t t = 0 :=
  T.deltaIntegral_self _ _

@[simp]
theorem hPoly_succ_self (k : ℕ) (t : ℝ) : hPoly T (k + 1) t t = 0 :=
  T.deltaIntegral_self _ _

variable {T}

/-- `g_k(·, s)` is rd-continuous. -/
theorem isRdContinuous_gPoly (k : ℕ) {s : ℝ} (hs : s ∈ T) :
    T.IsRdContinuous (fun τ ↦ gPoly T k τ s) := by
  induction k with
  | zero => exact isRdContinuous_const T 1
  | succ k ih =>
    exact IsRdContinuous.of_continuousOn fun t ht ↦
      (T.hasDeltaDerivAt_deltaIntegral ih.sigmaComp hs ht).continuousWithinAt ht

/-- `h_k(·, s)` is rd-continuous. -/
theorem isRdContinuous_hPoly (k : ℕ) {s : ℝ} (hs : s ∈ T) :
    T.IsRdContinuous (fun τ ↦ hPoly T k τ s) := by
  induction k with
  | zero => exact isRdContinuous_const T 1
  | succ k ih =>
    exact IsRdContinuous.of_continuousOn fun t ht ↦
      (T.hasDeltaDerivAt_deltaIntegral ih hs ht).continuousWithinAt ht

/-- The generalized Taylor polynomials satisfy `g_{k+1}^Δ(t, s) = g_k(σ(t), s)`. -/
theorem hasDeltaDerivAt_gPoly (k : ℕ) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun u ↦ gPoly T (k + 1) u s) (gPoly T k (T.σ t) s) t := by
  exact T.hasDeltaDerivAt_deltaIntegral (isRdContinuous_gPoly k hs).sigmaComp hs ht

/-- The generalized Taylor polynomials satisfy `h_{k+1}^Δ(t, s) = h_k(t, s)`. -/
theorem hasDeltaDerivAt_hPoly (k : ℕ) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun u ↦ hPoly T (k + 1) u s) (hPoly T k t s) t := by
  exact T.hasDeltaDerivAt_deltaIntegral (isRdContinuous_hPoly k hs) hs ht

/-- The first-order case of the Leibniz formula (Theorem 1.32). -/
theorem hasDeltaDerivAt_leibniz_one {f f' g g' : ℝ → ℝ} {t : ℝ}
    (hf : T.HasDeltaDerivAt f (f' t) t) (hg : T.HasDeltaDerivAt g (g' t) t) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ f s * g s) (f' t * g t + f (T.σ t) * g' t) t :=
  hf.mul hg ht

/-- Taylor's formula via `g_k` in the first-order case. -/
theorem taylor_via_gPoly_one {f : ℝ → ℝ} {α t : ℝ} (hα : α ∈ T) (ht : t ∈ T)
    (hderiv : ∀ u ∈ T.kappa, T.HasDeltaDerivAt f (T.deltaDeriv f u) u)
    (hrd : T.IsRdContinuous (T.deltaDeriv f)) :
    f t = gPoly T 0 α t * iterDeltaDeriv T 0 f α +
      T.deltaIntegral (fun τ ↦
        gPoly T 0 (T.σ τ) t * iterDeltaDeriv T 1 f τ) α t := by
  have hI := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrd hderiv hα ht
  simp only [gPoly_zero_apply, iterDeltaDeriv_zero, iterDeltaDeriv_succ, one_mul] at *
  rw [hI]
  ring

/-- Taylor's formula via `h_k` in the first-order case. -/
theorem taylor_via_hPoly_one {f : ℝ → ℝ} {α t : ℝ} (hα : α ∈ T) (ht : t ∈ T)
    (hderiv : ∀ u ∈ T.kappa, T.HasDeltaDerivAt f (T.deltaDeriv f u) u)
    (hrd : T.IsRdContinuous (T.deltaDeriv f)) :
    f t = hPoly T 0 t α * iterDeltaDeriv T 0 f α +
      T.deltaIntegral (fun τ ↦
        hPoly T 0 t (T.σ τ) * iterDeltaDeriv T 1 f τ) α t := by
  have hI := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrd hderiv hα ht
  simp only [hPoly_zero_apply, iterDeltaDeriv_zero, iterDeltaDeriv_succ, one_mul] at *
  rw [hI]
  ring

end TimeScale
