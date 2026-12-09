/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Extensions.MeasureChain

/-!
# Pospíšil's lexicographic measure chain (Bohner & Peterson, Example 8.8)

Let `{a_k}` be increasing and `{d_k}` positive. The book's chain
`T = {(k, τ) ∈ ℕ₀ × ℝ : a_k ≤ τ ≤ a_{k+1}}` (`TimeScale.Pospisil.Chain`) carries the
lexicographic order (`TimeScale.Pospisil.LexLE`) and
`ν((k, ξ), (l, η)) = ξ - η + ∑_{i=l+1}^k d_i` (`TimeScale.Pospisil.nu`).

Lean proves that it is a measure chain by exhibiting it as one already known: the map
`(k, τ) ↦ τ + D_k` with `D_k = d_1 + ⋯ + d_k` (`TimeScale.Pospisil.embed`) is an order
isomorphism onto the time scale `⋃ₖ [a_k + D_k, a_{k+1} + D_k]` (`TimeScale.Pospisil.timeScale`),
and `ν` is the difference of the embedding, which is the measure chain `ν` of a time scale
(Example 8.7). The forward jump and graininess are `TimeScale.Pospisil.sigma_embed` and
`TimeScale.Pospisil.mu_embed`.

Lean asks `a_k → ∞` (`hunb`), so that the image is closed; the book does not state it.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.Pospisil

variable {a d : ℕ → ℝ}

/-- The points `(k, τ)` with `a_k ≤ τ ≤ a_{k+1}`. -/
abbrev Chain (a : ℕ → ℝ) : Type := {p : ℕ × ℝ // a p.1 ≤ p.2 ∧ p.2 ≤ a (p.1 + 1)}

/-- The lexicographic order: `(k, ξ) ≼ (l, η)` iff `k < l`, or `k = l` and `ξ ≤ η`. -/
def LexLE (p q : Chain a) : Prop := p.1.1 < q.1.1 ∨ (p.1.1 = q.1.1 ∧ p.1.2 ≤ q.1.2)

/-- The accumulated event sizes `D_k = d_1 + ⋯ + d_k`. -/
def D (d : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.Ioc 0 k, d i

/-- The book's `ν((k, ξ), (l, η)) = ξ - η + ∑_{i=l+1}^k d_i`, with
`∑_{i=l+1}^k = -∑_{i=k+1}^l` for `k < l`. -/
def nu (d : ℕ → ℝ) (p q : Chain a) : ℝ :=
  p.1.2 - q.1.2 + if q.1.1 ≤ p.1.1 then ∑ i ∈ Finset.Ioc q.1.1 p.1.1, d i
    else -∑ i ∈ Finset.Ioc p.1.1 q.1.1, d i

/-- The embedding `(k, τ) ↦ τ + D_k` into `ℝ`. -/
def embed (d : ℕ → ℝ) (p : Chain a) : ℝ := p.1.2 + D d p.1.1

/-- The forward jump: `σ(k, τ) = (k + 1, τ)` if `τ = a_{k+1}`, else `(k, τ)`. -/
noncomputable def sigma (ha : Monotone a) (p : Chain a) : Chain a :=
  open scoped Classical in
  if h : p.1.2 = a (p.1.1 + 1) then ⟨(p.1.1 + 1, p.1.2), h.ge, h.le.trans (ha (Nat.le_succ _))⟩
  else p

theorem D_succ (k : ℕ) : D d (k + 1) = D d k + d (k + 1) := by
  simp only [D]
  exact Finset.sum_Ioc_succ_top (Nat.zero_le k) _

variable (hd : ∀ k, 0 < d k)
include hd

theorem D_strictMono : StrictMono (D d) :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [D_succ]; linarith [hd (k + 1)]

theorem D_nonneg (k : ℕ) : 0 ≤ D d k :=
  Finset.sum_nonneg fun i _ ↦ (hd i).le

omit hd in
theorem sum_Ioc_eq {l k : ℕ} (hlk : l ≤ k) : ∑ i ∈ Finset.Ioc l k, d i = D d k - D d l := by
  simp only [D]
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le l) hlk]
  ring

omit hd in
/-- `ν` is the difference of the embedding. -/
theorem nu_eq (p q : Chain a) : nu d p q = embed d p - embed d q := by
  simp only [nu, embed]
  split_ifs with h
  · rw [sum_Ioc_eq h]; ring
  · rw [sum_Ioc_eq (not_le.mp h).le]; ring

variable (ha : Monotone a)
include ha

theorem embed_lt_of_fst_lt {p q : Chain a} (h : p.1.1 < q.1.1) : embed d p < embed d q := by
  simp only [embed]
  have h1 : a (p.1.1 + 1) ≤ a q.1.1 := ha h
  have h2 : D d p.1.1 < D d (p.1.1 + 1) := D_strictMono hd (Nat.lt_succ_self _)
  have h3 : D d (p.1.1 + 1) ≤ D d q.1.1 := (D_strictMono hd).monotone h
  linarith [p.2.2, q.2.1]

/-- The lexicographic order is the order of the embedding. -/
theorem lexLE_iff (p q : Chain a) : LexLE p q ↔ embed d p ≤ embed d q := by
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact (embed_lt_of_fst_lt hd ha h).le
    · simp only [embed]; rw [h1]; linarith
  · intro h
    by_contra hn
    simp only [LexLE, not_or, not_and, not_lt, not_le] at hn
    rcases hn.1.lt_or_eq with hlt | heq
    · exact absurd h (not_le.mpr (embed_lt_of_fst_lt hd ha hlt))
    · have := hn.2 heq.symm
      simp only [embed] at h
      rw [heq] at h
      linarith

variable (hunb : ∀ B, ∃ k, B < a k)
include hunb

omit hd ha hunb in
/-- The image `⋃ₖ [a_k + D_k, a_{k+1} + D_k]` of the embedding is a time scale. -/
def timeScale (hd : ∀ k, 0 < d k) (ha : Monotone a) (hunb : ∀ B, ∃ k, B < a k) : TimeScale where
  carrier := ⋃ k, Icc (a k + D d k) (a (k + 1) + D d k)
  isClosed' := by
    refine LocallyFinite.isClosed_iUnion (fun x ↦ ?_) fun _ ↦ isClosed_Icc
    obtain ⟨K, hK⟩ := hunb (x + 1)
    refine ⟨Iio (x + 1), Iio_mem_nhds (by linarith), (Set.finite_lt_nat K).subset ?_⟩
    rintro i ⟨y, ⟨hy, _⟩, hyx⟩
    by_contra hiK
    have : a K ≤ a i := ha (not_lt.mp hiK)
    have := D_nonneg hd i
    simp only [mem_Iio] at hyx
    linarith
  nonempty' := ⟨a 0 + D d 0, mem_iUnion.mpr ⟨0, le_rfl, by linarith [ha (Nat.zero_le 1)]⟩⟩

theorem mem_timeScale_iff (x : ℝ) :
    x ∈ timeScale hd ha hunb ↔ ∃ p : Chain a, embed d p = x := by
  change x ∈ ⋃ k, _ ↔ _
  rw [mem_iUnion]
  constructor
  · rintro ⟨k, h1, h2⟩
    exact ⟨⟨(k, x - D d k), by simp only; linarith, by simp only; linarith⟩, by simp [embed]⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.1.1, by simp only [embed]; linarith [p.2.1], by simp only [embed]; linarith [p.2.2]⟩

theorem embed_mem (p : Chain a) : embed d p ∈ timeScale hd ha hunb :=
  (mem_timeScale_iff hd ha hunb _).mpr ⟨p, rfl⟩

/-- **Example 8.8**: the forward jump of the chain is `σ(k, τ) = (k + 1, τ)` if `τ = a_{k+1}` and
`(k, τ)` otherwise. -/
theorem sigma_embed (p : Chain a) :
    (timeScale hd ha hunb).σ (embed d p) = embed d (sigma ha p) := by
  set T := timeScale hd ha hunb
  by_cases h : p.1.2 = a (p.1.1 + 1)
  · have hs : sigma ha p = ⟨(p.1.1 + 1, p.1.2), h.ge, h.le.trans (ha (Nat.le_succ _))⟩ := by
      simp only [sigma, h, ↓reduceDIte]
    rw [hs]
    set q : Chain a := ⟨(p.1.1 + 1, p.1.2), h.ge, h.le.trans (ha (Nat.le_succ _))⟩
    have hlt : embed d p < embed d q := embed_lt_of_fst_lt hd ha (Nat.lt_succ_self _)
    have hq := embed_mem hd ha hunb q
    refine le_antisymm (T.sigma_le_of_lt hq hlt) ?_
    rw [T.sigma_eq_sInf ⟨_, hq, hlt⟩]
    refine le_csInf ⟨_, hq, hlt⟩ ?_
    rintro u ⟨hu, hpu⟩
    obtain ⟨r, rfl⟩ := (mem_timeScale_iff hd ha hunb u).mp hu
    rw [← lexLE_iff hd ha]
    have hnot : ¬LexLE r p := fun h' ↦ absurd ((lexLE_iff hd ha r p).mp h') (not_le.mpr hpu)
    simp only [LexLE, not_or, not_and, not_lt, not_le] at hnot
    rcases hnot.1.lt_or_eq with hk | hk
    · rcases (Nat.succ_le_of_lt hk).lt_or_eq with hk' | hk'
      · exact Or.inl hk'
      · have hk'' : p.1.1 + 1 = r.1.1 := hk'
        exact Or.inr ⟨hk'', by simp only [q]; rw [h, hk'']; exact r.2.1⟩
    · have := hnot.2 hk.symm
      have h2 := r.2.2
      rw [← hk, ← h] at h2
      linarith
  · have hs : sigma ha p = p := by simp [sigma, h]
    rw [hs]
    have hlt : p.1.2 < a (p.1.1 + 1) := lt_of_le_of_ne p.2.2 h
    refine ((T.isRightDense_iff (embed_mem hd ha hunb p)).mpr fun ε hε ↦ ?_).sigma_eq
    set δ := min (ε / 2) (a (p.1.1 + 1) - p.1.2)
    have hδ : 0 < δ := lt_min (by positivity) (by linarith)
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ a (p.1.1 + 1) - p.1.2 := min_le_right _ _
    refine ⟨embed d (⟨(p.1.1, p.1.2 + δ), by simp only; linarith [p.2.1], by simp only; linarith⟩ :
      Chain a), embed_mem hd ha hunb _, ?_, ?_⟩ <;> simp only [embed] <;> linarith

/-- **Example 8.8**: the graininess is `d_{k+1}` at `(k, a_{k+1})` and `0` elsewhere. -/
theorem mu_embed (p : Chain a) :
    (timeScale hd ha hunb).μ (embed d p) = if p.1.2 = a (p.1.1 + 1) then d (p.1.1 + 1) else 0 := by
  rw [μ, sigma_embed]
  by_cases h : p.1.2 = a (p.1.1 + 1)
  · simp only [sigma, h, ↓reduceDIte, ↓reduceIte, embed, D_succ]; ring
  · simp [sigma, h]

/-- **Example 8.8 (Pospíšil)**: the lexicographic chain `{(k, τ) : a_k ≤ τ ≤ a_{k+1}}` with
`ν((k, ξ), (l, η)) = ξ - η + ∑_{i=l+1}^k d_i` is a measure chain: `(k, τ) ↦ τ + D_k` is an order
isomorphism onto the time scale `timeScale`, under which `ν` is the measure chain `ν` of that
time scale (Example 8.7). -/
theorem example_8_8 :
    (∀ p q : Chain a, LexLE p q ↔ embed d p ≤ embed d q) ∧
    Function.Injective (embed (a := a) d) ∧
    (∀ x, x ∈ timeScale hd ha hunb ↔ ∃ p : Chain a, embed d p = x) ∧
    (∀ p q : Chain a, nu d p q = MeasureChain.nu
      (⟨embed d p, embed_mem hd ha hunb p⟩ : timeScale hd ha hunb)
      ⟨embed d q, embed_mem hd ha hunb q⟩) ∧
    (∀ p : Chain a, ((MeasureChain.sigma
      (⟨embed d p, embed_mem hd ha hunb p⟩ : timeScale hd ha hunb) : timeScale hd ha hunb) : ℝ) =
        embed d (sigma ha p)) := by
  refine ⟨lexLE_iff hd ha, fun p q hpq ↦ ?_, mem_timeScale_iff hd ha hunb, fun p q ↦ ?_,
    fun p ↦ ?_⟩
  · have h1 := (lexLE_iff hd ha p q).mpr hpq.le
    have h2 := (lexLE_iff hd ha q p).mpr hpq.ge
    rcases h1 with h1 | ⟨h1, h1'⟩
    · exact absurd hpq (embed_lt_of_fst_lt hd ha h1).ne
    rcases h2 with h2 | ⟨_, h2'⟩
    · exact absurd hpq (embed_lt_of_fst_lt hd ha h2).ne'
    exact Subtype.ext (Prod.ext h1 (le_antisymm h1' h2'))
  · rw [nu_eq, MeasureChain.nu_timeScale]
  · rw [MeasureChain.coe_sigma_timeScale, sigma_embed]

end TimeScale.Pospisil
