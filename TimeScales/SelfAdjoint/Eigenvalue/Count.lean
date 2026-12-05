/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.Eigenvalue.Oscillation
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The number of eigenvalues (Bohner & Peterson, Theorem 4.105)

## Main statements

* `TimeScale.SelfAdjoint.SLProblem.encard_dirichlet`: `|E| + 1 + d = N` for (4.52).
* `TimeScale.SelfAdjoint.SLProblem.encard_robin`,
  `TimeScale.SelfAdjoint.SLProblem.encard_robin_top`: `|F| = |E| + 1` for
  `δ ≠ 0`.
* `TimeScale.SelfAdjoint.SLProblem.encard_eigenvalues` (Theorem 4.105).

## Implementation notes

Write `N = |[a, b]|`, `d = def(β - αμ(ρ(a)))`, and `E`, `F` for the sets of eigenvalues of
(4.52) and (4.51). The book states Theorem 4.105 without proof.

* Upper bound (`dirichlet_bound`). If `N < ∞`, an eigenfunction of (4.52) for `λ*_{k+1}` has
  `k` generalized zeros in `(a, b)` (Theorem 4.103), none of them at `σ(a)` when `d = 1`, so
  `|E| ≤ N - 1 - d`.
* Lower bound (`card_le_dirichlet`). Theorem 4.104 is applied to combinations of the test
  functions `y₀ = x(·, 0)` (only when `d = 0`) and `Y_p`, `p ∈ s`, where `L(Y_p) = ℓ_p` is the
  Lagrange basis polynomial of a finite set `s` of points of `[ρ(a), b)` with `σ(p) < b` or
  `σ(p) = p`, and `Y_p` has zero initial values at `ρ(a)`. If `y^σ = 0` on `[ρ(a), b)`, then
  `y(σ(ρ(a))) = c₀(β - αμ(ρ(a)))` forces `c₀ = 0`, so `y = 0` on `[ρ(a), b]` and
  `0 = L(y)(p) = c_p` (`exists_test`).
* `δ ≠ 0` (`encard_robin`). By the interlacing `n(λ) = n*(λ) + j(λ)`, above all eigenvalues
  `|F| = |E| + j(λ)`. If `j(λ) = 0` there, the generalized `picone_bound` (with
  `x(b)A(λ)δ ≥ 0`) gives `λ ≤ R(y)` for every large `λ` and a test function `y` with
  `R_a(y) = R_b(y) = 0` orthogonal to the eigenfunctions, which is impossible. Here `p = ρ(b)`
  is allowed, since `R_b(y) = 0` and `y(b) = 0` give `y^Δ(b) = 0`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

namespace SLProblem

variable {T : TimeScale} (P : SLProblem T)

/-- The points of `[a, b]`. -/
def Iab : Set ℝ := {t | t ∈ T ∧ P.a ≤ t ∧ t ≤ P.b}

theorem isRightScattered_of_finite (hfin : P.Iab.Finite) {t : ℝ} (ht : t ∈ T) (hat : P.a ≤ t)
    (htb : t < P.b) : T.IsRightScattered t := by
  rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
  · exfalso
    have hS : {s | s ∈ P.Iab ∧ t < s}.Finite := hfin.subset fun s hs ↦ hs.1
    obtain ⟨m, ⟨⟨-, -, hmb⟩, htm⟩, hmin⟩ := Set.exists_min_image _ id hS
      ⟨P.b, ⟨P.b_mem_T, P.a_lt_b.le, le_rfl⟩, htb⟩
    obtain ⟨s, hsT, hts, hsm⟩ :=
      (T.isRightDense_iff ht).1 ⟨ht, hσ, P.b, P.b_mem_T, htb⟩ (m - t) (by linarith)
    have := hmin s ⟨⟨hsT, hat.trans hts.le, by linarith⟩, hts⟩
    simp only [id] at this
    linarith
  · exact hrs

theorem genZeros_subset_Iab (y : ℝ → ℝ) : P.genZeros y ⊆ P.Iab := by
  rintro t ⟨ht, ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩⟩
  · exact ⟨ht, h1.le, h2.le⟩
  · exact ⟨ht, h1.le, h2⟩

theorem sol_sigma_a_ne_zero {ν : ℝ} (hd : P.β - P.α * T.μ (T.ρ P.a) = 0)
    (hrs : T.IsRightScattered P.a) : P.sol ν (T.σ P.a) ≠ 0 := by
  intro h
  have hx := P.sol_isSolution ν
  have hak := P.mem_kappa_of_le_b P.a_mem P.a_lt_b.le
  have hpos := P.sq_add_sq_pos hx (P.sol_ne_zero ν) hak
  have ha : P.sol ν P.a = 0 := by rw [P.sol_a, hd]
  have hs := sol_sigma hx.1 hak
  rw [h, ha, zero_add] at hs
  have hd' : T.deltaDeriv (P.sol ν) P.a = 0 :=
    (mul_eq_zero.1 hs.symm).resolve_left hrs.mu_pos.ne'
  rw [ha, hd'] at hpos; norm_num at hpos

theorem not_mem_genZeros_b {y : ℝ → ℝ} (hb : y P.b = 0) : P.b ∉ P.genZeros y := by
  rintro ⟨-, ⟨-, h, -⟩ | ⟨-, -, -, h⟩⟩
  · exact lt_irrefl _ h
  · rw [hb, mul_zero] at h; exact lt_irrefl _ h

theorem encard_defect_set :
    {t | t = T.σ P.a ∧ P.β - P.α * T.μ (T.ρ P.a) = 0}.encard =
      defect (P.β - P.α * T.μ (T.ρ P.a)) := by
  unfold defect
  split_ifs with h
  · rw [show {t | t = T.σ P.a ∧ P.β - P.α * T.μ (T.ρ P.a) = 0} = {T.σ P.a} by
      ext t; simp [h], encard_singleton]
  · rw [show {t | t = T.σ P.a ∧ P.β - P.α * T.μ (T.ρ P.a) = 0} = ∅ by
      ext t; simp [h], encard_empty]

/-- An eigenfunction of (4.52) has its generalized zeros in `(a, b) \ D`, where `D = {σ(a)}`
if `x(a) = 0` and `D = ∅` otherwise. -/
theorem genZeros_add_le (hfin : P.Iab.Finite) {e : ℝ} (he : P.sol e P.b = 0) :
    (P.genZeros (P.sol e)).encard + 2 + defect (P.β - P.α * T.μ (T.ρ P.a)) ≤
      P.Iab.encard := by
  have hars := P.isRightScattered_of_finite hfin P.a_mem le_rfl P.a_lt_b
  set S := P.genZeros (P.sol e)
  set D := {t | t = T.σ P.a ∧ P.β - P.α * T.μ (T.ρ P.a) = 0}
  have hsub : S ∪ {P.a} ∪ {P.b} ∪ D ⊆ P.Iab := by
    refine union_subset (union_subset (union_subset (P.genZeros_subset_Iab _) ?_) ?_) ?_
    · rintro t rfl; exact ⟨P.a_mem, le_rfl, P.a_lt_b.le⟩
    · rintro t rfl; exact ⟨P.b_mem_T, P.a_lt_b.le, le_rfl⟩
    · rintro t ⟨rfl, -⟩
      exact ⟨T.sigma_mem P.a_mem, T.le_sigma _, T.sigma_le_of_lt P.b_mem_T P.a_lt_b⟩
  have h1 : Disjoint S {P.a} := by
    rw [disjoint_singleton_right]
    rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> exact lt_irrefl _ h
  have h2 : Disjoint (S ∪ {P.a}) {P.b} := by
    rw [disjoint_singleton_right]
    rintro (h | h)
    · exact P.not_mem_genZeros_b he h
    · exact P.a_lt_b.ne' h
  have h3 : Disjoint (S ∪ {P.a} ∪ {P.b}) D := by
    rw [Set.disjoint_right]
    rintro t ⟨rfl, hd⟩
    have hx0 := P.sol_sigma_a_ne_zero (ν := e) hd hars
    rintro ((h | h) | h)
    · rcases h with ⟨-, ⟨-, -, h⟩ | ⟨-, -, -, h⟩⟩
      · exact hx0 h
      · rw [T.rho_sigma_of_isRightScattered hars, P.sol_a, hd, zero_mul] at h
        exact lt_irrefl _ h
    · exact hars.lt_sigma.ne' h
    · rw [h] at hx0; exact hx0 he
  have := encard_le_encard hsub
  rw [encard_union_eq h3, encard_union_eq h2, encard_union_eq h1, encard_singleton,
    encard_singleton, P.encard_defect_set] at this
  convert this using 2
  rw [add_assoc, one_add_one_eq_two]

/-- The upper bound in Theorem 4.105 for (4.52): `|E| ≤ N - 1 - d`. -/
theorem dirichlet_bound (hfin : P.Iab.Finite) (k : ℕ)
    (hk : (k : ℕ∞) < {ν | P.dirichlet.IsEigenvalue ν}.encard) :
    (k : ℕ∞) + 2 + defect (P.β - P.α * T.μ (T.ρ P.a)) ≤ P.Iab.encard := by
  obtain ⟨S, hSE, hSk⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hk)
  have hSfin : S.Finite := Set.finite_of_encard_eq_coe (k := k + 1) (by rw [hSk]; rfl)
  obtain ⟨l, hlS, hcount⟩ := exists_encard_lt_eq hSfin (k := k)
    (by rw [hSk]; exact_mod_cast Nat.lt_succ_self k)
  have hl : P.sol l P.b = 0 := (P.dirichlet_isEigenvalue_iff l).1 (hSE hlS)
  have hle : (k : ℕ∞) ≤ (P.genZeros (P.sol l)).encard := by
    rw [← hcount, ← zeroCount, P.zeroCount_eq]
    exact encard_le_encard fun e ⟨he, hel⟩ ↦ ⟨hSE he, hel⟩
  exact (add_le_add (add_le_add hle le_rfl) le_rfl).trans (P.genZeros_add_le hfin hl)

/-! ### Test functions for Theorem 4.104 -/

theorem inner_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℝ) {G : ι → ℝ → ℝ}
    (hG : ∀ i, ContinuousOn (G i) (T : Set ℝ)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (T : Set ℝ)) :
    P.inner (fun t ↦ ∑ i ∈ s, c i * G i (T.σ t)) (fun t ↦ f (T.σ t)) =
      ∑ i ∈ s, c i * P.inner (fun t ↦ G i (T.σ t)) (fun t ↦ f (T.σ t)) := by
  unfold inner
  have e : (fun t ↦ (∑ i ∈ s, c i * G i (T.σ t)) * f (T.σ t)) =
      fun t ↦ ∑ i ∈ s, c i * (G i (T.σ t) * f (T.σ t)) := by
    funext t; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e, deltaIntegral_sum_mul s c (fun i ↦ (isRdContinuous_sigma (hG i)).mul
    (isRdContinuous_sigma hf)) P.rho_a_mem P.b_mem_T]

/-- If `‖y^σ‖ = 0`, then `y^σ = 0` on `[ρ(a), b)`. -/
theorem sigma_eq_zero_of_inner_self {y : ℝ → ℝ} (hy : ContinuousOn y (T : Set ℝ))
    (h : P.inner (fun t ↦ y (T.σ t)) (fun t ↦ y (T.σ t)) = 0) :
    ∀ t ∈ T, T.ρ P.a ≤ t → t < P.b → y (T.σ t) = 0 := by
  have hrb := P.rho_a_lt_b
  have hg : T.IsRdContinuous (fun τ ↦ y (T.σ τ) * y (T.σ τ)) :=
    (isRdContinuous_sigma hy).mul (isRdContinuous_sigma hy)
  unfold inner at h
  rw [T.deltaIntegral_of_le _ hrb.le] at h
  have hae := (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun τ ↦ mul_self_nonneg _) (hg.integrableOn_Ico P.rho_a_mem
      P.b_mem_T)).mp h
  intro t ht h1 h2
  exact mul_self_eq_zero.1 (eq_zero_of_ae_eq_zero hg P.b_mem_T hae ht h1 h2)

/-- Linear algebra for the test functions: from more than `k + 1` generators `G_i ∈ 𝔻` with
`R_a(G_i) = 0`, whose combinations satisfying the boundary condition `u y(b) + v y^Δ(b) = 0` are
determined by their values `y^σ` on `[ρ(a), b)`, one gets an admissible `y` with `y^σ ≠ 0`
orthogonal to `k` given functions. -/
theorem exists_test {ι : Type*} [Fintype ι] {k : ℕ} (G : ι → ℝ → ℝ)
    (hG : ∀ i, IsInD T 1 (G i)) (hRa : ∀ i, P.Ra (G i) = 0) (u v : ℝ)
    (hind : ∀ c : ι → ℝ,
      u * ∑ i, c i * G i P.b + v * ∑ i, c i * T.deltaDeriv (G i) P.b = 0 →
      (∀ t ∈ T, T.ρ P.a ≤ t → t < P.b → ∑ i, c i * G i (T.σ t) = 0) → c = 0)
    (xs : Fin k → ℝ → ℝ) (hxs : ∀ j, ContinuousOn (xs j) (T : Set ℝ))
    (hcard : k + 1 < Fintype.card ι) :
    ∃ y, IsInD T 1 y ∧ P.Ra y = 0 ∧ u * y P.b + v * T.deltaDeriv y P.b = 0 ∧
      P.norm (fun t ↦ y (T.σ t)) ≠ 0 ∧
      ∀ j, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs j (T.σ t)) = 0 := by
  classical
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hGc : ∀ i, ContinuousOn (G i) (T : Set ℝ) := fun i ↦ (hG i).continuousOn
  let M : Matrix (Option (Fin k)) ι ℝ := Matrix.of fun r i ↦ match r with
    | none => u * G i P.b + v * T.deltaDeriv (G i) P.b
    | some j => P.inner (fun t ↦ G i (T.σ t)) (fun t ↦ xs j (T.σ t))
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_fin]
    exact hcard)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
  have hrow : ∀ r, ∑ i, M r i * c i = 0 := fun r ↦ by
    have := congrFun hc r
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using this
  set y : ℝ → ℝ := fun t ↦ ∑ i, c i * G i t
  have hyD := (P.isInD_sum Finset.univ (hG i₀) (c := c) hG).1
  have hΔ : ∀ t ∈ T.kappa, T.deltaDeriv y t = ∑ i, c i * T.deltaDeriv (G i) t :=
    fun t ht ↦ P.deltaDeriv_sum _ (hG i₀) c hG ht
  have hB : u * y P.b + v * T.deltaDeriv y P.b = 0 := by
    rw [hΔ _ P.b_mem]
    have := hrow none
    simp only [M, Matrix.of_apply] at this
    rw [← this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨y, hyD, ?_, hB, fun hn ↦ hc0 ?_, fun j ↦ ?_⟩
  · change P.α * y (T.ρ P.a) + P.β * T.deltaDeriv y (T.ρ P.a) = 0
    rw [hΔ _ P.rho_a_mem_kappa, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have := hRa i
    change P.α * G i (T.ρ P.a) + P.β * T.deltaDeriv (G i) (T.ρ P.a) = 0 at this
    linear_combination c i * this
  · have h0 : P.inner (fun t ↦ y (T.σ t)) (fun t ↦ y (T.σ t)) = 0 := by
      have := P.inner_self_pos (f := fun t ↦ y (T.σ t))
      by_contra hne
      have hge : 0 ≤ P.inner (fun t ↦ y (T.σ t)) (fun t ↦ y (T.σ t)) := by
        unfold inner
        exact deltaIntegral_nonneg_of_nonneg P.rho_a_lt_b.le fun t _ _ _ ↦ mul_self_nonneg _
      unfold norm at hn
      rw [Real.sqrt_eq_zero hge] at hn
      exact hne hn
    exact hind c (by rw [← hΔ _ P.b_mem]; exact hB)
      (P.sigma_eq_zero_of_inner_self hyD.continuousOn h0)
  · rw [P.inner_sum_left _ c hGc (hxs j)]
    have := hrow (some j)
    simp only [M, Matrix.of_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Dirichlet eigenvalues from test functions -/

theorem norm_sigma_pos {lam : ℝ} {x : ℝ → ℝ} (hx : P.IsEigenfunction lam x) :
    0 < P.norm (fun t ↦ x (T.σ t)) := by
  unfold norm inner
  apply Real.sqrt_pos.2
  simpa only [sq] using P.integral_sq_pos hx.1 hx.2.2.2

/-- An eigenvalue has an eigenfunction with `‖x^σ‖ = 1`. -/
theorem exists_normalized {lam : ℝ} (h : P.IsEigenvalue lam) :
    ∃ x, P.IsEigenfunction lam x ∧ P.norm (fun t ↦ x (T.σ t)) = 1 := by
  obtain ⟨x, hx⟩ := h
  have hn := P.norm_sigma_pos hx
  set n := P.norm (fun t ↦ x (T.σ t)) with hn_def
  have hsol : IsSolution T 1 (fun t ↦ P.q t + lam) 0 (fun s ↦ n⁻¹ * x s) := by
    convert hx.1.linear_comb hx.1 n⁻¹ 0 using 1
    funext s; ring
  have hΔ : ∀ t ∈ T.kappa, T.deltaDeriv (fun s ↦ n⁻¹ * x s) t = n⁻¹ * T.deltaDeriv x t :=
    fun t ht ↦ by
      rw [deltaDeriv_eq_comb hx.1.1 hx.1.1 ht (z := fun s ↦ n⁻¹ * x s) (c := n⁻¹) (d := 0)
        (fun s _ ↦ by ring)]
      ring
  refine ⟨fun s ↦ n⁻¹ * x s, ⟨hsol, ?_, ?_, ?_⟩, ?_⟩
  · have := hx.2.1
    unfold Ra at this ⊢
    rw [hΔ _ P.rho_a_mem_kappa]
    linear_combination n⁻¹ * this
  · have := hx.2.2.1
    unfold Rb at this ⊢
    rw [hΔ _ P.b_mem]
    linear_combination n⁻¹ * this
  · obtain ⟨t, ht, hxt⟩ := hx.2.2.2
    exact ⟨t, ht, mul_ne_zero (inv_ne_zero hn.ne') hxt⟩
  · have hge : 0 ≤ P.inner (fun t ↦ x (T.σ t)) (fun t ↦ x (T.σ t)) := by
      unfold inner
      exact deltaIntegral_nonneg_of_nonneg P.rho_a_lt_b.le fun t _ _ _ ↦ mul_self_nonneg _
    have hn2 : P.inner (fun t ↦ x (T.σ t)) (fun t ↦ x (T.σ t)) = n ^ 2 := by
      rw [hn_def, norm, Real.sq_sqrt hge]
    have hi : P.inner (fun t ↦ n⁻¹ * x (T.σ t)) (fun t ↦ n⁻¹ * x (T.σ t)) =
        (n⁻¹) ^ 2 * P.inner (fun t ↦ x (T.σ t)) (fun t ↦ x (T.σ t)) := by
      unfold inner
      rw [← T.deltaIntegral_const_mul]
      congr 1
      funext t; ring
    change Real.sqrt (P.inner (fun t ↦ n⁻¹ * x (T.σ t)) (fun t ↦ n⁻¹ * x (T.σ t))) = 1
    rw [hi, hn2, ← mul_pow, inv_mul_cancel₀ hn.ne', one_pow, Real.sqrt_one]

/-- A `k`-th eigenvalue gives `k + 1` eigenvalues. -/
theorem add_one_le_of_isKth {k : ℕ} {l : ℝ} (h : P.IsKthEigenvalue k l) :
    (k : ℕ∞) + 1 ≤ {ν | P.IsEigenvalue ν}.encard := by
  have hsub : {ν | P.IsEigenvalue ν ∧ ν < l} ∪ {l} ⊆ {ν | P.IsEigenvalue ν} := by
    rintro ν (⟨hν, -⟩ | rfl)
    · exact hν
    · exact h.1
  have := encard_le_encard hsub
  rwa [encard_union_eq (by rw [disjoint_singleton_right]; exact fun h' ↦ lt_irrefl _ h'.2),
    h.2, encard_singleton] at this

/-- Test functions give Dirichlet eigenvalues: if the generators `G` of `exists_test` (for the
condition `y(b) = 0`) number more than `k + 1`, then `λ*_{k+1}` exists. -/
theorem exists_dirichlet_kth {ι : Type*} [Fintype ι] (G : ι → ℝ → ℝ)
    (hG : ∀ i, IsInD T 1 (G i)) (hRa : ∀ i, P.Ra (G i) = 0)
    (hind : ∀ c : ι → ℝ,
      (∀ t ∈ T, T.ρ P.a ≤ t → t < P.b → ∑ i, c i * G i (T.σ t) = 0) → c = 0) :
    ∀ k : ℕ, k + 1 < Fintype.card ι → ∃ l, P.dirichlet.IsKthEigenvalue k l := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  choose ls hls using fun i : Fin k ↦ ih i i.2 (by omega)
  choose xs hxs hnorm using fun i ↦ P.dirichlet.exists_normalized (hls i).1
  obtain ⟨y, hy, hya, hyb, hy0, horth⟩ := P.exists_test G hG hRa 1 0
    (fun c _ h2 ↦ hind c h2) xs (fun j ↦ (hxs j).1.1.continuousOn) hk
  obtain ⟨l, hl, -⟩ := P.dirichlet_le_rayleigh hls hxs hnorm hy hya (by simpa using hyb) hy0
    horth
  exact ⟨l, hl⟩

/-! ### The test functions -/

/-- The points `t ∈ [ρ(a), b)` with `σ(t) < b` or `σ(t) = t`, at which `L(y)` is determined by
the values of `y` on `[ρ(a), b]`. -/
def Q : Set ℝ := {t | t ∈ T ∧ T.ρ P.a ≤ t ∧ t < P.b ∧ (T.σ t < P.b ∨ T.σ t = t)}

omit P in
theorem deltaDeriv_eq_zero_of_eq_zero {f : ℝ → ℝ} {f' t d : ℝ} (ht : t ∈ T) (hd : d ∈ T)
    (htd : t < d) (hσd : T.σ t ≤ d) (hf : T.HasDeltaDerivAt f f' t)
    (h0 : ∀ s ∈ T, t ≤ s → s ≤ d → f s = 0) : f' = 0 := by
  rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
  · exact eq_zero_of_hasDeltaDerivAt_of_eq_zero ht hd htd hσ hf h0
  · have := hf.apply_sigma ht
    rw [h0 _ (T.sigma_mem ht) (T.le_sigma t) hσd, h0 t ht le_rfl htd.le, zero_add,
      smul_eq_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hrs.mu_pos.ne'

/-- If `y = 0` on `[ρ(a), b]`, then `L(y) = 0` on `Q`, and on all of `[ρ(a), b)` if moreover
`y^Δ(b) = 0`. -/
theorem L_eq_zero_of_eq_zero {y : ℝ → ℝ} (hy : IsInD T 1 y)
    (h0 : ∀ t ∈ T, T.ρ P.a ≤ t → t ≤ P.b → y t = 0) {p : ℝ}
    (hp : p ∈ P.Q ∨ (p ∈ T ∧ T.ρ P.a ≤ p ∧ p < P.b ∧ T.deltaDeriv y P.b = 0)) :
    L T 1 P.q y p = 0 := by
  obtain ⟨hpT, hap, hpb⟩ : p ∈ T ∧ T.ρ P.a ≤ p ∧ p < P.b := by
    rcases hp with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ <;> exact ⟨h1, h2, h3⟩
  have hΔ : ∀ s ∈ T, T.ρ P.a ≤ s → s < P.b → quasiDeriv T 1 y s = 0 := by
    intro s hs h1 h2
    unfold quasiDeriv
    rw [Pi.one_apply, one_mul]
    exact deltaDeriv_eq_zero_of_eq_zero hs P.b_mem_T h2 (T.sigma_le_of_lt P.b_mem_T h2)
      (hy.1 s (P.mem_kappa_of_le_b hs h2.le)).hasDeltaDerivAt
      fun r hr h3 h4 ↦ h0 r hr (h1.trans h3) h4
  have hpk := P.mem_kappa2_of_lt_b hpT hpb
  obtain ⟨d, hdT, hpd, hσd, hd0⟩ : ∃ d ∈ T, p < d ∧ T.σ p ≤ d ∧
      ∀ s ∈ T, p ≤ s → s ≤ d → quasiDeriv T 1 y s = 0 := by
    rcases T.sigma_eq_self_or_isRightScattered hpT with h | hrs
    · obtain ⟨d, hdT, hpd, hdb⟩ := (T.isRightDense_iff hpT).1 ⟨hpT, h, P.b, P.b_mem_T, hpb⟩
        (P.b - p) (by linarith)
      exact ⟨d, hdT, hpd, h.le.trans hpd.le, fun s hs h1 h2 ↦
        hΔ s hs (hap.trans h1) (by linarith)⟩
    · refine ⟨T.σ p, T.sigma_mem hpT, hrs.lt_sigma, le_rfl, fun s hs h1 h2 ↦ ?_⟩
      rcases (h2.trans (T.sigma_le_of_lt P.b_mem_T hpb)).lt_or_eq with hsb | rfl
      · exact hΔ s hs (hap.trans h1) hsb
      · unfold quasiDeriv
        rw [Pi.one_apply, one_mul]
        rcases hp with ⟨-, -, -, hσ | hσ⟩ | ⟨-, -, -, hb⟩
        · exact absurd (h2.trans_lt hσ) (lt_irrefl _)
        · exact absurd hσ hrs.lt_sigma.ne'
        · exact hb
  have hd : T.deltaDeriv (quasiDeriv T 1 y) p = 0 :=
    deltaDeriv_eq_zero_of_eq_zero hpT hdT hpd hσd (hy.3 p hpk).hasDeltaDerivAt hd0
  unfold L
  rw [hd, h0 _ (T.sigma_mem hpT) (hap.trans (T.le_sigma p)) (T.sigma_le_of_lt P.b_mem_T hpb),
    mul_zero, add_zero]

theorem selfAdjointHyp_q : SelfAdjointHyp T 1 P.q := by simpa using P.selfAdjointHyp 0

omit P in
/-- The Lagrange basis polynomial of `s` at `p`, as a function. -/
noncomputable def lagr (s : Finset ℝ) (p : ℝ) (t : ℝ) : ℝ := (Lagrange.basis s id p).eval t

theorem lagr_spec (s : Finset ℝ) (p : ℝ) : ∃ Y, IsSolution T 1 P.q (lagr s p) Y ∧
    Y (T.ρ P.a) = 0 ∧ T.deltaDeriv Y (T.ρ P.a) = 0 :=
  exists_isSolution P.selfAdjointHyp_q (IsRdContinuous.of_continuous (Polynomial.continuous _))
    P.rho_a_mem_kappa 0 0

/-- The test function `Y_p`: `L(Y_p) = ℓ_p` (Lagrange basis of `s`) with zero initial values at
`ρ(a)`. -/
noncomputable def testY (s : Finset ℝ) (p : ℝ) : ℝ → ℝ := (P.lagr_spec s p).choose

theorem testY_spec (s : Finset ℝ) (p : ℝ) : IsSolution T 1 P.q (lagr s p) (P.testY s p) ∧
    P.testY s p (T.ρ P.a) = 0 ∧ T.deltaDeriv (P.testY s p) (T.ρ P.a) = 0 :=
  (P.lagr_spec s p).choose_spec

theorem Ra_testY (s : Finset ℝ) (p : ℝ) : P.Ra (P.testY s p) = 0 := by
  unfold Ra; rw [(P.testY_spec s p).2.1, (P.testY_spec s p).2.2]; ring

/-- The `Y_p`, `p ∈ s ⊆ Q`, are independent modulo functions with `y^σ = 0` on `[ρ(a), b)`. -/
theorem testY_ind (s : Finset ℝ) (hs : ∀ p ∈ s, p ∈ T ∧ T.ρ P.a ≤ p ∧ p < P.b) (c : s → ℝ)
    (hQ : (∀ p ∈ s, p ∈ P.Q) ∨ (P.δ ≠ 0 ∧ P.γ * ∑ i, c i * P.testY s i P.b +
      P.δ * ∑ i, c i * T.deltaDeriv (P.testY s i) P.b = 0))
    (h : ∀ t ∈ T, T.ρ P.a ≤ t → t < P.b → ∑ i, c i * P.testY s i (T.σ t) = 0) : c = 0 := by
  have hY := fun p ↦ P.testY_spec s p
  obtain ⟨hyD, hL⟩ := P.isInD_sum Finset.univ (hY 0).1.1 (c := c)
    (f := fun i : s ↦ P.testY s i) (fun i ↦ (hY i).1.1)
  have hz := eq_zero_of_sigma_eq_zero hyD.continuousOn P.rho_a_mem h
  have h0 : ∀ t ∈ T, T.ρ P.a ≤ t → t ≤ P.b → ∑ i, c i * P.testY s i t = 0 := by
    intro t ht h1 h2
    rcases h1.lt_or_eq with h1 | rfl
    · exact hz t ht h1 h2
    · exact Finset.sum_eq_zero fun i _ ↦ by rw [(hY i).2.1, mul_zero]
  have hp : ∀ i : s, (i : ℝ) ∈ P.Q ∨ ((i : ℝ) ∈ T ∧ T.ρ P.a ≤ i ∧ (i : ℝ) < P.b ∧
      T.deltaDeriv (fun t ↦ ∑ i, c i * P.testY s i t) P.b = 0) := by
    intro i
    rcases hQ with hQ | ⟨hδ, hbc⟩
    · exact Or.inl (hQ i i.2)
    · refine Or.inr ⟨(hs i i.2).1, (hs i i.2).2.1, (hs i i.2).2.2, ?_⟩
      rw [P.deltaDeriv_sum _ (hY 0).1.1 c (fun i : s ↦ (hY i).1.1) P.b_mem]
      rw [h0 _ P.b_mem_T P.rho_a_lt_b.le le_rfl, mul_zero, zero_add] at hbc
      exact (mul_eq_zero.1 hbc).resolve_left hδ
  funext i
  have hi := hs i i.2
  have hLi := P.L_eq_zero_of_eq_zero hyD h0 (hp i)
  rw [hL i (P.mem_kappa2_of_lt_b hi.1 hi.2.2)] at hLi
  rw [Pi.zero_apply, ← hLi, Finset.sum_eq_single i]
  · have e := Lagrange.eval_basis_self (v := id) (Set.injOn_id _) i.2
    rw [id] at e
    rw [(hY i).1.2 i (P.mem_kappa2_of_lt_b hi.1 hi.2.2), lagr, e, mul_one]
  · intro j _ hji
    have e := Lagrange.eval_basis_of_ne (v := id) (fun h' ↦ hji (Subtype.ext h')) i.2
    rw [id] at e
    rw [(hY j).1.2 i (P.mem_kappa2_of_lt_b hi.1 hi.2.2), lagr, e, mul_zero]
  · intro h'; exact absurd (Finset.mem_univ i) h'

/-- The generators `y₀ = x(·, 0)` and `Y_p`, `p ∈ s`. -/
noncomputable def gen (s : Finset ℝ) (i : Option s) : ℝ → ℝ :=
  Option.elim i (P.sol 0) (fun p ↦ P.testY s p)

theorem gen_isInD (s : Finset ℝ) (i : Option s) : IsInD T 1 (P.gen s i) := by
  cases i
  · exact (P.sol_isSolution 0).1
  · exact (P.testY_spec s _).1.1

theorem Ra_gen (s : Finset ℝ) (i : Option s) : P.Ra (P.gen s i) = 0 := by
  cases i
  · change P.α * P.sol 0 (T.ρ P.a) + P.β * T.deltaDeriv (P.sol 0) (T.ρ P.a) = 0
    rw [P.sol_rho_a, P.deltaDeriv_sol_rho_a]; ring
  · exact P.Ra_testY s _

/-- If `β - αμ(ρ(a)) ≠ 0`, then `y₀` and the `Y_p` are independent modulo functions with
`y^σ = 0` on `[ρ(a), b)`. -/
theorem gen_ind (hd : P.β - P.α * T.μ (T.ρ P.a) ≠ 0) (s : Finset ℝ)
    (hs : ∀ p ∈ s, p ∈ T ∧ T.ρ P.a ≤ p ∧ p < P.b) (c : Option s → ℝ)
    (hQ : (∀ p ∈ s, p ∈ P.Q) ∨ (P.δ ≠ 0 ∧ P.γ * ∑ i, c i * P.gen s i P.b +
      P.δ * ∑ i, c i * T.deltaDeriv (P.gen s i) P.b = 0))
    (h : ∀ t ∈ T, T.ρ P.a ≤ t → t < P.b → ∑ i, c i * P.gen s i (T.σ t) = 0) : c = 0 := by
  have hyD := (P.isInD_sum Finset.univ (P.gen_isInD s none) (c := c) (P.gen_isInD s)).1
  have hΔ := P.deltaDeriv_sum Finset.univ (P.gen_isInD s none) c (P.gen_isInD s)
    P.rho_a_mem_kappa
  have hσ := sol_sigma hyD P.rho_a_mem_kappa
  have ha := h _ P.rho_a_mem le_rfl P.rho_a_lt_b
  beta_reduce at hσ
  rw [ha, hΔ] at hσ
  have hval : ∀ i : s, P.gen s (some i) (T.ρ P.a) = 0 := fun i ↦ (P.testY_spec s i).2.1
  have hder : ∀ i : s, T.deltaDeriv (P.gen s (some i)) (T.ρ P.a) = 0 :=
    fun i ↦ (P.testY_spec s i).2.2
  simp only [Fintype.sum_option, hval, hder, mul_zero, Finset.sum_const_zero, add_zero] at hσ
  change 0 = c none * P.sol 0 (T.ρ P.a) + T.μ (T.ρ P.a) * (c none *
    T.deltaDeriv (P.sol 0) (T.ρ P.a)) at hσ
  rw [P.sol_rho_a, P.deltaDeriv_sol_rho_a] at hσ
  have hc0 : c none = 0 := by
    have : c none * (P.β - P.α * T.μ (T.ρ P.a)) = 0 := by linear_combination -hσ
    exact (mul_eq_zero.1 this).resolve_right hd
  have hsome := P.testY_ind s hs (fun i ↦ c (some i)) (by
    rcases hQ with hQ | ⟨hδ, hbc⟩
    · exact Or.inl hQ
    · refine Or.inr ⟨hδ, ?_⟩
      rwa [Fintype.sum_option, Fintype.sum_option, hc0, zero_mul, zero_mul, zero_add,
        zero_add] at hbc) fun t ht h1 h2 ↦ by
    have := h t ht h1 h2
    rwa [Fintype.sum_option, hc0, zero_mul, zero_add] at this
  funext i
  cases i
  · exact hc0
  · exact congrFun hsome _

/-! ### The number of Dirichlet eigenvalues -/

/-- Lower bound for (4.52): `|s| ≤ |E| + d` for finite `s ⊆ Q`. -/
theorem card_le_dirichlet (s : Finset ℝ) (hs : ∀ p ∈ s, p ∈ P.Q) :
    (s.card : ℕ∞) ≤
      {ν | P.dirichlet.IsEigenvalue ν}.encard + defect (P.β - P.α * T.μ (T.ρ P.a)) := by
  have hsQ : ∀ p ∈ s, p ∈ T ∧ T.ρ P.a ≤ p ∧ p < P.b := fun p hp ↦
    ⟨(hs p hp).1, (hs p hp).2.1, (hs p hp).2.2.1⟩
  unfold defect
  split_ifs with hd
  · rcases Nat.lt_or_ge s.card 2 with h | h
    · calc (s.card : ℕ∞) ≤ (1 : ℕ) := by exact_mod_cast (by omega : s.card ≤ 1)
        _ ≤ _ := by rw [Nat.cast_one]; exact le_add_self
    · obtain ⟨l, hl⟩ := P.exists_dirichlet_kth (fun i : s ↦ P.testY s i)
        (fun i ↦ (P.testY_spec s i).1.1) (fun i ↦ P.Ra_testY s i)
        (fun c ↦ P.testY_ind s hsQ c (Or.inl hs))
        (s.card - 2) (by rw [Fintype.card_coe]; omega)
      have := P.dirichlet.add_one_le_of_isKth hl
      calc (s.card : ℕ∞) = ((s.card - 2 : ℕ) : ℕ∞) + 1 + 1 := by norm_cast; omega
        _ ≤ _ := add_le_add this le_rfl
  · rcases Nat.eq_zero_or_pos s.card with h | h
    · rw [h, Nat.cast_zero]; exact bot_le
    · obtain ⟨l, hl⟩ := P.exists_dirichlet_kth (P.gen s) (P.gen_isInD s) (P.Ra_gen s)
        (fun c ↦ P.gen_ind hd s hsQ c (Or.inl hs)) (s.card - 1)
        (by rw [Fintype.card_option, Fintype.card_coe]; omega)
      have := P.dirichlet.add_one_le_of_isKth hl
      rw [add_zero]
      calc (s.card : ℕ∞) = ((s.card - 1 : ℕ) : ℕ∞) + 1 := by norm_cast; omega
        _ ≤ _ := this

omit P in
theorem exists_finset_of_le {S : Set ℝ} {k : ℕ} (hk : (k : ℕ∞) ≤ S.encard) :
    ∃ s : Finset ℝ, (∀ p ∈ s, p ∈ S) ∧ s.card = k := by
  obtain ⟨S', hS', hc⟩ := exists_subset_encard_eq hk
  have hfin : S'.Finite := finite_of_encard_eq_coe hc
  refine ⟨hfin.toFinset, fun p hp ↦ hS' (hfin.mem_toFinset.1 hp), ?_⟩
  have := hfin.encard_eq_coe_toFinset_card
  rw [hc] at this
  exact_mod_cast this.symm

theorem le_dirichlet_of_le_Q {k : ℕ} (hk : (k : ℕ∞) ≤ P.Q.encard) :
    (k : ℕ∞) ≤
      {ν | P.dirichlet.IsEigenvalue ν}.encard + defect (P.β - P.α * T.μ (T.ρ P.a)) := by
  obtain ⟨s, hs, hsk⟩ := exists_finset_of_le hk
  rw [← hsk]
  exact P.card_le_dirichlet s hs

theorem Iab_diff_subset_Q : P.Iab \ {P.b, T.ρ P.b} ⊆ P.Q := by
  rintro t ⟨⟨ht, hat, htb⟩, hne⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  have htb' : t < P.b := lt_of_le_of_ne htb hne.1
  refine ⟨ht, P.rho_a_le_a.trans hat, htb', ?_⟩
  rcases T.sigma_eq_self_or_isRightScattered ht with h | hrs
  · exact Or.inr h
  · left
    refine lt_of_le_of_ne (T.sigma_le_of_lt P.b_mem_T htb') fun h ↦ hne.2 ?_
    rw [← h, T.rho_sigma_of_isRightScattered hrs]

theorem Iab_le_Q : P.Iab.encard ≤ P.Q.encard + 2 := by
  have h1 : P.Iab ⊆ (P.Iab \ {P.b, T.ρ P.b}) ∪ {P.b, T.ρ P.b} := fun t ht ↦ by
    by_cases h : t ∈ ({P.b, T.ρ P.b} : Set ℝ)
    · exact Or.inr h
    · exact Or.inl ⟨ht, h⟩
  have h2 : ({P.b, T.ρ P.b} : Set ℝ).encard ≤ 2 :=
    (encard_insert_le _ _).trans (by rw [encard_singleton]; rfl)
  calc P.Iab.encard ≤ (P.Iab \ {P.b, T.ρ P.b}).encard + ({P.b, T.ρ P.b} : Set ℝ).encard :=
        (encard_le_encard h1).trans (encard_union_le _ _)
    _ ≤ P.Q.encard + 2 := add_le_add (encard_le_encard P.Iab_diff_subset_Q) h2

theorem Iab_le_Q_of_finite (hfin : P.Iab.Finite) : P.Iab.encard ≤ P.Q.encard + 1 := by
  have hars := P.isRightScattered_of_finite hfin P.a_mem le_rfl P.a_lt_b
  have hls := P.scattered_a hars
  have hρQ : T.ρ P.a ∈ P.Q :=
    ⟨P.rho_a_mem, le_rfl, P.rho_a_lt_b, Or.inl (by rw [P.sigma_rho_a]; exact P.a_lt_b)⟩
  have hρ : T.ρ P.a ∉ P.Iab := fun h ↦ absurd h.2.1 (not_le.2 hls.rho_lt)
  have h1 : P.Iab ⊆ (P.Iab \ {P.b, T.ρ P.b}) ∪ {P.b, T.ρ P.b} := fun t ht ↦ by
    by_cases h : t ∈ ({P.b, T.ρ P.b} : Set ℝ)
    · exact Or.inr h
    · exact Or.inl ⟨ht, h⟩
  have h2 : ({P.b, T.ρ P.b} : Set ℝ).encard ≤ 2 :=
    (encard_insert_le _ _).trans (by rw [encard_singleton]; rfl)
  have h3 : (P.Iab \ {P.b, T.ρ P.b}).encard + 1 ≤ P.Q.encard := by
    have hsub : (P.Iab \ {P.b, T.ρ P.b}) ∪ {T.ρ P.a} ⊆ P.Q :=
      union_subset P.Iab_diff_subset_Q (singleton_subset_iff.2 hρQ)
    have := encard_le_encard hsub
    rwa [encard_union_eq (disjoint_singleton_right.2
      fun (h : T.ρ P.a ∈ P.Iab \ {P.b, T.ρ P.b}) ↦ hρ h.1),
      encard_singleton] at this
  have h4 := (encard_le_encard h1).trans (encard_union_le _ _)
  calc P.Iab.encard ≤ (P.Iab \ {P.b, T.ρ P.b}).encard + 1 + 1 := by
        refine h4.trans ?_
        rw [add_assoc, one_add_one_eq_two]
        exact add_le_add le_rfl h2
    _ ≤ P.Q.encard + 1 := add_le_add h3 le_rfl

theorem two_le_Iab : 2 ≤ P.Iab.encard := by
  have hsub : ({P.a, P.b} : Set ℝ) ⊆ P.Iab := by
    rintro t (rfl | rfl)
    · exact ⟨P.a_mem, le_rfl, P.a_lt_b.le⟩
    · exact ⟨P.b_mem_T, P.a_lt_b.le, le_rfl⟩
  have := encard_le_encard hsub
  rwa [encard_pair P.a_lt_b.ne] at this

/-- The number of eigenvalues of (4.52): `|E| + 1 + d = N`. -/
theorem encard_dirichlet :
    {ν | P.dirichlet.IsEigenvalue ν}.encard + 1 + defect (P.β - P.α * T.μ (T.ρ P.a)) =
      P.Iab.encard := by
  set E := {ν | P.dirichlet.IsEigenvalue ν}
  have hd : defect (P.β - P.α * T.μ (T.ρ P.a)) ≤ 1 := by
    unfold defect; split_ifs <;> simp
  by_cases hfin : P.Iab.Finite
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hfin.encard_lt_top.ne
    have hEle : E.encard ≤ n := by
      by_contra h
      push Not at h
      have := P.dirichlet_bound hfin n h
      rw [← hn] at this
      have h0 : (n : ℕ∞) + 2 ≤ n := le_trans le_self_add this
      norm_cast at h0
      omega
    obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hEle)
    obtain ⟨dd, hdd, hdd1⟩ : ∃ dd : ℕ, defect (P.β - P.α * T.μ (T.ρ P.a)) = dd ∧ dd ≤ 1 := by
      unfold defect; split_ifs
      · exact ⟨1, by simp, le_rfl⟩
      · exact ⟨0, by simp, Nat.zero_le _⟩
    have hN2 := P.two_le_Iab
    rw [← hn] at hN2
    norm_cast at hN2
    have hup : e + 1 + dd ≤ n := by
      rcases Nat.eq_zero_or_pos e with h0 | hpos
      · omega
      · have := P.dirichlet_bound hfin (e - 1) (by rw [← he]; exact_mod_cast (by omega))
        rw [← hn, hdd] at this
        norm_cast at this
        omega
    have hlow : n ≤ e + 1 + dd := by
      have hQ := P.Iab_le_Q_of_finite hfin
      rw [← hn] at hQ
      have hk : ((n - 1 : ℕ) : ℕ∞) ≤ P.Q.encard := by
        rcases eq_or_ne P.Q.encard ⊤ with h | h
        · rw [h]; exact le_top
        · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
          rw [← hm] at hQ ⊢
          norm_cast at hQ ⊢
          omega
      have := P.le_dirichlet_of_le_Q hk
      rw [← he, hdd] at this
      norm_cast at this
      omega
    rw [← he, ← hn, hdd]
    norm_cast
    omega
  · have hinf : P.Iab.encard = ⊤ := encard_eq_top_iff.2 hfin
    have hQ : P.Q.encard = ⊤ := by
      have := P.Iab_le_Q
      rw [hinf, top_le_iff] at this
      by_contra h
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
      rw [← hm] at this
      exact ENat.natCast_ne_top (m + 2) (by exact_mod_cast this)
    have hE : E.encard = ⊤ := by
      by_contra h
      obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.1 h
      have := P.le_dirichlet_of_le_Q (k := e + 2) (by rw [hQ]; exact le_top)
      rw [← he] at this
      have h' := this.trans (add_le_add le_rfl hd)
      norm_cast at h'
      omega
    rw [hE, hinf, top_add, top_add]

/-! ### The number of eigenvalues of (4.51) -/

theorem eigCount_le_encard (lam : ℝ) : P.eigCount lam ≤ {ν | P.IsEigenvalue ν}.encard :=
  encard_le_encard fun _ h ↦ h.1

/-- If every count `eigCount λ` is at most `m`, there are at most `m` eigenvalues. -/
theorem encard_le_of_eigCount_le {m : ℕ∞} (h : ∀ lam, P.eigCount lam ≤ m) :
    {ν | P.IsEigenvalue ν}.encard ≤ m := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  obtain ⟨S, hSF, hS⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have hSfin : S.Finite := finite_of_encard_eq_coe (k := k + 1) (by rw [hS]; rfl)
  obtain ⟨M, hM⟩ := hSfin.bddAbove
  have := (encard_le_encard (s := S) (t := {ν | P.IsEigenvalue ν ∧ ν < M + 1})
    fun ν hν ↦ ⟨hSF hν, (hM hν).trans_lt (by linarith)⟩).trans (h (M + 1))
  rw [hS] at this
  norm_cast at this
  omega

theorem jump_eq_zero_or_one (lam : ℝ) : P.jump lam = 0 ∨ P.jump lam = 1 := by
  unfold jump; split_ifs <;> simp

/-- The points of `[ρ(a), b)`. -/
def QR : Set ℝ := {t | t ∈ T ∧ T.ρ P.a ≤ t ∧ t < P.b}

theorem Iab_le_QR_of_finite (hfin : P.Iab.Finite) : P.Iab.encard ≤ P.QR.encard := by
  have hars := P.isRightScattered_of_finite hfin P.a_mem le_rfl P.a_lt_b
  have hls := P.scattered_a hars
  have hρ : T.ρ P.a ∉ P.Iab := fun h ↦ absurd h.2.1 (not_le.2 hls.rho_lt)
  have h1 : P.Iab ⊆ (P.Iab \ {P.b}) ∪ {P.b} := fun t ht ↦ by
    by_cases h : t = P.b
    · exact Or.inr h
    · exact Or.inl ⟨ht, h⟩
  have hsub : (P.Iab \ {P.b}) ∪ {T.ρ P.a} ⊆ P.QR := by
    refine union_subset ?_ (singleton_subset_iff.2 ⟨P.rho_a_mem, le_rfl, P.rho_a_lt_b⟩)
    rintro t ⟨⟨ht, hat, htb⟩, hne⟩
    exact ⟨ht, P.rho_a_le_a.trans hat, lt_of_le_of_ne htb hne⟩
  have h2 := encard_le_encard hsub
  rw [encard_union_eq (disjoint_singleton_right.2 fun (h : T.ρ P.a ∈ P.Iab \ {P.b}) ↦ hρ h.1),
    encard_singleton] at h2
  calc P.Iab.encard ≤ (P.Iab \ {P.b}).encard + ({P.b} : Set ℝ).encard :=
        (encard_le_encard h1).trans (encard_union_le _ _)
    _ ≤ P.QR.encard := by rw [encard_singleton]; exact h2

/-- Theorem 4.104 for (4.51): with `δ ≠ 0`, an admissible `y` orthogonal to the eigenfunctions
of the `k` eigenvalues of (4.51) below `λ` bounds `λ` if `j(λ) = 0` and `n(λ) = k`. -/
theorem le_rayleigh_of_jump {k : ℕ} {ls : Fin k → ℝ} {xs : Fin k → ℝ → ℝ} (hδ : P.δ ≠ 0)
    (hinj : Function.Injective ls) (hxs : ∀ i, P.IsEigenfunction (ls i) (xs i))
    (hnorm : ∀ i, P.norm (fun t ↦ xs i (T.σ t)) = 1) {y : ℝ → ℝ} (hy : IsInD T 1 y)
    (hya : P.Ra y = 0) (hyb : P.γ * y P.b + P.δ * T.deltaDeriv y P.b = 0)
    (hy0 : P.norm (fun t ↦ y (T.σ t)) ≠ 0)
    (horth : ∀ i, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs i (T.σ t)) = 0) {lam : ℝ}
    (hlt : ∀ i, ls i < lam) (hj : P.jump lam = 0) (hn : P.dirichlet.eigCount lam = k) :
    lam ≤ P.rayleigh y := by
  classical
  have hon := P.orthonormal_eigen hinj hxs hnorm
  have hxb : P.sol lam P.b ≠ 0 ∧ 0 ≤ P.charFun lam * P.sol lam P.b := by
    unfold jump at hj
    split_ifs at hj with h
    · simp at hj
    · push Not at h
      exact ⟨h.1, h.2⟩
  have hδp : 0 < P.δ := P.norm_b.1 hδ
  exact P.le_rayleigh hy hy0 (P.picone_bound (lam := lam) (c := P.γ) (d := P.δ)
    (fun i ↦ (hxs i).1) hon
    (fun i ↦ (hxs i).2.1) P.cd_ne_zero (fun i ↦ (hxs i).2.2.1)
    (Or.inr (Or.inr ⟨hxb.1, mul_nonneg hxb.2 hδp.le⟩)) hlt ((P.zeroCount_eq lam).trans hn) hy
    hya hyb horth)

/-- With `δ ≠ 0` and `N < ∞`, (4.51) has one more eigenvalue than (4.52). -/
theorem encard_robin (hδ : P.δ ≠ 0) (hfin : P.Iab.Finite) :
    {ν | P.IsEigenvalue ν}.encard = {ν | P.dirichlet.IsEigenvalue ν}.encard + 1 := by
  classical
  set F := {ν | P.IsEigenvalue ν} with hF_def
  set E := {ν | P.dirichlet.IsEigenvalue ν} with hE_def
  have hEN := P.encard_dirichlet
  have hNfin := hfin.encard_lt_top.ne
  have hEfin : E.encard ≠ ⊤ := fun h ↦ by
    rw [h, top_add, top_add] at hEN
    exact hNfin hEN.symm
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.1 hEfin
  have hFle : F.encard ≤ e + 1 := P.encard_le_of_eigCount_le fun lam ↦ by
    rw [P.eigCount_eq_add_jump hδ]
    refine add_le_add (he ▸ P.dirichlet.eigCount_le_encard lam) ?_
    rcases P.jump_eq_zero_or_one lam with h | h <;> rw [h]
    exact zero_le_one
  obtain ⟨f, hf⟩ := ENat.ne_top_iff_exists.1
    (ne_top_of_le_ne_top (by exact_mod_cast ENat.natCast_ne_top (e + 1)) hFle)
  have hFfin : F.Finite := finite_of_encard_eq_coe hf.symm
  have hEfin' : E.Finite := finite_of_encard_eq_coe he.symm
  obtain ⟨M, hM⟩ := (hFfin.union hEfin').bddAbove
  have hcount : ∀ lam, M < lam → P.eigCount lam = f ∧ P.dirichlet.eigCount lam = e := by
    intro lam hlam
    constructor
    · rw [hf, eigCount]
      congr 1
      ext ν
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hM (Or.inl h)).trans_lt hlam⟩⟩
    · rw [he, eigCount]
      congr 1
      ext ν
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hM (Or.inr h)).trans_lt hlam⟩⟩
  have hj : ∀ lam, M < lam → (f : ℕ∞) = e + P.jump lam := fun lam h ↦ by
    rw [← (hcount lam h).1, ← (hcount lam h).2, P.eigCount_eq_add_jump hδ]
  rcases P.jump_eq_zero_or_one (M + 1) with hj0 | hj1
  swap
  · rw [← hf, ← he, hj _ (lt_add_one M), hj1]
  exfalso
  have hfe : f = e := by
    have := hj _ (lt_add_one M)
    rw [hj0, add_zero] at this
    exact_mod_cast this
  subst hfe
  have hj0' : ∀ lam, M < lam → P.jump lam = 0 := fun lam h ↦ by
    have := hj lam h
    rcases P.jump_eq_zero_or_one lam with h' | h'
    · exact h'
    · rw [h'] at this
      norm_cast at this
      omega
  -- the first `f` eigenvalues of (4.51)
  choose ls hls using fun i : Fin f ↦ exists_encard_lt_eq hFfin (k := i)
    (by rw [← hf]; exact_mod_cast i.2)
  have hkth : ∀ i : Fin f, P.IsKthEigenvalue i (ls i) := fun i ↦ ⟨(hls i).1, (hls i).2⟩
  have hinj : Function.Injective ls := fun i j h ↦ by
    have h1 := P.eigCount_of_isKth (hkth i)
    rw [h, P.eigCount_of_isKth (hkth j)] at h1
    exact Fin.ext (by exact_mod_cast h1.symm)
  choose xs hxs hnorm using fun i ↦ P.exists_normalized (hls i).1
  -- the test functions
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hNfin
  have hQR := P.Iab_le_QR_of_finite hfin
  rw [← hn] at hQR
  obtain ⟨s, hs, hsn⟩ := exists_finset_of_le hQR
  have hsQ : ∀ p ∈ s, p ∈ T ∧ T.ρ P.a ≤ p ∧ p < P.b := hs
  have hxsc : ∀ j, ContinuousOn (xs j) (T : Set ℝ) := fun j ↦ (hxs j).1.1.continuousOn
  obtain ⟨y, hy, hya, hyb, hy0, horth⟩ : ∃ y, IsInD T 1 y ∧ P.Ra y = 0 ∧
      P.γ * y P.b + P.δ * T.deltaDeriv y P.b = 0 ∧ P.norm (fun t ↦ y (T.σ t)) ≠ 0 ∧
      ∀ j, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs j (T.σ t)) = 0 := by
    rw [← hn] at hEN
    by_cases hd : P.β - P.α * T.μ (T.ρ P.a) = 0
    · rw [show defect (P.β - P.α * T.μ (T.ρ P.a)) = 1 by simp [defect, hd], ← he] at hEN
      norm_cast at hEN
      exact P.exists_test (fun i : s ↦ P.testY s i) (fun i ↦ (P.testY_spec s i).1.1)
        (fun i ↦ P.Ra_testY s i) P.γ P.δ
        (fun c hbc h ↦ P.testY_ind s hsQ c (Or.inr ⟨hδ, hbc⟩) h) xs hxsc
        (by rw [Fintype.card_coe]; omega)
    · rw [show defect (P.β - P.α * T.μ (T.ρ P.a)) = 0 by simp [defect, hd], ← he] at hEN
      norm_cast at hEN
      exact P.exists_test (P.gen s) (P.gen_isInD s) (P.Ra_gen s) P.γ P.δ
        (fun c hbc h ↦ P.gen_ind hd s hsQ c (Or.inr ⟨hδ, hbc⟩) h) xs hxsc
        (by rw [Fintype.card_option, Fintype.card_coe]; omega)
  set lam := max M (P.rayleigh y) + 1
  have hMl : M < lam := by have := le_max_left M (P.rayleigh y); linarith
  have := P.le_rayleigh_of_jump hδ hinj hxs hnorm hy hya hyb hy0 horth
    (fun i ↦ (hM (Or.inl (hls i).1)).trans_lt hMl) (hj0' lam hMl) (hcount lam hMl).2
  have := le_max_right M (P.rayleigh y)
  linarith

theorem encard_robin_top (hδ : P.δ ≠ 0) (hinf : ¬P.Iab.Finite) :
    {ν | P.IsEigenvalue ν}.encard = ⊤ := by
  have hE : {ν | P.dirichlet.IsEigenvalue ν}.encard = ⊤ := by
    have := P.encard_dirichlet
    rw [encard_eq_top_iff.2 hinf, ENat.add_eq_top, ENat.add_eq_top] at this
    rcases this with (h | h) | h
    · exact h
    · exact absurd h ENat.one_ne_top
    · exact absurd h (by unfold defect; split_ifs <;> simp)
  by_contra h
  obtain ⟨f, hf⟩ := ENat.ne_top_iff_exists.1 h
  have : {ν | P.dirichlet.IsEigenvalue ν}.encard ≤ f :=
    P.dirichlet.encard_le_of_eigCount_le fun lam ↦
      calc P.dirichlet.eigCount lam ≤ P.eigCount lam := by
            rw [P.eigCount_eq_add_jump hδ]; exact le_self_add
        _ ≤ _ := P.eigCount_le_encard lam
        _ = f := hf.symm
  rw [hE] at this
  exact absurd this (by simp)

/-- **Theorem 4.105.** The number of eigenvalues of (4.51) is
`|[a, b]| - def(β - αμ(ρ(a))) - def δ`. -/
theorem encard_eigenvalues :
    {lam | P.IsEigenvalue lam}.encard =
      {t | t ∈ T ∧ P.a ≤ t ∧ t ≤ P.b}.encard - defect (P.β - P.α * T.μ (T.ρ P.a)) -
        defect P.δ := by
  change _ = P.Iab.encard - _ - _
  rw [← P.encard_dirichlet]
  obtain ⟨dd, hdd⟩ : ∃ dd : ℕ, defect (P.β - P.α * T.μ (T.ρ P.a)) = dd := by
    unfold defect; split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  rw [hdd]
  by_cases hδ : P.δ = 0
  · have hF : {lam | P.IsEigenvalue lam} = {ν | P.dirichlet.IsEigenvalue ν} := by
      ext ν; exact (P.dirichlet_isEigenvalue_iff_of_delta hδ ν).symm
    rw [hF, show defect P.δ = 1 by simp [defect, hδ]]
    rcases eq_or_ne {ν | P.dirichlet.IsEigenvalue ν}.encard ⊤ with h | h
    · rw [h]; simp
    · obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.1 h
      rw [← he]
      norm_cast
      omega
  · rw [show defect P.δ = 0 by simp [defect, hδ], tsub_zero]
    by_cases hfin : P.Iab.Finite
    · rw [P.encard_robin hδ hfin]
      rcases eq_or_ne {ν | P.dirichlet.IsEigenvalue ν}.encard ⊤ with h | h
      · rw [h]; simp
      · obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.1 h
        rw [← he]
        norm_cast
        omega
    · rw [P.encard_robin_top hδ hfin]
      have hE := P.encard_dirichlet
      rw [encard_eq_top_iff.2 hfin, hdd, ENat.add_eq_top, ENat.add_eq_top] at hE
      rcases hE with (h | h) | h
      · rw [h]; simp
      · exact absurd h ENat.one_ne_top
      · exact absurd h (ENat.natCast_ne_top dd)

end SLProblem

end TimeScale.SelfAdjoint
