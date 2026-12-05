/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.Eigenvalue.Picone

/-!
# Oscillation and comparison theorems, Rayleigh's principle (Bohner & Peterson, §4.5)

## Main definitions

* `TimeScale.SelfAdjoint.SLProblem.IsKthEigenvalue P k λ`: `λ` is an eigenvalue with exactly `k`
  eigenvalues
  below it, i.e. `λ = λ_{k+1}` in the book's numbering `λ₁ < λ₂ < ⋯`.
* `TimeScale.SelfAdjoint.SLProblem.rayleigh P y`: the Rayleigh quotient
  `R(y) = -⟨L(y), y^σ⟩ / ‖y^σ‖²`.

## Main statements

* `TimeScale.SelfAdjoint.SLProblem.zeroCount_eq` (Theorem 4.103).
* `TimeScale.SelfAdjoint.SLProblem.dirichlet_le_rayleigh` (Theorem 4.104).
* `TimeScale.SelfAdjoint.SLProblem.finite_eigenvalues_le`,
  `TimeScale.SelfAdjoint.SLProblem.oscillation` (Theorem 4.106).
* `TimeScale.SelfAdjoint.SLProblem.comparison` (Theorem 4.107).
* `TimeScale.SelfAdjoint.SLProblem.rayleigh_principle` (Theorem 4.108).

## Implementation notes

* Eigenvalues are referred to by the number of eigenvalues below them instead of an enumeration
  `λ₁ < λ₂ < ⋯` (with `λ_p = ∞` when fewer than `p` exist): `λ_{k+1}` is "the" `λ` with
  `IsKthEigenvalue P k λ`. Theorem 4.103 (`λ ∈ (λ*_k, λ*_{k+1}]` ⇒ `n(λ) = k`) is stated as
  `n(λ) = #{λ* eigenvalue of (4.52) : λ* < λ}`.
* Theorem 4.103 is proved by comparing jumps: `n` and the eigenvalue count of (4.52) are left
  continuous, jump by one exactly after the zeros of `x(b, ·)`, and vanish near `-∞`
  (`zeroCount_local`, `eigCount_local`, `eq_of_local`).
* For `δ ≠ 0`, the eigenvalues of (4.51) and (4.52) interlace (`eigCount_eq_add_jump`); this
  replaces the remark after Theorem 4.103 and gives Theorems 4.106 and 4.107.
* The invertibility of the matrix `Z*` of Theorem 4.103 is proved inside `picone_bound`, the
  common core of Theorems 4.104 and 4.108; it is not stated separately.
* Theorem 4.104 is stated for the comparison problem (4.52), whose eigenvalues it bounds (the
  printed constraint under the infimum is partly lost); this is how it is used in the proof of
  Theorem 4.105.
* `def α = 0` if `α ≠ 0` and `def α = 1` if `α = 0` (Theorem 4.105).
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

namespace SLProblem

variable {T : TimeScale} (P : SLProblem T)

/-- `λ` is an eigenvalue of (4.51) with exactly `k` eigenvalues below it (`λ = λ_{k+1}`). -/
def IsKthEigenvalue (k : ℕ) (lam : ℝ) : Prop :=
  P.IsEigenvalue lam ∧ {ν | P.IsEigenvalue ν ∧ ν < lam}.encard = k

/-- The Rayleigh quotient `R(y) = -⟨L(y), y^σ⟩ / ‖y^σ‖²`. -/
noncomputable def rayleigh (y : ℝ → ℝ) : ℝ :=
  -P.inner (L T 1 P.q y) (fun t ↦ y (T.σ t)) / P.norm (fun t ↦ y (T.σ t)) ^ 2

/-- `def α = 0` if `α ≠ 0`, `def α = 1` if `α = 0`. -/
noncomputable def defect (r : ℝ) : ℕ∞ :=
  open scoped Classical in if r = 0 then 1 else 0

/-! ### Continuity in `λ`, eigenvalues bounded below -/

theorem continuous_charFun : Continuous P.charFun :=
  continuous_iff_continuousAt.2 fun lam ↦ by
    obtain ⟨_, _, h, -⟩ := P.hasDerivAt_charFun lam
    exact h.continuousAt

theorem isClosed_eigenvalues : IsClosed {ν | P.IsEigenvalue ν} := by
  simp only [isEigenvalue_iff]
  exact isClosed_eq P.continuous_charFun continuous_const

theorem exists_lower_bound : ∃ L, ∀ ν, P.IsEigenvalue ν → L < ν := by
  obtain ⟨L, hL⟩ := Filter.eventually_atBot.1 P.charFun_pos_atBot
  refine ⟨L, fun ν hν ↦ ?_⟩
  by_contra h
  push Not at h
  rw [isEigenvalue_iff] at hν
  have := hL ν h
  rw [hν] at this
  exact lt_irrefl 0 this

/-- **Theorem 4.106** (first part). The eigenvalues of (4.51) can be arranged as
`-∞ < λ₁ < λ₂ < ⋯`: there are finitely many below any bound. -/
theorem finite_eigenvalues_le (l : ℝ) : {lam | P.IsEigenvalue lam ∧ lam ≤ l}.Finite := by
  obtain ⟨L, hL⟩ := P.exists_lower_bound
  have hc : IsCompact ({ν | P.IsEigenvalue ν} ∩ Icc L l) :=
    isCompact_Icc.inter_left P.isClosed_eigenvalues
  have hd : IsDiscrete ({ν | P.IsEigenvalue ν} ∩ Icc L l) := by
    rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
    intro x _
    rw [inf_principal_eq_bot]
    filter_upwards [P.isolated x] with y hy
    exact fun h ↦ hy h.1
  exact (hc.finite hd).subset fun ν ⟨h1, h2⟩ ↦ ⟨h1, (hL ν h1).le, h2⟩

theorem dirichlet_isEigenvalue_iff (ν : ℝ) :
    P.dirichlet.IsEigenvalue ν ↔ P.sol ν P.b = 0 := by
  rw [isEigenvalue_iff]
  change 1 * P.sol ν P.b + 0 * T.deltaDeriv (P.sol ν) P.b = 0 ↔ _
  simp

/-! ### A discrete intermediate value theorem -/

/-- If `y(u) ≠ 0` and `y(u) y(w) ≤ 0`, then `y` has a zero, or changes sign between `ρ(t)` and
`t`, at some `t ∈ (u, w]`. -/
theorem exists_zero_or_sign_change {y : ℝ → ℝ} (hy : ContinuousOn y (T : Set ℝ)) {u w : ℝ}
    (hu : u ∈ T) (hw : w ∈ T) (huw : u ≤ w) (h : y u * y w ≤ 0) (hu0 : y u ≠ 0) :
    ∃ t ∈ T, u < t ∧ t ≤ w ∧ (y t = 0 ∨ (T.IsLeftScattered t ∧ y (T.ρ t) * y t < 0)) := by
  by_contra hno
  push Not at hno
  have hwin : ∀ s ∈ T, y s ≠ 0 → ∃ δ > 0, ∀ r ∈ T, |r - s| < δ → 0 < y r * y s := by
    intro s hs h0
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.mp (hy s hs) |y s| (abs_pos.2 h0)
    refine ⟨δ, hδ, fun r hr hrs ↦ mul_pos_of_abs_sub_lt ?_⟩
    have := hδ' hr (by rwa [Real.dist_eq])
    rwa [Real.dist_eq] at this
  have key : ∀ s ∈ T, u ≤ s → s ≤ w → 0 < y s * y u := by
    refine T.induction_Icc hu (mul_self_pos.2 hu0) ?_ ?_ ?_
    · intro s hs hus hsw hrs hS
      have hσ := T.sigma_le_of_lt hw hsw
      obtain ⟨h1, h2⟩ := hno _ (T.sigma_mem hs) (hus.trans_lt hrs.lt_sigma) hσ
      have h3 := h2 (T.isLeftScattered_sigma_of_isRightScattered hrs)
      rw [T.rho_sigma_of_isRightScattered hrs] at h3
      have h4 : 0 < y s * y (T.σ s) := by
        rcases h3.lt_or_eq with h5 | h5
        · exact h5
        · rcases mul_eq_zero.1 h5.symm with h6 | h6
          · rw [h6, zero_mul] at hS; exact absurd hS (lt_irrefl 0)
          · exact absurd h6 h1
      nlinarith [mul_pos hS h4, sq_nonneg (y s)]
    · intro s hs _ _ _ hS
      obtain ⟨δ, hδ, hδ'⟩ := hwin s hs (left_ne_zero_of_mul hS.ne')
      refine ⟨δ, hδ, fun r hr hsr hrδ _ ↦ ?_⟩
      have h1 := hδ' r hr (abs_sub_lt_of_mem' hsr.le le_rfl hrδ)
      nlinarith [mul_pos h1 hS, sq_nonneg (y s)]
    · intro s hs hus hsw hld hprev
      obtain ⟨δ, hδ, hδ'⟩ := hwin s hs (hno s hs hus hsw).1
      obtain ⟨r, hr, h1, h2⟩ :=
        (T.isLeftDense_iff hs).1 hld (min δ (s - u)) (lt_min hδ (sub_pos.2 hus))
      have hur : u ≤ r := by linarith [min_le_right δ (s - u)]
      have e1 := hδ' r hr
        (abs_sub_lt_of_mem le_rfl h2.le (by linarith [min_le_left δ (s - u)]))
      have e2 := hprev r hr hur h2
      nlinarith [mul_pos e1 e2, sq_nonneg (y r)]
  have := key w hw huw le_rfl
  linarith [mul_comm (y u) (y w)]

theorem one_le_genZerosIoc_of_sign {y : ℝ → ℝ} (hy : ContinuousOn y (T : Set ℝ)) {u w : ℝ}
    (hu : u ∈ T) (hw : w ∈ T) (hau : P.a ≤ u) (huw : u ≤ w) (h : y u * y w ≤ 0)
    (hu0 : y u ≠ 0) : 1 ≤ (P.genZerosIoc y u w).encard := by
  obtain ⟨t, ht, hut, htw, hz⟩ := exists_zero_or_sign_change hy hu hw huw h hu0
  exact one_le_encard_iff_nonempty.2 ⟨t, ⟨ht, hau.trans_lt hut, htw, hz⟩, hut⟩

/-! ### Theorem 4.103

The twin of `genZerosLe_le`: for `ν` near `λ`, `x(·, ν)` has at least as many generalized zeros
in `(a, s]` as `x(·, λ)`, except for a zero of `x(·, λ)` at `s` that `x(·, ν)` has not reached
yet. Together they show that `n` is locally constant, except at a zero `λ` of `x(b, ·)`,
where it jumps by one. -/

/-- The invariant for the lower bound on the zero count. -/
theorem genZerosLe_ge (lam : ℝ) : ∀ s ∈ T, P.a ≤ s → s ≤ P.b →
    ∀ᶠ ν in 𝓝 lam,
      (P.genZerosLe (P.sol lam) s).encard ≤ (P.genZerosLe (P.sol ν) s).encard + 1 ∧
      ((P.sol lam s = 0 → 0 ≤ P.sol ν s * T.deltaDeriv (P.sol lam) s) →
        (P.genZerosLe (P.sol lam) s).encard ≤ (P.genZerosLe (P.sol ν) s).encard) := by
  have hx := P.sol_isSolution lam
  have hne := P.sol_ne_zero lam
  have hxν : ∀ ν, IsInD T 1 (P.sol ν) := fun ν ↦ (P.sol_isSolution ν).1
  have hD0 : ∀ t ∈ T, t ≤ P.b → P.sol lam t = 0 → T.deltaDeriv (P.sol lam) t ≠ 0 :=
    fun t ht htb h0 h ↦ by
      have := P.sq_add_sq_pos hx hne (P.mem_kappa_of_le_b ht htb)
      rw [h0, h] at this; norm_num at this
  have hunifD : ∀ ε > 0, ∀ᶠ ν in 𝓝 lam, ∀ r ∈ T, T.ρ P.a ≤ r → r ≤ P.b →
      |T.deltaDeriv (P.sol ν) r - T.deltaDeriv (P.sol lam) r| < ε :=
    fun ε hε ↦ (P.sol_unif lam hε).mono fun ν h r hr h1 h2 ↦ (h r hr h1 h2).2
  have hunif : ∀ ε > 0, ∀ᶠ ν in 𝓝 lam, ∀ r ∈ T, T.ρ P.a ≤ r → r ≤ P.b →
      |P.sol ν r - P.sol lam r| < ε :=
    fun ε hε ↦ (P.sol_unif lam hε).mono fun ν h r hr h1 h2 ↦ (h r hr h1 h2).1
  have hsgn : ∀ t ∈ T, P.a ≤ t → t ≤ P.b → P.sol lam t ≠ 0 →
      ∀ᶠ ν in 𝓝 lam, 0 < P.sol ν t * P.sol lam t := fun t ht hat htb h0 ↦
    P.eventually_sol_mul_pos lam ht (P.rho_a_le_a.trans hat) htb h0
  refine T.induction_Icc P.a_mem ?_ ?_ ?_ ?_
  · -- `s = a`
    have e : ∀ y, P.genZerosLe y P.a = ∅ := fun y ↦
      eq_empty_iff_forall_notMem.2 fun t ⟨_, h1, h2, _⟩ ↦ absurd h1 (not_lt.2 h2)
    exact Eventually.of_forall fun ν ↦ ⟨by simp [e], fun _ ↦ by simp [e]⟩
  · -- right-scattered step
    intro s hs has hsb hrs hev
    have hσT := T.sigma_mem hs
    have hlt := hrs.lt_sigma
    have hσb : T.σ s ≤ P.b := T.sigma_le_of_lt P.b_mem_T hsb
    have hμ : 0 < T.μ s := (T.mu_pos_iff s).2 hlt
    have hsk := P.mem_kappa_of_le_b hs hsb.le
    have hs2 := P.mem_kappa2_of_lt_b hs hsb
    have hB := sol_sigma hx.1 hsk
    have hD := P.deltaDeriv_sigma hx hs2
    have hpos := P.sq_add_sq_pos hx hne hsk
    have hsplit : ∀ y, (P.genZerosLe y (T.σ s)).encard =
        (P.genZerosLe y s).encard + (P.genZerosIoc y s (T.σ s)).encard :=
      fun y ↦ P.encard_genZerosLe hlt.le
    have hev2 : ∀ᶠ ν in 𝓝 lam, (P.sol lam s ≠ 0 → 0 < P.sol ν s * P.sol lam s) ∧
        (P.sol lam (T.σ s) ≠ 0 → 0 < P.sol ν (T.σ s) * P.sol lam (T.σ s)) := by
      refine Eventually.and ?_ ?_
      · by_cases h : P.sol lam s = 0
        · exact Eventually.of_forall fun _ h' ↦ absurd h h'
        · exact (hsgn s hs has hsb.le h).mono fun _ h' _ ↦ h'
      · by_cases h : P.sol lam (T.σ s) = 0
        · exact Eventually.of_forall fun _ h' ↦ absurd h h'
        · exact (hsgn _ hσT (has.trans hlt.le) hσb h).mono fun _ h' _ ↦ h'
    filter_upwards [hev, hev2] with ν ⟨h1, h2⟩ ⟨h3, h4⟩
    rw [hsplit, hsplit]
    have hNx1 := P.genZerosIoc_sigma_encard_le_one (y := P.sol lam) (s := s)
    by_cases hB0 : P.sol lam (T.σ s) = 0
    · have hA0 : P.sol lam s ≠ 0 := by
        intro hA
        have hd : T.deltaDeriv (P.sol lam) s = 0 := by
          rw [hB0, hA, zero_add] at hB
          exact (mul_eq_zero.1 hB.symm).resolve_left hμ.ne'
        rw [hA, hd] at hpos; norm_num at hpos
      have hDσ : T.deltaDeriv (P.sol lam) (T.σ s) = T.deltaDeriv (P.sol lam) s := by
        rw [hD, hB0]; ring
      have hAD : P.sol lam s * T.deltaDeriv (P.sol lam) s < 0 := by
        have e : T.μ s * T.deltaDeriv (P.sol lam) s = -P.sol lam s := by linarith
        have h2' : 0 < P.sol lam s ^ 2 := by positivity
        have h3' : P.sol lam s * T.deltaDeriv (P.sol lam) s * T.μ s = -P.sol lam s ^ 2 := by
          linear_combination P.sol lam s * e
        by_contra hc
        push Not at hc
        nlinarith [mul_nonneg hc hμ.le]
      have hg := h2 fun h ↦ absurd h hA0
      have hAν := h3 hA0
      refine ⟨(add_le_add hg hNx1).trans (add_le_add le_self_add le_rfl), fun hnp ↦ ?_⟩
      have hnp' := hnp hB0
      rw [hDσ] at hnp'
      have hNν : 1 ≤ (P.genZerosIoc (P.sol ν) s (T.σ s)).encard := by
        refine P.one_le_genZerosIoc_sigma has hrs ?_
        rcases hnp'.lt_or_eq with h5 | h5
        · right
          by_contra hc
          push Not at hc
          nlinarith [mul_pos hAν h5, mul_nonneg hc (neg_nonneg.2 hAD.le)]
        · left
          refine (mul_eq_zero.1 h5.symm).resolve_right fun h ↦ ?_
          rw [h, mul_zero] at hAD
          exact lt_irrefl 0 hAD
      exact (add_le_add hg hNx1).trans (add_le_add le_rfl hNν)
    · have hBx := h4 hB0
      suffices key : (P.genZerosLe (P.sol lam) s).encard +
          (P.genZerosIoc (P.sol lam) s (T.σ s)).encard ≤
          (P.genZerosLe (P.sol ν) s).encard + (P.genZerosIoc (P.sol ν) s (T.σ s)).encard from
        ⟨key.trans le_self_add, fun _ ↦ key⟩
      by_cases hA0 : P.sol lam s = 0
      · have hNx := P.genZerosIoc_sigma_encard_eq_zero (y := P.sol lam) hrs hB0
          (by rw [hA0, zero_mul])
        rw [hNx, add_zero]
        have hBD : 0 < P.sol ν (T.σ s) * T.deltaDeriv (P.sol lam) s := by
          rw [hB, hA0, zero_add] at hBx; nlinarith
        by_cases hp : P.sol ν s * T.deltaDeriv (P.sol lam) s < 0
        · have hNν : 1 ≤ (P.genZerosIoc (P.sol ν) s (T.σ s)).encard := by
            refine P.one_le_genZerosIoc_sigma has hrs (Or.inr ?_)
            have hD2 : 0 < T.deltaDeriv (P.sol lam) s ^ 2 := by
              have : T.deltaDeriv (P.sol lam) s ≠ 0 := right_ne_zero_of_mul hBD.ne'
              positivity
            by_contra hc; push Not at hc
            nlinarith [mul_neg_of_neg_of_pos hp hBD, mul_nonneg hc hD2.le]
          exact h1.trans (add_le_add le_rfl hNν)
        · push Not at hp
          exact (h2 fun _ ↦ hp).trans le_self_add
      · have hAx := h3 hA0
        have hg := h2 fun h ↦ absurd h hA0
        by_cases hAB : P.sol lam s * P.sol lam (T.σ s) < 0
        · have hNν : 1 ≤ (P.genZerosIoc (P.sol ν) s (T.σ s)).encard := by
            refine P.one_le_genZerosIoc_sigma has hrs (Or.inr ?_)
            nlinarith [mul_pos hAx hBx]
          exact add_le_add hg (hNx1.trans hNν)
        · push Not at hAB
          rw [P.genZerosIoc_sigma_encard_eq_zero (y := P.sol lam) hrs hB0 hAB, add_zero]
          exact hg.trans le_self_add
  · -- right-dense step
    intro t ht hat htb _ hev
    have hrt : T.ρ P.a ≤ t := P.rho_a_le_a.trans hat
    have htk := P.mem_kappa_of_le_b ht htb.le
    have hsplit : ∀ y {s}, t ≤ s → (P.genZerosLe y s).encard =
        (P.genZerosLe y t).encard + (P.genZerosIoc y t s).encard :=
      fun y _ h ↦ P.encard_genZerosLe h
    by_cases h0 : P.sol lam t = 0
    · have hd0 := hD0 t ht htb.le h0
      obtain ⟨δ, hδ, hwx, hwν⟩ :=
        P.exists_sign_window (continuousWithinAt_deltaDeriv hx.1 htk) hd0 hunifD
      refine ⟨δ, hδ, fun s hs hts hsδ hsb ↦ ?_⟩
      have hdx : ∀ r ∈ T, t ≤ r → r < s → 0 < T.deltaDeriv (P.sol lam) r *
          T.deltaDeriv (P.sol lam) t :=
        fun r hr h1 h2 ↦ hwx r hr (abs_sub_lt_of_mem' h1 h2.le hsδ)
      have hNx := P.genZerosIoc_encard_eq_zero_of_nonneg hx.1 ht hsb hdx (by rw [h0, zero_mul])
      have hXs : 0 < P.sol lam s * T.deltaDeriv (P.sol lam) t := by
        have := P.mul_lt_of_deriv hx.1 ht hs hts hsb hdx
        rwa [h0, zero_mul] at this
      have hXs0 : P.sol lam s ≠ 0 := left_ne_zero_of_mul hXs.ne'
      filter_upwards [hev, hsgn s hs (hat.trans hts.le) hsb hXs0] with ν ⟨e1, e2⟩ hν
      suffices key : (P.genZerosLe (P.sol lam) s).encard ≤ (P.genZerosLe (P.sol ν) s).encard
        from ⟨key.trans le_self_add, fun _ ↦ key⟩
      rw [hsplit _ hts.le, hsplit _ hts.le, hNx, add_zero]
      by_cases hp : P.sol ν t * T.deltaDeriv (P.sol lam) t < 0
      · refine e1.trans (add_le_add le_rfl ?_)
        refine P.one_le_genZerosIoc_of_sign (hxν ν).continuousOn ht hs hat hts.le ?_
          (left_ne_zero_of_mul hp.ne)
        have hD2 : 0 < T.deltaDeriv (P.sol lam) t ^ 2 := by positivity
        by_contra hc; push Not at hc
        nlinarith [mul_pos hν hXs, mul_neg_of_neg_of_pos hp (mul_pos hν hXs),
          mul_pos hc hD2]
      · push Not at hp
        exact (e2 fun _ ↦ hp).trans le_self_add
    · obtain ⟨δ, hδ, hwx, hwν⟩ := P.exists_sign_window (hx.1.continuousOn t ht) h0 hunif
      refine ⟨δ, hδ, fun s hs hts hsδ hsb ↦ ?_⟩
      have hNx := P.genZerosIoc_encard_eq_zero_of_sign (y := P.sol lam) ht
        fun r hr h1 h2 ↦ hwx r hr (abs_sub_lt_of_mem' h1 h2 hsδ)
      filter_upwards [hev, hwν] with ν ⟨_, e2⟩ hν
      suffices key : (P.genZerosLe (P.sol lam) s).encard ≤ (P.genZerosLe (P.sol ν) s).encard
        from ⟨key.trans le_self_add, fun _ ↦ key⟩
      rw [hsplit _ hts.le, hsplit _ hts.le, hNx, add_zero]
      exact (e2 fun h ↦ absurd h h0).trans le_self_add
  · -- left-dense step
    intro t ht hat htb hld hprev
    have htk := P.mem_kappa_of_le_b ht htb
    have hpick : ∀ δ > 0, ∃ r₀ ∈ T, P.a ≤ r₀ ∧ t - δ < r₀ ∧ r₀ < t := fun δ hδ ↦ by
      obtain ⟨r₀, hr₀, h1, h2⟩ :=
        (T.isLeftDense_iff ht).1 hld (min δ (t - P.a)) (lt_min hδ (sub_pos.2 hat))
      exact ⟨r₀, hr₀, by linarith [min_le_right δ (t - P.a)],
        by linarith [min_le_left δ (t - P.a)], h2⟩
    by_cases h0 : P.sol lam t = 0
    · have hd0 := hD0 t ht htb h0
      obtain ⟨δ, hδ, hwx, -⟩ :=
        P.exists_sign_window (continuousWithinAt_deltaDeriv hx.1 htk) hd0 hunifD
      obtain ⟨r₀, hr₀, har, htr, hrt₀⟩ := hpick δ hδ
      have hsplit : ∀ y, (P.genZerosLe y t).encard =
          (P.genZerosLe y r₀).encard + (P.genZerosIoc y r₀ t).encard :=
        fun y ↦ P.encard_genZerosLe hrt₀.le
      have hdx : ∀ r ∈ T, r₀ ≤ r → r < t → 0 < T.deltaDeriv (P.sol lam) r *
          T.deltaDeriv (P.sol lam) t :=
        fun r hr h1 h2 ↦ hwx r hr (abs_sub_lt_of_mem h1 h2.le htr)
      have hNx1 := P.genZerosIoc_encard_le_one hx.1 hr₀ htb hdx
      have hXr : P.sol lam r₀ * T.deltaDeriv (P.sol lam) t < 0 := by
        have := P.mul_lt_of_deriv hx.1 hr₀ ht hrt₀ htb hdx
        rwa [h0, zero_mul] at this
      have hXr0 : P.sol lam r₀ ≠ 0 := left_ne_zero_of_mul hXr.ne
      filter_upwards [hprev r₀ hr₀ har hrt₀, hsgn r₀ hr₀ har (hrt₀.le.trans htb) hXr0]
        with ν ⟨_, e2⟩ hν
      have hg := e2 fun h ↦ absurd h hXr0
      rw [hsplit, hsplit]
      refine ⟨(add_le_add hg hNx1).trans (add_le_add le_self_add le_rfl), fun hnp ↦ ?_⟩
      refine add_le_add hg (hNx1.trans ?_)
      refine P.one_le_genZerosIoc_of_sign (hxν ν).continuousOn hr₀ ht har hrt₀.le ?_
        (left_ne_zero_of_mul hν.ne')
      have hnp' := hnp h0
      have hD2 : 0 < T.deltaDeriv (P.sol lam) t ^ 2 := by positivity
      by_contra hc; push Not at hc
      nlinarith [mul_neg_of_pos_of_neg hν hXr, mul_nonneg hnp'
        (neg_nonneg.2 (mul_neg_of_pos_of_neg hν hXr).le), mul_pos hc hD2]
    · obtain ⟨δ, hδ, hwx, hwν⟩ := P.exists_sign_window (hx.1.continuousOn t ht) h0 hunif
      obtain ⟨r₀, hr₀, har, htr, hrt₀⟩ := hpick δ hδ
      have hsplit : ∀ y, (P.genZerosLe y t).encard =
          (P.genZerosLe y r₀).encard + (P.genZerosIoc y r₀ t).encard :=
        fun y ↦ P.encard_genZerosLe hrt₀.le
      have hNx := P.genZerosIoc_encard_eq_zero_of_sign (y := P.sol lam) hr₀
        fun r hr h1 h2 ↦ hwx r hr (abs_sub_lt_of_mem h1 h2 htr)
      have hXr0 : P.sol lam r₀ ≠ 0 :=
        left_ne_zero_of_mul (hwx r₀ hr₀ (abs_sub_lt_of_mem le_rfl hrt₀.le htr)).ne'
      filter_upwards [hprev r₀ hr₀ har hrt₀] with ν ⟨_, e2⟩
      have hg := e2 fun h ↦ absurd h hXr0
      suffices key : (P.genZerosLe (P.sol lam) t).encard ≤ (P.genZerosLe (P.sol ν) t).encard
        from ⟨key.trans le_self_add, fun _ ↦ key⟩
      rw [hsplit, hsplit, hNx, add_zero]
      exact hg.trans le_self_add

theorem encard_genZerosLe_b (y : ℝ → ℝ) :
    (P.genZerosLe y P.b).encard =
      (P.genZeros y).encard + open scoped Classical in if y P.b = 0 then 1 else 0 := by
  by_cases hb : y P.b = 0
  · have e : P.genZerosLe y P.b = P.genZeros y ∪ {P.b} := by
      refine (P.genZerosLe_subset y).antisymm (union_subset (P.genZeros_subset_genZerosLe y) ?_)
      rintro t rfl
      exact ⟨P.b_mem_T, P.a_lt_b, le_rfl, Or.inl hb⟩
    rw [e, encard_union_eq, encard_singleton, ite_eq_left hb]
    rw [disjoint_singleton_right]
    rintro ⟨_, ⟨-, h, -⟩ | ⟨-, -, -, h⟩⟩
    · exact lt_irrefl _ h
    · rw [hb, mul_zero] at h; exact lt_irrefl _ h
  · rw [ite_eq_right hb, add_zero]
    exact congrArg encard ((P.genZerosLe_subset_of_ne y hb).antisymm
      (P.genZeros_subset_genZerosLe y))

/-- If `x(b, λ) = 0`, then `x(b, ν) x^Δ(b, λ)` has the sign of `ν - λ` for `ν` near `λ`. -/
theorem sol_b_sign {lam : ℝ} (h0 : P.sol lam P.b = 0) :
    (∀ᶠ ν in 𝓝[<] lam, P.sol ν P.b * T.deltaDeriv (P.sol lam) P.b < 0) ∧
      ∀ᶠ ν in 𝓝[>] lam, 0 < P.sol ν P.b * T.deltaDeriv (P.sol lam) P.b := by
  obtain ⟨d₀, d₁, h₀, -, hid⟩ := P.hasDerivAt_sol lam P.b_mem_T P.rho_a_lt_b.le le_rfl
  have hpos := P.integral_sq_pos (P.sol_isSolution lam) (P.sol_ne_zero lam)
  set D := T.deltaDeriv (P.sol lam) P.b
  have hd : 0 < d₀ * D := by rw [h0, zero_mul, zero_sub] at hid; linarith
  have hh : HasDerivAt (fun ν ↦ P.sol ν P.b * D) (d₀ * D) lam := h₀.mul_const D
  have hs := (hasDerivAt_iff_tendsto_slope.1 hh).eventually (lt_mem_nhds hd)
  have hs' : ∀ ν, slope (fun ν ↦ P.sol ν P.b * D) lam ν = P.sol ν P.b * D / (ν - lam) := by
    intro ν; rw [slope_def_field, h0, zero_mul, sub_zero]
  constructor
  · filter_upwards [nhdsWithin_mono _ (fun _ h ↦ ne_of_lt h) hs, self_mem_nhdsWithin]
      with ν h1 h2
    rw [hs'] at h1
    rcases div_pos_iff.1 h1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (not_lt.2 (sub_nonpos.2 (le_of_lt h2)))
    · exact h
  · filter_upwards [nhdsWithin_mono _ (fun _ h ↦ ne_of_gt h) hs, self_mem_nhdsWithin]
      with ν h1 h2
    rw [hs'] at h1
    rcases div_pos_iff.1 h1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h (not_lt.2 (sub_nonneg.2 (le_of_lt h2)))

/-- `n` is locally constant, except that it jumps by one just after a zero `λ` of `x(b, ·)`. -/
theorem zeroCount_local (lam : ℝ) :
    (∀ᶠ ν in 𝓝[<] lam, P.zeroCount ν = P.zeroCount lam) ∧
      ∀ᶠ ν in 𝓝[>] lam, P.zeroCount ν =
        P.zeroCount lam + open scoped Classical in if P.sol lam P.b = 0 then 1 else 0 := by
  obtain ⟨-, hle⟩ := P.genZerosLe_le lam P.b P.b_mem_T P.a_lt_b.le le_rfl
  have hge := P.genZerosLe_ge lam P.b P.b_mem_T P.a_lt_b.le le_rfl
  have hn : ∀ ν, P.sol ν P.b ≠ 0 → (P.genZerosLe (P.sol ν) P.b).encard = P.zeroCount ν :=
    fun ν h ↦ by rw [encard_genZerosLe_b, ite_eq_right h, add_zero]; rfl
  by_cases h0 : P.sol lam P.b = 0
  · have hn0 : (P.genZerosLe (P.sol lam) P.b).encard = P.zeroCount lam + 1 := by
      rw [encard_genZerosLe_b, ite_eq_left h0]; rfl
    obtain ⟨hl, hr⟩ := P.sol_b_sign h0
    rw [ite_eq_left h0]
    constructor
    · filter_upwards [nhdsWithin_le_nhds hle, nhdsWithin_le_nhds hge, hl] with ν e1 e2 hν
      have hb : P.sol ν P.b ≠ 0 := left_ne_zero_of_mul hν.ne
      have := le_antisymm (e1.2 h0 hν) e2.1
      rw [hn0, hn ν hb] at this
      exact WithTop.add_right_cancel ENat.one_ne_top this
    · filter_upwards [nhdsWithin_le_nhds hle, nhdsWithin_le_nhds hge, hr] with ν e1 e2 hν
      have hb : P.sol ν P.b ≠ 0 := left_ne_zero_of_mul hν.ne'
      rw [← hn0, ← hn ν hb]
      exact le_antisymm e1.1 (e2.2 fun _ ↦ hν.le)
  · rw [ite_eq_right h0, add_zero]
    have hev : ∀ᶠ ν in 𝓝 lam, P.zeroCount ν = P.zeroCount lam := by
      filter_upwards [hle, hge, P.eventually_sol_mul_pos lam P.b_mem_T P.rho_a_lt_b.le le_rfl h0]
        with ν e1 e2 hν
      rw [← hn ν (left_ne_zero_of_mul hν.ne'), ← hn lam h0]
      exact le_antisymm e1.1 (e2.2 fun h ↦ absurd h h0)
    exact ⟨nhdsWithin_le_nhds hev, nhdsWithin_le_nhds hev⟩

/-- The number of eigenvalues of (4.51) below `λ`. -/
noncomputable def eigCount (lam : ℝ) : ℕ∞ :=
  {ν | P.IsEigenvalue ν ∧ ν < lam}.encard

theorem eigCount_mono {l l' : ℝ} (h : l ≤ l') : P.eigCount l ≤ P.eigCount l' :=
  encard_le_encard fun _ ⟨he, hlt⟩ ↦ ⟨he, hlt.trans_le h⟩

theorem eigCount_add_one_le {e l : ℝ} (he : P.IsEigenvalue e) (h : e < l) :
    P.eigCount e + 1 ≤ P.eigCount l := by
  unfold eigCount
  rw [← encard_singleton e, ← encard_union_eq]
  · refine encard_le_encard (union_subset (fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans h⟩) ?_)
    rintro _ rfl
    exact ⟨he, h⟩
  · rw [disjoint_singleton_right]
    exact fun h' ↦ lt_irrefl _ h'.2

/-- `#{eigenvalues < λ}` is left continuous and jumps by one just after an eigenvalue. -/
theorem eigCount_local (lam : ℝ) :
    (∀ᶠ ν in 𝓝[<] lam, P.eigCount ν = P.eigCount lam) ∧
      ∀ᶠ ν in 𝓝[>] lam, P.eigCount ν =
        P.eigCount lam + open scoped Classical in if P.IsEigenvalue lam then 1 else 0 := by
  obtain ⟨ε, hε, hiso⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (P.isolated lam))
  have hno : ∀ e, |e - lam| < ε → e ≠ lam → ¬P.IsEigenvalue e := fun e h1 h2 ↦
    hiso (by rwa [Real.dist_eq]) h2
  constructor
  · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self lam hε)] with ν ⟨h1, h2⟩
    unfold eigCount
    congr 1
    ext e
    refine ⟨fun ⟨he, hlt⟩ ↦ ⟨he, hlt.trans h2⟩, fun ⟨he, hlt⟩ ↦ ⟨he, ?_⟩⟩
    by_contra hc
    push Not at hc
    exact hno e (abs_sub_lt_of_mem hc hlt.le (by linarith)) hlt.ne he
  · filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right lam hε)] with ν ⟨h1, h2⟩
    have e : {e | P.IsEigenvalue e ∧ e < ν} =
        {e | P.IsEigenvalue e ∧ e < lam} ∪ {e | e = lam ∧ P.IsEigenvalue lam} := by
      ext e
      constructor
      · rintro ⟨he, hlt⟩
        rcases lt_trichotomy e lam with h | h | h
        · exact Or.inl ⟨he, h⟩
        · exact Or.inr ⟨h, h ▸ he⟩
        · exact absurd he (hno e (abs_sub_lt_of_mem' h.le hlt.le (by linarith)) h.ne')
      · rintro (⟨he, hlt⟩ | ⟨rfl, h⟩)
        · exact ⟨he, hlt.trans h1⟩
        · exact ⟨h, h1⟩
    unfold eigCount
    rw [e, encard_union_eq]
    · congr 1
      split_ifs with h
      · rw [show {e | e = lam ∧ P.IsEigenvalue lam} = {lam} by ext e; simp [h],
          encard_singleton]
      · rw [show {e | e = lam ∧ P.IsEigenvalue lam} = ∅ by ext e; simp [h], encard_empty]
    · rw [Set.disjoint_left]
      rintro e ⟨-, hlt⟩ ⟨rfl, -⟩
      exact lt_irrefl _ hlt

theorem eigCount_atBot : ∀ᶠ ν in atBot, P.eigCount ν = 0 := by
  obtain ⟨L, hL⟩ := P.exists_lower_bound
  filter_upwards [eventually_le_atBot L] with ν h
  rw [eigCount, encard_eq_zero, eq_empty_iff_forall_notMem]
  exact fun e ⟨he, hlt⟩ ↦ absurd ((hL e he).trans hlt) (not_lt.2 h)

/-- A real induction: two functions that agree near `-∞`, are left continuous, and have the
same jumps from the right agree everywhere. -/
theorem eq_of_local {g h : ℝ → ℕ∞} (hbot : ∀ᶠ ν in atBot, g ν = h ν)
    (hl : ∀ lam, ∀ᶠ ν in 𝓝[<] lam, g ν = g lam ∧ h ν = h lam)
    (hr : ∀ lam, g lam = h lam → ∀ᶠ ν in 𝓝[>] lam, g ν = h ν) (lam : ℝ) : g lam = h lam := by
  by_contra hne
  set S := {ν | g ν ≠ h ν}
  obtain ⟨L, hL⟩ := Filter.eventually_atBot.1 hbot
  have hS : S.Nonempty := ⟨lam, hne⟩
  have hbdd : BddBelow S := ⟨L, fun s hs ↦ by
    by_contra h; exact hs (hL s (not_le.1 h).le)⟩
  set m := sInf S
  have hm : g m = h m := by
    obtain ⟨ν, ⟨e1, e2⟩, hν⟩ := ((hl m).and self_mem_nhdsWithin).exists
    have : g ν = h ν := by
      by_contra h'
      exact not_le.2 hν (csInf_le hbdd h')
    rw [← e1, ← e2, this]
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hr m hm)
  obtain ⟨s, hs, hsu⟩ := exists_lt_of_csInf_lt hS (show m < u from hu)
  have hms : m < s := (csInf_le hbdd hs).lt_of_ne fun h' ↦ hs (h' ▸ hm)
  exact hs (hsub ⟨hms, hsu⟩)

/-- **Theorem 4.103.** `n(λ) = k` for `λ ∈ (λ*_k, λ*_{k+1}]`, where `λ*_1 < λ*_2 < ⋯` are the
eigenvalues of (4.52): `n(λ)` is the number of eigenvalues of (4.52) below `λ`. -/
theorem zeroCount_eq (lam : ℝ) :
    P.zeroCount lam = {ν | P.dirichlet.IsEigenvalue ν ∧ ν < lam}.encard := by
  refine eq_of_local ?_ (fun l ↦ (P.zeroCount_local l).1.and (P.dirichlet.eigCount_local l).1)
    (fun l hl ↦ ?_) lam
  · filter_upwards [P.zeroCount_atBot, P.dirichlet.eigCount_atBot] with ν h1 h2
    exact h1.trans h2.symm
  · filter_upwards [(P.zeroCount_local l).2, (P.dirichlet.eigCount_local l).2] with ν h1 h2
    simp only [dirichlet_isEigenvalue_iff] at h2
    rw [h1, h2]
    exact congrArg (· + _) hl

/-! ### Interlacing of the eigenvalues of (4.51) and (4.52)

As `λ` increases, the vector `(x(b, λ), x^Δ(b, λ))` turns clockwise (Theorem 4.96), so for
`δ > 0` the zeros of `A(λ) = γ x(b, λ) + δ x^Δ(b, λ)` and of `x(b, λ)` alternate, starting with a
zero of `A`. We encode this as `#{λ_k < λ} = #{λ*_k < λ} + j(λ)`, where `j(λ) = 1` if
`x(b, λ) = 0` or `A(λ) x(b, λ) < 0`, and `j(λ) = 0` otherwise. -/

theorem eventually_sign_of_hasDerivAt {f : ℝ → ℝ} {d lam : ℝ} (hf : HasDerivAt f d lam)
    (h0 : f lam = 0) (hd : 0 < d) :
    (∀ᶠ ν in 𝓝[<] lam, f ν < 0) ∧ ∀ᶠ ν in 𝓝[>] lam, 0 < f ν := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hd)
  have hs' : ∀ ν, slope f lam ν = f ν / (ν - lam) := by
    intro ν; rw [slope_def_field, h0, sub_zero]
  constructor
  · filter_upwards [nhdsWithin_mono _ (fun _ h ↦ ne_of_lt h) hs, self_mem_nhdsWithin]
      with ν h1 h2
    rw [hs'] at h1
    rcases div_pos_iff.1 h1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (not_lt.2 (sub_nonpos.2 (le_of_lt h2)))
    · exact h
  · filter_upwards [nhdsWithin_mono _ (fun _ h ↦ ne_of_gt h) hs, self_mem_nhdsWithin]
      with ν h1 h2
    rw [hs'] at h1
    rcases div_pos_iff.1 h1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h (not_lt.2 (sub_nonneg.2 (le_of_lt h2)))

theorem continuousAt_sol_b (lam : ℝ) : ContinuousAt (fun ν ↦ P.sol ν P.b) lam := by
  obtain ⟨_, _, h₀, -⟩ := P.hasDerivAt_sol lam P.b_mem_T P.rho_a_lt_b.le le_rfl
  exact h₀.continuousAt

theorem charFun_eq (lam : ℝ) :
    P.charFun lam = P.γ * P.sol lam P.b + P.δ * T.deltaDeriv (P.sol lam) P.b := rfl

theorem deltaDeriv_b_ne_zero {lam : ℝ} (h0 : P.sol lam P.b = 0) :
    T.deltaDeriv (P.sol lam) P.b ≠ 0 := fun h ↦ by
  have := P.sq_add_sq_pos (P.sol_isSolution lam) (P.sol_ne_zero lam) P.b_mem
  rw [h0, h] at this; norm_num at this

theorem sol_b_ne_zero_of_charFun {lam : ℝ} (hδ : P.δ ≠ 0) (h0 : P.charFun lam = 0) :
    P.sol lam P.b ≠ 0 := fun h ↦ by
  rw [charFun_eq, h, mul_zero, zero_add] at h0
  exact P.deltaDeriv_b_ne_zero h ((mul_eq_zero.1 h0).resolve_left hδ)

/-- The sign of `s(ν) = A(ν) x(b, ν)` near a zero `λ` of `A`. -/
theorem sign_at_charFun_zero {lam : ℝ} (hδ : P.δ ≠ 0) (h0 : P.charFun lam = 0) :
    (∀ᶠ ν in 𝓝[<] lam, 0 < P.charFun ν * P.sol ν P.b) ∧
      ∀ᶠ ν in 𝓝[>] lam, P.charFun ν * P.sol ν P.b < 0 := by
  have hδp : 0 < P.δ := P.norm_b.1 hδ
  have hx0 := P.sol_b_ne_zero_of_charFun hδ h0
  obtain ⟨d₀, d₁, hA, hid⟩ := P.hasDerivAt_charFun lam
  have hpos := P.integral_sq_pos (P.sol_isSolution lam) (P.sol_ne_zero lam)
  set x := P.sol lam P.b
  have hd : 0 < -((P.γ * d₀ + P.δ * d₁) * x) := by
    rw [charFun_eq] at h0
    have : (P.γ * d₀ + P.δ * d₁) * x =
        -P.δ * T.deltaIntegral (fun τ ↦ P.sol lam (T.σ τ) ^ 2) (T.ρ P.a) P.b := by
      linear_combination d₀ * h0 + P.δ * hid
    rw [this]; nlinarith
  have hf : HasDerivAt (fun ν ↦ -(P.charFun ν * x)) (-((P.γ * d₀ + P.δ * d₁) * x)) lam :=
    (hA.mul_const x).neg
  obtain ⟨hl, hr⟩ := eventually_sign_of_hasDerivAt hf (by simp [h0]) hd
  have hc : ∀ᶠ ν in 𝓝 lam, 0 < P.sol ν P.b * x :=
    P.eventually_sol_mul_pos lam P.b_mem_T P.rho_a_lt_b.le le_rfl hx0
  constructor
  · filter_upwards [hl, nhdsWithin_le_nhds hc] with ν h1 h2
    have h3 : 0 < P.charFun ν * x := by linarith
    by_contra h4; push Not at h4
    nlinarith [mul_pos h3 h2, mul_nonneg (neg_nonneg.2 h4) (mul_self_nonneg x)]
  · filter_upwards [hr, nhdsWithin_le_nhds hc] with ν h1 h2
    have h3 : P.charFun ν * x < 0 := by linarith
    by_contra h4; push Not at h4
    nlinarith [mul_neg_of_neg_of_pos h3 h2, mul_nonneg h4 (mul_self_nonneg x)]

/-- The sign of `s(ν) = A(ν) x(b, ν)` near a zero `λ` of `x(b, ·)`. -/
theorem sign_at_sol_zero {lam : ℝ} (hδ : P.δ ≠ 0) (h0 : P.sol lam P.b = 0) :
    (∀ᶠ ν in 𝓝[<] lam, P.charFun ν * P.sol ν P.b < 0) ∧
      ∀ᶠ ν in 𝓝[>] lam, 0 < P.charFun ν * P.sol ν P.b := by
  have hδp : 0 < P.δ := P.norm_b.1 hδ
  set y := T.deltaDeriv (P.sol lam) P.b
  have hy := P.deltaDeriv_b_ne_zero h0
  have hAy : 0 < P.charFun lam * y := by
    rw [charFun_eq, h0, mul_zero, zero_add]
    have : 0 < y ^ 2 := by positivity
    nlinarith
  have hc : ∀ᶠ ν in 𝓝 lam, 0 < P.charFun ν * y :=
    (P.continuous_charFun.continuousAt.mul_const y).eventually (lt_mem_nhds hAy)
  obtain ⟨hl, hr⟩ := P.sol_b_sign h0
  have hy2 : 0 < y * y := mul_self_pos.2 hy
  constructor
  · filter_upwards [hl, nhdsWithin_le_nhds hc] with ν h1 h2
    by_contra h4; push Not at h4
    nlinarith [mul_neg_of_pos_of_neg h2 h1, mul_nonneg h4 hy2.le]
  · filter_upwards [hr, nhdsWithin_le_nhds hc] with ν h1 h2
    by_contra h4; push Not at h4
    nlinarith [mul_pos h2 h1, mul_nonneg (neg_nonneg.2 h4) hy2.le]

/-- The correction term `j(λ)` of the interlacing. -/
noncomputable def jump (lam : ℝ) : ℕ∞ :=
  open scoped Classical in
  if P.sol lam P.b = 0 ∨ P.charFun lam * P.sol lam P.b < 0 then 1 else 0

theorem jump_of_pos {lam : ℝ} (h : 0 < P.charFun lam * P.sol lam P.b) : P.jump lam = 0 := by
  rw [jump, ite_eq_right]
  rintro (h' | h')
  · rw [h', mul_zero] at h; exact lt_irrefl 0 h
  · exact lt_asymm h h'

theorem jump_of_neg {lam : ℝ} (h : P.charFun lam * P.sol lam P.b < 0) : P.jump lam = 1 := by
  rw [jump, ite_eq_left (Or.inr h)]

theorem jump_local (hδ : P.δ ≠ 0) (lam : ℝ) :
    (∀ᶠ ν in 𝓝[<] lam, P.jump ν = P.jump lam) ∧
      ∀ᶠ ν in 𝓝[>] lam, P.jump lam + (open scoped Classical in
        if P.IsEigenvalue lam then 1 else 0) =
          (open scoped Classical in if P.sol lam P.b = 0 then 1 else 0) + P.jump ν := by
  by_cases hA : P.charFun lam = 0
  · have hx := P.sol_b_ne_zero_of_charFun hδ hA
    have hj : P.jump lam = 0 := by
      rw [jump, ite_eq_right]
      rintro (h | h)
      · exact hx h
      · rw [hA, zero_mul] at h; exact lt_irrefl 0 h
    obtain ⟨hl, hr⟩ := P.sign_at_charFun_zero hδ hA
    rw [ite_eq_left ((P.isEigenvalue_iff lam).2 hA), ite_eq_right hx, hj]
    exact ⟨hl.mono fun ν h ↦ P.jump_of_pos h,
      hr.mono fun ν h ↦ by rw [P.jump_of_neg h]⟩
  · by_cases hx : P.sol lam P.b = 0
    · have hj : P.jump lam = 1 := by rw [jump, ite_eq_left (Or.inl hx)]
      obtain ⟨hl, hr⟩ := P.sign_at_sol_zero hδ hx
      rw [ite_eq_right (fun h ↦ hA ((P.isEigenvalue_iff lam).1 h)), ite_eq_left hx, hj]
      exact ⟨hl.mono fun ν h ↦ P.jump_of_neg h,
        hr.mono fun ν h ↦ by rw [P.jump_of_pos h]⟩
    · rw [ite_eq_right (fun h ↦ hA ((P.isEigenvalue_iff lam).1 h)), ite_eq_right hx,
        add_zero]
      have hs : P.charFun lam * P.sol lam P.b ≠ 0 := mul_ne_zero hA hx
      have hc : ContinuousAt (fun ν ↦ P.charFun ν * P.sol ν P.b) lam :=
        P.continuous_charFun.continuousAt.mul (P.continuousAt_sol_b lam)
      have hev : ∀ᶠ ν in 𝓝 lam, P.jump ν = P.jump lam := by
        rcases hs.lt_or_gt with h | h
        · filter_upwards [hc.eventually (gt_mem_nhds h)] with ν hν
          rw [P.jump_of_neg h, P.jump_of_neg hν]
        · filter_upwards [hc.eventually (lt_mem_nhds h)] with ν hν
          rw [P.jump_of_pos h, P.jump_of_pos hν]
      exact ⟨nhdsWithin_le_nhds hev, nhdsWithin_le_nhds (hev.mono fun _ h ↦ by simp [h])⟩

/-- The interlacing `λ₁ < λ*₁ < λ₂ < λ*₂ < ⋯` for `δ ≠ 0`, in counting form. -/
theorem eigCount_eq_add_jump (hδ : P.δ ≠ 0) (lam : ℝ) :
    P.eigCount lam = P.dirichlet.eigCount lam + P.jump lam := by
  refine eq_of_local (h := fun l ↦ P.dirichlet.eigCount l + P.jump l) ?_
    (fun l ↦ ?_) (fun l hl ↦ ?_) lam
  · filter_upwards [P.eigCount_atBot, P.dirichlet.eigCount_atBot, P.charFun_pos_atBot,
      P.dirichlet.charFun_pos_atBot] with ν h1 h2 h3 h4
    have h4' : 0 < P.sol ν P.b := by
      have e : P.dirichlet.charFun ν = P.sol ν P.b := by
        change 1 * P.sol ν P.b + 0 * T.deltaDeriv (P.sol ν) P.b = _
        ring
      rwa [e] at h4
    rw [h1, h2, P.jump_of_pos (mul_pos h3 h4'), add_zero]
  · filter_upwards [(P.eigCount_local l).1, (P.dirichlet.eigCount_local l).1,
      (P.jump_local hδ l).1] with ν h1 h2 h3
    exact ⟨h1, by rw [h2, h3]⟩
  · filter_upwards [(P.eigCount_local l).2, (P.dirichlet.eigCount_local l).2,
      (P.jump_local hδ l).2] with ν h1 h2 h3
    simp only [dirichlet_isEigenvalue_iff] at h2
    rw [h1, h2, hl, add_assoc, h3, add_assoc]

theorem dirichlet_isEigenvalue_iff_of_delta (hδ : P.δ = 0) (ν : ℝ) :
    P.dirichlet.IsEigenvalue ν ↔ P.IsEigenvalue ν := by
  rw [dirichlet_isEigenvalue_iff, isEigenvalue_iff, charFun_eq, hδ, P.norm_b.2 hδ]
  simp

/-- At an eigenvalue of (4.51), the two counts agree. -/
theorem eigCount_eq_of_isEigenvalue {lam : ℝ} (h : P.IsEigenvalue lam) :
    P.eigCount lam = P.dirichlet.eigCount lam := by
  by_cases hδ : P.δ = 0
  · unfold eigCount
    simp only [P.dirichlet_isEigenvalue_iff_of_delta hδ]
  · have hA := (P.isEigenvalue_iff lam).1 h
    have hx := P.sol_b_ne_zero_of_charFun hδ hA
    rw [P.eigCount_eq_add_jump hδ, jump, ite_eq_right, add_zero]
    rintro (h' | h')
    · exact hx h'
    · rw [hA, zero_mul] at h'; exact lt_irrefl 0 h'

/-- At an eigenvalue of (4.52) with `δ ≠ 0`, (4.51) has one more eigenvalue below. -/
theorem eigCount_eq_of_dirichlet {lam : ℝ} (hδ : P.δ ≠ 0) (h : P.sol lam P.b = 0) :
    P.eigCount lam = P.dirichlet.eigCount lam + 1 := by
  rw [P.eigCount_eq_add_jump hδ, jump, ite_eq_left (Or.inl h)]

theorem le_of_add_one_le_nat {k : ℕ} {m : ℕ∞} (h : m + 1 ≤ k) (h' : (k : ℕ∞) ≤ m) : False := by
  have := (add_le_add h' (le_refl 1)).trans h
  norm_cast at this
  omega

theorem genZeros_eq_of_eq_mul {x y : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (h : ∀ t ∈ T, x t = c * y t) :
    P.genZeros x = P.genZeros y := by
  ext t
  simp only [genZeros, mem_ofPred_eq]
  refine and_congr_right fun ht ↦ ?_
  have hρ := h _ (T.rho_mem ht)
  rw [h t ht, hρ]
  have e : c * y (T.ρ t) * (c * y t) = c ^ 2 * (y (T.ρ t) * y t) := by ring
  have hc2 : 0 < c ^ 2 := by positivity
  have e2 : c ^ 2 * (y (T.ρ t) * y t) < 0 ↔ y (T.ρ t) * y t < 0 := by
    constructor <;> intro h' <;> nlinarith
  rw [e, mul_eq_zero, or_iff_right hc, e2]

/-! ### Theorems 4.104 and 4.108: Rayleigh quotient bounds via Theorem 4.102 -/

include P in
theorem deltaDeriv_sum {ι : Type*} (s : Finset ι) {y₀ : ℝ → ℝ} (hy₀ : IsInD T 1 y₀)
    (c : ι → ℝ) {f : ι → ℝ → ℝ} (hf : ∀ i, IsInD T 1 (f i)) {t : ℝ} (ht : t ∈ T.kappa) :
    T.deltaDeriv (fun t ↦ ∑ i ∈ s, c i * f i t) t = ∑ i ∈ s, c i * T.deltaDeriv (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (hasDeltaDerivAt_const T (0 : ℝ) t).deltaDeriv_eq ht
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, deltaDeriv_eq_comb (hf j) (P.isInD_sum s hy₀ (c := c) hf).1 ht
      (c := c j) (d := 1) (fun r _ ↦ by rw [Finset.sum_insert hj, one_mul]), ih, one_mul]

theorem isInD_zero {y : ℝ → ℝ} (hy : IsInD T 1 y) : IsInD T 1 (fun _ ↦ (0 : ℝ)) := by
  have h := hy.linear_comb hy 0 0
  simpa only [zero_mul, add_zero] using h

/-- `⟨L(y) + λy^σ, y^σ⟩ = ⟨L(y), y^σ⟩ + λ‖y^σ‖²`. -/
theorem inner_L_add {y : ℝ → ℝ} (hy : IsInD T 1 y) (lam : ℝ) :
    P.inner (fun t ↦ L T 1 P.q y t + lam * y (T.σ t)) (fun t ↦ y (T.σ t)) =
      P.inner (L T 1 P.q y) (fun t ↦ y (T.σ t)) +
        lam * P.inner (fun t ↦ y (T.σ t)) (fun t ↦ y (T.σ t)) := by
  obtain ⟨g, hg, hge⟩ := hy.4
  have hys := isRdContinuous_sigma hy.continuousOn
  have hF1 : T.IsRdContinuous (fun t ↦ (g t + P.q t * y (T.σ t)) * y (T.σ t)) :=
    (hg.add (P.rdContinuous_q.mul hys)).mul hys
  have hF2 : T.IsRdContinuous (fun t ↦ y (T.σ t) * y (T.σ t)) := hys.mul hys
  have hL : ∀ t ∈ T, T.ρ P.a ≤ t → t < P.b →
      L T 1 P.q y t = g t + P.q t * y (T.σ t) := fun t ht _ h2 ↦ by
    rw [L, hge t (P.mem_kappa2_of_lt_b ht h2)]
  have hab := P.rho_a_lt_b.le
  unfold inner
  rw [deltaIntegral_congr_Ico hab (g := fun t ↦ (g t + P.q t * y (T.σ t)) * y (T.σ t) +
      lam * (y (T.σ t) * y (T.σ t))) (fun t ht h1 h2 ↦ by dsimp only; rw [hL t ht h1 h2]; ring),
    deltaIntegral_congr_Ico hab (f := fun t ↦ L T 1 P.q y t * y (T.σ t))
      (g := fun t ↦ (g t + P.q t * y (T.σ t)) * y (T.σ t))
      (fun t ht h1 h2 ↦ by rw [hL t ht h1 h2]),
    T.deltaIntegral_add hF1 (hF2.const_mul lam) P.rho_a_mem P.b_mem_T,
    T.deltaIntegral_const_mul]

theorem inner_self_of_norm {f : ℝ → ℝ} (h : P.norm f = 1) : P.inner f f = 1 :=
  Real.sqrt_eq_one.1 h

theorem inner_self_pos {f : ℝ → ℝ} (h : P.norm f ≠ 0) : 0 < P.inner f f :=
  Real.sqrt_ne_zero'.1 h

/-- From `0 ≤ -⟨L(y) + λy^σ, y^σ⟩` to `λ ≤ R(y)`. -/
theorem le_rayleigh {y : ℝ → ℝ} (hy : IsInD T 1 y) (hy0 : P.norm (fun t ↦ y (T.σ t)) ≠ 0)
    {lam : ℝ} (h : 0 ≤ -P.inner (fun t ↦ L T 1 P.q y t + lam * y (T.σ t)) (fun t ↦ y (T.σ t))) :
    lam ≤ P.rayleigh y := by
  have hN := P.inner_self_pos hy0
  rw [P.inner_L_add hy] at h
  rw [rayleigh, norm, Real.sq_sqrt hN.le, le_div_iff₀ hN]
  linarith

/-- Theorem 4.102 with the boundary terms removed by the boundary conditions, when the
combination `X = y + ∑ β_ν x_ν` vanishes at the zeros and has `W(X, x) = 0` at the nodes of
`x = x(·, λ)` in `(a, b)`. -/
theorem picone_constrained {k : ℕ} {lam : ℝ} {ρs : Fin k → ℝ} {xs : Fin k → ℝ → ℝ}
    (hxs : ∀ i, IsSolution T 1 (fun t ↦ P.q t + ρs i) 0 (xs i))
    (hon : ∀ i j, P.inner (fun t ↦ xs i (T.σ t)) (fun t ↦ xs j (T.σ t)) =
      if i = j then 1 else 0)
    (hxsa : ∀ i, P.Ra (xs i) = 0) {c d : ℝ} (hcd : c ^ 2 + d ^ 2 ≠ 0)
    (hxsb : ∀ i, c * xs i P.b + d * T.deltaDeriv (xs i) P.b = 0)
    (hxb : d = 0 ∨ c * P.sol lam P.b + d * T.deltaDeriv (P.sol lam) P.b = 0 ∨
      (P.sol lam P.b ≠ 0 ∧
        0 ≤ (c * P.sol lam P.b + d * T.deltaDeriv (P.sol lam) P.b) * P.sol lam P.b * d))
    {y : ℝ → ℝ} (hy : IsInD T 1 y) (hya : P.Ra y = 0)
    (hyb : c * y P.b + d * T.deltaDeriv y P.b = 0)
    (horth : ∀ i, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs i (T.σ t)) = 0) {βs : Fin k → ℝ}
    (hz : ∀ t ∈ T, P.a < t → t < P.b → P.sol lam t = 0 → y t + ∑ i, βs i * xs i t = 0)
    (hw : ∀ t ∈ T, P.a ≤ t → t < P.b → P.sol lam t * P.sol lam (T.σ t) < 0 →
      wronskian T (fun s ↦ y s + ∑ i, βs i * xs i s) (P.sol lam) t = 0) :
    ∑ i, βs i ^ 2 * (lam - ρs i) ≤
      -P.inner (fun t ↦ L T 1 P.q y t + lam * y (T.σ t)) (fun t ↦ y (T.σ t)) := by
  have hx := P.sol_isSolution lam
  have hxsD : ∀ i, IsInD T 1 (xs i) := fun i ↦ (hxs i).1
  have hhD := (P.isInD_sum Finset.univ hy (c := βs) hxsD).1
  have hΔh : ∀ t ∈ T.kappa, T.deltaDeriv (fun t ↦ ∑ i, βs i * xs i t) t =
      ∑ i, βs i * T.deltaDeriv (xs i) t := fun t ht ↦ P.deltaDeriv_sum _ hy βs hxsD ht
  have hΔX : ∀ t ∈ T.kappa, T.deltaDeriv (fun s ↦ y s + ∑ i, βs i * xs i s) t =
      T.deltaDeriv y t + ∑ i, βs i * T.deltaDeriv (xs i) t := fun t ht ↦ by
    rw [deltaDeriv_eq_comb hy hhD ht (c := 1) (d := 1) (fun s _ ↦ by ring), hΔh t ht]
    ring
  have hbc : ∀ u v t, (∀ i, u * xs i t + v * T.deltaDeriv (xs i) t = 0) →
      u * ∑ i, βs i * xs i t + v * ∑ i, βs i * T.deltaDeriv (xs i) t = 0 := by
    intro u v t h
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by linear_combination βs i * h i
  have hk := P.rho_a_mem_kappa
  have hya' : P.α * y (T.ρ P.a) + P.β * T.deltaDeriv y (T.ρ P.a) = 0 := hya
  have hhA := hbc P.α P.β (T.ρ P.a) hxsa
  have hhB := hbc c d P.b hxsb
  have hxA : P.α * P.sol lam (T.ρ P.a) + P.β * T.deltaDeriv (P.sol lam) (T.ρ P.a) = 0 := by
    rw [P.sol_rho_a, P.deltaDeriv_sol_rho_a]; ring
  have hXA : P.α * (y (T.ρ P.a) + ∑ i, βs i * xs i (T.ρ P.a)) +
      P.β * (T.deltaDeriv y (T.ρ P.a) + ∑ i, βs i * T.deltaDeriv (xs i) (T.ρ P.a)) = 0 := by
    linear_combination hya' + hhA
  have hXB : c * (y P.b + ∑ i, βs i * xs i P.b) +
      d * (T.deltaDeriv y P.b + ∑ i, βs i * T.deltaDeriv (xs i) P.b) = 0 := by
    linear_combination hyb + hhB
  have hWA : wronskian T (fun s ↦ y s + ∑ i, βs i * xs i s) (P.sol lam) (T.ρ P.a) = 0 := by
    rw [wronskian, hΔX _ hk]
    exact wronskian_eq_zero_of_bc P.ab_ne_zero hXA hxA
  have hd0 : P.sol lam P.b = 0 → d = 0 := fun h0 ↦ by
    rcases hxb with hd | h | ⟨h, -⟩
    · exact hd
    · rw [h0, mul_zero, zero_add] at h
      exact (mul_eq_zero.1 h).resolve_right (P.deltaDeriv_b_ne_zero h0)
    · exact absurd h0 h
  have hXb0 : d = 0 → y P.b + ∑ i, βs i * xs i P.b = 0 := fun hd ↦ by
    have hc : c ≠ 0 := fun hc ↦ hcd (by rw [hc, hd]; ring)
    rw [hd, zero_mul, add_zero] at hXB
    exact (mul_eq_zero.1 hXB).resolve_left hc
  have hker : ∀ t ∈ T, T.ρ P.a ≤ t → t ≤ P.b → P.sol lam t = 0 →
      y t + ∑ i, βs i * xs i t = 0 := by
    intro t ht h1 h2 h0
    rcases lt_or_ge t P.a with hta | hat
    · have e : t = T.ρ P.a := le_antisymm (T.le_rho_of_lt ht hta) h1
      subst e
      rw [P.sol_rho_a] at h0
      have hα : P.α ≠ 0 := fun h ↦ P.ab_ne_zero (by rw [h, h0]; ring)
      rw [h0, zero_mul, add_zero] at hXA
      exact (mul_eq_zero.1 hXA).resolve_left hα
    rcases hat.lt_or_eq with hat | hat
    · rcases h2.lt_or_eq with h2 | h2
      · exact hz t ht hat h2 h0
      · subst h2; exact hXb0 (hd0 h0)
    · subst hat
      rw [P.sol_a] at h0
      have hα : P.α ≠ 0 := fun h ↦ P.ab_ne_zero (by
        rw [h, zero_mul, sub_zero] at h0; rw [h, h0]; ring)
      have hσ := P.sigma_rho_a
      have e1 := sol_sigma hy hk
      have e2 := sol_sigma hhD hk
      rw [hσ] at e1 e2
      rw [e1, e2, hΔh _ hk]
      refine (mul_eq_zero.1 ?_).resolve_left hα
      linear_combination hXA -
        (T.deltaDeriv y (T.ρ P.a) + ∑ i, βs i * T.deltaDeriv (xs i) (T.ρ P.a)) * h0
  have hnode : ∀ t ∈ T, T.ρ P.a ≤ t → t < P.b → P.sol lam t * P.sol lam (T.σ t) < 0 →
      wronskian T (fun s ↦ y s + ∑ i, βs i * xs i s) (P.sol lam) t = 0 := by
    intro t ht h1 h2 hneg
    rcases lt_or_ge t P.a with hta | hat
    · rw [le_antisymm (T.le_rho_of_lt ht hta) h1]; exact hWA
    · exact hw t ht hat h2 hneg
  have hpic := P.extended_picone_le hx hxs hy horth hon hker hnode
  dsimp only at hpic
  have hb1 : 0 ≤ (y P.b + ∑ i, βs i * xs i P.b) * (P.sol lam P.b)⁻¹ *
      wronskian T (fun s ↦ y s + ∑ i, βs i * xs i s) (P.sol lam) P.b := by
    rcases hxb with hd | h | ⟨hx0, h⟩
    · rw [hXb0 hd, zero_mul, zero_mul]
    · rw [wronskian, hΔX _ P.b_mem, wronskian_eq_zero_of_bc hcd hXB h, mul_zero]
    · by_cases hd : d = 0
      · rw [hXb0 hd, zero_mul, zero_mul]
      rw [wronskian, hΔX _ P.b_mem]
      set X := y P.b + ∑ i, βs i * xs i P.b
      set DX := T.deltaDeriv y P.b + ∑ i, βs i * T.deltaDeriv (xs i) P.b
      set x := P.sol lam P.b
      set Dx := T.deltaDeriv (P.sol lam) P.b
      have hDX : DX = -(c * X) / d := by field_simp; linarith
      have e : X * x⁻¹ * (X * Dx - DX * x) =
          X ^ 2 * ((c * x + d * Dx) * x * d) / (x ^ 2 * d ^ 2) := by
        rw [hDX]; field_simp; ring
      rw [e]
      positivity
  have hb2 : wronskian T (fun t ↦ ∑ i, βs i * xs i t) y P.b = 0 := by
    rw [wronskian, hΔh _ P.b_mem]
    exact wronskian_eq_zero_of_bc hcd hhB hyb
  have ha1 : (y (T.ρ P.a) + ∑ i, βs i * xs i (T.ρ P.a)) * (P.sol lam (T.ρ P.a))⁻¹ *
      wronskian T (fun s ↦ y s + ∑ i, βs i * xs i s) (P.sol lam) (T.ρ P.a) = 0 := by
    rw [hWA, mul_zero]
  have ha2 : wronskian T (fun t ↦ ∑ i, βs i * xs i t) y (T.ρ P.a) = 0 := by
    rw [wronskian, hΔh _ hk]
    exact wronskian_eq_zero_of_bc P.ab_ne_zero hhA hya'
  rw [hb2, ha1, ha2] at hpic
  linarith

omit P in
theorem deltaDeriv_zero_fun {t : ℝ} (ht : t ∈ T.kappa) : T.deltaDeriv (fun _ ↦ (0 : ℝ)) t = 0 :=
  (hasDeltaDerivAt_const T (0 : ℝ) t).deltaDeriv_eq ht

theorem inner_zero_left (f : ℝ → ℝ) : P.inner (fun _ ↦ 0) f = 0 := by
  simp only [inner, zero_mul]
  rw [T.deltaIntegral_const P.rho_a_mem P.b_mem_T, smul_zero]

theorem inner_zero_right (f : ℝ → ℝ) : P.inner f (fun _ ↦ 0) = 0 := by
  simp only [inner, mul_zero]
  rw [T.deltaIntegral_const P.rho_a_mem P.b_mem_T, smul_zero]

/-- Theorem 4.102 applied as in the proofs of Theorems 4.103 and 4.104: if `x = x(·, λ)` has
exactly `k` generalized zeros in `(a, b)` and `ρ_ν < λ`, then `⟨L(y) + λy^σ, y^σ⟩ ≤ 0` for every
admissible `y ⊥ x_ν`. The coefficients `β_ν` come from the invertibility of the matrix `Z*`. -/
theorem picone_bound {k : ℕ} {lam : ℝ} {ρs : Fin k → ℝ} {xs : Fin k → ℝ → ℝ}
    (hxs : ∀ i, IsSolution T 1 (fun t ↦ P.q t + ρs i) 0 (xs i))
    (hon : ∀ i j, P.inner (fun t ↦ xs i (T.σ t)) (fun t ↦ xs j (T.σ t)) =
      if i = j then 1 else 0)
    (hxsa : ∀ i, P.Ra (xs i) = 0) {c d : ℝ} (hcd : c ^ 2 + d ^ 2 ≠ 0)
    (hxsb : ∀ i, c * xs i P.b + d * T.deltaDeriv (xs i) P.b = 0)
    (hxb : d = 0 ∨ c * P.sol lam P.b + d * T.deltaDeriv (P.sol lam) P.b = 0 ∨
      (P.sol lam P.b ≠ 0 ∧
        0 ≤ (c * P.sol lam P.b + d * T.deltaDeriv (P.sol lam) P.b) * P.sol lam P.b * d))
    (hlt : ∀ i, ρs i < lam) (hn : (P.genZeros (P.sol lam)).encard = k)
    {y : ℝ → ℝ} (hy : IsInD T 1 y) (hya : P.Ra y = 0)
    (hyb : c * y P.b + d * T.deltaDeriv y P.b = 0)
    (horth : ∀ i, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs i (T.σ t)) = 0) :
    0 ≤ -P.inner (fun t ↦ L T 1 P.q y t + lam * y (T.σ t)) (fun t ↦ y (T.σ t)) := by
  classical
  have hxsD : ∀ i, IsInD T 1 (xs i) := fun i ↦ (hxs i).1
  have hfin : (P.genZeros (P.sol lam)).Finite := Set.finite_of_encard_eq_coe hn
  have : Finite (P.genZeros (P.sol lam)) := hfin.to_subtype
  have hcard : Nat.card (P.genZeros (P.sol lam)) = k := by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hn, ENat.toNat_natCast]
  let e : Fin k ≃ P.genZeros (P.sol lam) :=
    (finCongr hcard.symm).trans (Finite.equivFin _).symm
  let φ : ℝ → (ℝ → ℝ) → ℝ := fun t z ↦
    if P.sol lam t = 0 then z t else wronskian T z (P.sol lam) (T.ρ t)
  have hGk : ∀ t ∈ P.genZeros (P.sol lam), T.ρ t ∈ T.kappa := by
    rintro t ⟨ht, ⟨-, h, -⟩ | ⟨-, h, -⟩⟩
    · exact P.mem_kappa_of_le_b (T.rho_mem ht) ((T.rho_le t).trans h.le)
    · exact P.mem_kappa_of_le_b (T.rho_mem ht) ((T.rho_le t).trans h)
  have hφ : ∀ t ∈ P.genZeros (P.sol lam), ∀ y' : ℝ → ℝ, IsInD T 1 y' → ∀ βs : Fin k → ℝ,
      φ t (fun s ↦ y' s + ∑ i, βs i * xs i s) = φ t y' + ∑ i, βs i * φ t (xs i) := by
    intro t htG y' hy' βs
    have hsD := (P.isInD_sum Finset.univ hy' (c := βs) hxsD).1
    simp only [φ]
    split_ifs with h0
    · rfl
    · have hk := hGk t htG
      rw [wronskian, deltaDeriv_eq_comb hy' hsD hk (z := fun s ↦ y' s + ∑ i, βs i * xs i s)
        (c := 1) (d := 1) (fun s _ ↦ by ring), P.deltaDeriv_sum _ hy' βs hxsD hk]
      have e1 : ∑ i, βs i * wronskian T (xs i) (P.sol lam) (T.ρ t) =
          (∑ i, βs i * xs i (T.ρ t)) * T.deltaDeriv (P.sol lam) (T.ρ t) -
            (∑ i, βs i * T.deltaDeriv (xs i) (T.ρ t)) * P.sol lam (T.ρ t) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [wronskian]; ring
      rw [e1, wronskian]
      ring
  have hcon : ∀ y' : ℝ → ℝ, ∀ βs : Fin k → ℝ,
      (∀ j, φ (e j) (fun s ↦ y' s + ∑ i, βs i * xs i s) = 0) →
      (∀ t ∈ T, P.a < t → t < P.b → P.sol lam t = 0 → y' t + ∑ i, βs i * xs i t = 0) ∧
      (∀ t ∈ T, P.a ≤ t → t < P.b → P.sol lam t * P.sol lam (T.σ t) < 0 →
        wronskian T (fun s ↦ y' s + ∑ i, βs i * xs i s) (P.sol lam) t = 0) := by
    intro y' βs h
    constructor
    · intro t ht h1 h2 h0
      have htG : t ∈ P.genZeros (P.sol lam) := ⟨ht, Or.inl ⟨h1, h2, h0⟩⟩
      have := h (e.symm ⟨t, htG⟩)
      rw [Equiv.apply_symm_apply] at this
      simpa only [φ, ite_eq_left h0] using this
    · intro t ht h1 h2 hneg
      rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
      · rw [hσ] at hneg; nlinarith [mul_self_nonneg (P.sol lam t)]
      have hσ0 : P.sol lam (T.σ t) ≠ 0 := right_ne_zero_of_mul hneg.ne
      have htG : T.σ t ∈ P.genZeros (P.sol lam) :=
        ⟨T.sigma_mem ht, Or.inr ⟨h1.trans_lt hrs.lt_sigma, T.sigma_le_of_lt P.b_mem_T h2,
          T.isLeftScattered_sigma_of_isRightScattered hrs,
          by rw [T.rho_sigma_of_isRightScattered hrs]; exact hneg⟩⟩
      have := h (e.symm ⟨T.σ t, htG⟩)
      rw [Equiv.apply_symm_apply] at this
      simpa only [φ, ite_eq_right hσ0, T.rho_sigma_of_isRightScattered hrs] using this
  have h0D := isInD_zero hy
  have hφ0 : ∀ t, φ t (fun _ ↦ 0) = 0 ∨ t ∉ P.genZeros (P.sol lam) := by
    intro t
    by_cases htG : t ∈ P.genZeros (P.sol lam)
    · left
      simp only [φ]
      split_ifs
      · rfl
      · rw [wronskian, deltaDeriv_zero_fun (hGk t htG)]; ring
    · exact Or.inr htG
  have hinj : Function.Injective (Matrix.of fun j i ↦ φ (e j) (xs i)).mulVec := by
    intro β β' hββ
    have hc : ∀ j, φ (e j) (fun s ↦ (fun _ ↦ (0 : ℝ)) s + ∑ i, (β - β') i * xs i s) = 0 := by
      intro j
      rw [hφ _ (e j).2 _ h0D]
      have h1 := congrFun hββ j
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at h1
      rcases hφ0 (e j) with h | h
      · rw [h, zero_add]
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        simpa only [mul_comm] using h1
      · exact absurd (e j).2 h
    obtain ⟨hz, hw⟩ := hcon _ _ hc
    have key := P.picone_constrained hxs hon hxsa hcd hxsb hxb h0D
      (by simp [Ra, deltaDeriv_zero_fun P.rho_a_mem_kappa])
      (by simp [deltaDeriv_zero_fun P.b_mem]) (fun i ↦ P.inner_zero_left _) hz hw
    simp only [mul_zero, add_zero] at key
    rw [P.inner_zero_right, neg_zero] at key
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ (β - β') i ^ 2 * (lam - ρs i) :=
      fun i _ ↦ mul_nonneg (sq_nonneg _) (sub_pos.2 (hlt i)).le
    have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm key (Finset.sum_nonneg hnn))
    funext i
    rcases mul_eq_zero.1 (hsum0 i (Finset.mem_univ i)) with h | h
    · rw [Pi.sub_apply, sq_eq_zero_iff, sub_eq_zero] at h
      exact h
    · linarith [hlt i]
  obtain ⟨β, hβ⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    (Matrix.mulVec_injective_iff_isUnit.1 hinj) (fun j ↦ -φ (e j) y)
  have hc : ∀ j, φ (e j) (fun s ↦ y s + ∑ i, β i * xs i s) = 0 := by
    intro j
    rw [hφ _ (e j).2 _ hy]
    have h1 := congrFun hβ j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at h1
    simp only [mul_comm (β _)]
    rw [h1, add_neg_cancel]
  obtain ⟨hz, hw⟩ := hcon _ _ hc
  have key := P.picone_constrained hxs hon hxsa hcd hxsb hxb hy hya hyb horth hz hw
  have hnn : 0 ≤ ∑ i, β i ^ 2 * (lam - ρs i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sub_pos.2 (hlt i)).le
  linarith

/-- Eigenfunctions for distinct eigenvalues, normalized, are orthonormal. -/
theorem orthonormal_eigen {ι : Type*} [DecidableEq ι] {ls : ι → ℝ} {xs : ι → ℝ → ℝ}
    (hinj : Function.Injective ls) (hxs : ∀ i, P.IsEigenfunction (ls i) (xs i))
    (hnorm : ∀ i, P.norm (fun t ↦ xs i (T.σ t)) = 1) (i j : ι) :
    P.inner (fun t ↦ xs i (T.σ t)) (fun t ↦ xs j (T.σ t)) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h; exact P.inner_self_of_norm (hnorm i)
  · exact P.inner_sigma_eq_zero (fun h' ↦ h (hinj h')) (hxs i) (hxs j)

theorem eigCount_of_isKth {k : ℕ} {l : ℝ} (h : P.IsKthEigenvalue k l) : P.eigCount l = k := h.2

/-- The eigenvalues numbered by `IsKthEigenvalue` increase with the index. -/
theorem lt_of_isKth {i j : ℕ} {l l' : ℝ} (hl : P.IsKthEigenvalue i l)
    (hl' : P.IsKthEigenvalue j l') (hij : i < j) : l < l' := by
  by_contra h
  push Not at h
  have := P.eigCount_mono h
  rw [P.eigCount_of_isKth hl, P.eigCount_of_isKth hl'] at this
  norm_cast at this
  omega

/-- A finite set with more than `k` elements has an element with exactly `k` elements below. -/
theorem exists_encard_lt_eq {s : Set ℝ} (hs : s.Finite) {k : ℕ} (hk : (k : ℕ∞) < s.encard) :
    ∃ l ∈ s, {e | e ∈ s ∧ e < l}.encard = k := by
  induction k generalizing s with
  | zero =>
    obtain ⟨m, hm, hmin⟩ := Set.exists_min_image s id hs
      (Set.encard_pos.1 (by simpa using hk))
    refine ⟨m, hm, ?_⟩
    rw [Nat.cast_zero, encard_eq_zero, eq_empty_iff_forall_notMem]
    exact fun e ⟨he, hlt⟩ ↦ absurd (hmin e he) (not_le.2 hlt)
  | succ k ih =>
    have hne : s.Nonempty := Set.encard_pos.1 (pos_of_gt hk)
    obtain ⟨m, hm, hmin⟩ := Set.exists_min_image s id hs hne
    have h1 := Set.encard_sdiff_singleton_add_one hm
    have hk' : (k : ℕ∞) < (s \ {m}).encard := by
      rw [← h1, Nat.cast_succ] at hk
      exact (ENat.add_lt_add_iff_right ENat.one_ne_top).1 hk
    obtain ⟨l, ⟨hl, hlm⟩, hcount⟩ := ih hs.sdiff hk'
    have hml : m < l := lt_of_le_of_ne (hmin l hl) (fun h ↦ hlm h.symm)
    refine ⟨l, hl, ?_⟩
    have e : {e | e ∈ s ∧ e < l} = {e | e ∈ s \ {m} ∧ e < l} ∪ {m} := by
      ext e
      constructor
      · rintro ⟨he, hel⟩
        by_cases hem : e = m
        · exact Or.inr hem
        · exact Or.inl ⟨⟨he, hem⟩, hel⟩
      · rintro (⟨⟨he, -⟩, hel⟩ | rfl)
        · exact ⟨he, hel⟩
        · exact ⟨hm, hml⟩
    rw [e, encard_union_eq, hcount, encard_singleton, Nat.cast_succ]
    rw [disjoint_singleton_right]
    exact fun h ↦ h.1.2 rfl

/-- **Theorem 4.104.** Let `λ*_1 < ⋯ < λ*_k` be the first `k` eigenvalues of (4.52), with
eigenfunctions `x*_ν`, `‖x*_ν^σ‖ = 1`. If `y ∈ 𝔻`, `R_a(y) = 0`, `y(b) = 0`, `y^σ ≠ 0` and
`y^σ ⊥ x*_ν^σ` for `ν ≤ k`, then (4.52) has a `(k+1)`-st eigenvalue `λ*_{k+1} ≤ R(y)`. -/
theorem dirichlet_le_rayleigh {k : ℕ} {ls : Fin k → ℝ} {xs : Fin k → ℝ → ℝ}
    (hls : ∀ i : Fin k, P.dirichlet.IsKthEigenvalue i (ls i))
    (hxs : ∀ i, P.dirichlet.IsEigenfunction (ls i) (xs i))
    (hnorm : ∀ i, P.norm (fun t ↦ xs i (T.σ t)) = 1) {y : ℝ → ℝ} (hy : IsInD T 1 y)
    (hya : P.Ra y = 0) (hyb : y P.b = 0) (hy0 : P.norm (fun t ↦ y (T.σ t)) ≠ 0)
    (horth : ∀ i, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs i (T.σ t)) = 0) :
    ∃ l, P.dirichlet.IsKthEigenvalue k l ∧ l ≤ P.rayleigh y := by
  classical
  have hinj : Function.Injective ls := fun i j h ↦ by
    have h1 := P.dirichlet.eigCount_of_isKth (hls i)
    rw [h, P.dirichlet.eigCount_of_isKth (hls j)] at h1
    exact Fin.ext (by exact_mod_cast h1.symm)
  have hon := P.dirichlet.orthonormal_eigen hinj hxs hnorm
  have main : ∀ lam, P.dirichlet.eigCount lam = k → lam ≤ P.rayleigh y := by
    intro lam hlam
    have hlt : ∀ i, ls i < lam := by
      intro i
      by_contra h
      push Not at h
      have := P.dirichlet.eigCount_mono h
      rw [hlam, P.dirichlet.eigCount_of_isKth (hls i)] at this
      norm_cast at this
      omega
    have hn : (P.genZeros (P.sol lam)).encard = k := (P.zeroCount_eq lam).trans hlam
    refine P.le_rayleigh hy hy0 (P.picone_bound (c := 1) (d := 0) (fun i ↦ (hxs i).1) hon
      (fun i ↦ (hxs i).2.1) (by norm_num) (fun i ↦ (hxs i).2.2.1) (Or.inl rfl) hlt hn hy hya
      (by rw [hyb]; ring) horth)
  obtain ⟨ν₀, hν₀⟩ : ∃ ν, P.dirichlet.eigCount ν = k := by
    rcases k with _ | m
    · exact P.dirichlet.eigCount_atBot.exists
    · obtain ⟨ν, hν⟩ := (P.dirichlet.eigCount_local (ls (Fin.last m))).2.exists
      refine ⟨ν, ?_⟩
      rw [hν, P.dirichlet.eigCount_of_isKth (hls _), ite_eq_left (hls _).1]
      simp
  set r := P.rayleigh y
  set F := {e | P.dirichlet.IsEigenvalue e ∧ e ≤ r + 1}
  have hF : F.Finite := P.dirichlet.finite_eigenvalues_le (r + 1)
  have hk : (k : ℕ∞) < F.encard := by
    by_contra h
    push Not at h
    have h1 : P.dirichlet.eigCount (r + 1) ≤ k :=
      (encard_le_encard (s := {e | P.dirichlet.IsEigenvalue e ∧ e < r + 1}) (t := F)
        fun e he ↦ ⟨he.1, he.2.le⟩).trans h
    have h2 : (k : ℕ∞) ≤ P.dirichlet.eigCount (r + 1) :=
      hν₀ ▸ P.dirichlet.eigCount_mono (by linarith [main ν₀ hν₀])
    linarith [main _ (le_antisymm h1 h2)]
  obtain ⟨l, ⟨hlE, hlr⟩, hcount⟩ := exists_encard_lt_eq hF hk
  have hcl : P.dirichlet.eigCount l = k := by
    rw [← hcount, eigCount]
    congr 1
    ext e
    exact ⟨fun ⟨he, hel⟩ ↦ ⟨⟨he, hel.le.trans hlr⟩, hel⟩, fun ⟨⟨he, _⟩, hel⟩ ↦ ⟨he, hel⟩⟩
  exact ⟨l, ⟨hlE, hcl⟩, main l hcl⟩

/-- **Theorem 4.106** (oscillation theorem). An eigenfunction for `λ_{k+1}` has exactly `k`
generalized zeros in the open interval `(a, b)`. -/
theorem oscillation {k : ℕ} {lam : ℝ} (hk : P.IsKthEigenvalue k lam) {x : ℝ → ℝ}
    (hx : P.IsEigenfunction lam x) : (P.genZeros x).encard = k := by
  obtain ⟨c, hc, hxc⟩ := hx.eq_smul
  rw [P.genZeros_eq_of_eq_mul hc hxc, ← zeroCount, zeroCount_eq, ← hk.2]
  exact (P.eigCount_eq_of_isEigenvalue hk.1).symm

/-- **Theorem 4.107** (comparison theorem). `λ_k ≤ λ*_k < λ_{k+1}`. -/
theorem comparison {k : ℕ} {l l' : ℝ} (hl : P.IsKthEigenvalue k l)
    (hl' : P.dirichlet.IsKthEigenvalue k l') :
    l ≤ l' ∧ ∀ l'', P.IsKthEigenvalue (k + 1) l'' → l' < l'' := by
  have hE : P.sol l' P.b = 0 := (P.dirichlet_isEigenvalue_iff l').1 hl'.1
  have hl2 : P.eigCount l = k := hl.2
  have hl'2 : P.dirichlet.eigCount l' = k := hl'.2
  constructor
  · by_contra hlt
    push Not at hlt
    by_cases hδ : P.δ = 0
    · have hF : P.IsEigenvalue l' := (P.dirichlet_isEigenvalue_iff_of_delta hδ l').1 hl'.1
      have h1 := P.eigCount_add_one_le hF hlt
      rw [P.eigCount_eq_of_isEigenvalue hF, hl'2, hl2] at h1
      exact le_of_add_one_le_nat h1 le_rfl
    · have h1 := P.eigCount_mono hlt.le
      rw [P.eigCount_eq_of_dirichlet hδ hE, hl'2, hl2] at h1
      exact le_of_add_one_le_nat h1 le_rfl
  · intro l'' hl''
    by_contra hle
    push Not at hle
    have h1 := P.dirichlet.eigCount_mono hle
    have h2 : P.eigCount l'' = (k + 1 : ℕ) := hl''.2
    rw [← P.eigCount_eq_of_isEigenvalue hl''.1, h2, hl'2] at h1
    norm_cast at h1
    omega

/-- **Theorem 4.108** (Rayleigh's principle). Let `λ₁ < ⋯ < λ_{k+1}` be the first `k + 1`
eigenvalues of (4.51) with eigenfunctions `x_ν`, `‖x_ν^σ‖ = 1`. Then
`λ_{k+1} = min {R(y) : R_a(y) = R_b(y) = 0, ⟨y^σ, x_ν^σ⟩ = 0 for ν ≤ k}`. -/
theorem rayleigh_principle {k : ℕ} {ls : Fin (k + 1) → ℝ} {xs : Fin (k + 1) → ℝ → ℝ}
    (hls : ∀ i : Fin (k + 1), P.IsKthEigenvalue i (ls i))
    (hxs : ∀ i, P.IsEigenfunction (ls i) (xs i))
    (hnorm : ∀ i, P.norm (fun t ↦ xs i (T.σ t)) = 1) :
    P.rayleigh (xs (Fin.last k)) = ls (Fin.last k) ∧
      ∀ y, IsInD T 1 y → P.Ra y = 0 → P.Rb y = 0 → P.norm (fun t ↦ y (T.σ t)) ≠ 0 →
        (∀ i : Fin k, P.inner (fun t ↦ y (T.σ t)) (fun t ↦ xs i.castSucc (T.σ t)) = 0) →
        ls (Fin.last k) ≤ P.rayleigh y := by
  classical
  have hinj : Function.Injective ls := fun i j h ↦ by
    have h1 := P.eigCount_of_isKth (hls i)
    rw [h, P.eigCount_of_isKth (hls j)] at h1
    exact Fin.ext (by exact_mod_cast h1.symm)
  set lam := ls (Fin.last k)
  have hx := hxs (Fin.last k)
  constructor
  · have hN := P.inner_self_of_norm (hnorm (Fin.last k))
    have hL : P.inner (L T 1 P.q (xs (Fin.last k))) (fun t ↦ xs (Fin.last k) (T.σ t)) =
        -lam * P.inner (fun t ↦ xs (Fin.last k) (T.σ t)) (fun t ↦ xs (Fin.last k) (T.σ t)) := by
      unfold inner
      rw [← T.deltaIntegral_const_mul]
      refine deltaIntegral_congr_Ico P.rho_a_lt_b.le fun t ht _ h2 ↦ ?_
      rw [P.L_eq_of_isSolution hx.1 (P.mem_kappa2_of_lt_b ht h2)]
      ring
    rw [rayleigh, hL, hN, norm, hN, Real.sqrt_one]
    ring
  · intro y hy hya hyb hy0 horth
    have hon := P.orthonormal_eigen (hinj.comp (Fin.castSucc_injective k))
      (fun i ↦ hxs i.castSucc) (fun i ↦ hnorm i.castSucc)
    have hlt : ∀ i : Fin k, ls i.castSucc < lam := fun i ↦
      P.lt_of_isKth (hls i.castSucc) (hls (Fin.last k)) (Fin.castSucc_lt_last i)
    have hn : (P.genZeros (P.sol lam)).encard = k := by
      rw [← zeroCount, P.zeroCount_eq, ← eigCount, ← P.eigCount_eq_of_isEigenvalue (hls _).1,
        P.eigCount_of_isKth (hls _), Fin.val_last]
    refine P.le_rayleigh hy hy0 (P.picone_bound (c := P.γ) (d := P.δ)
      (fun i ↦ (hxs i.castSucc).1) hon (fun i ↦ (hxs i.castSucc).2.1) P.cd_ne_zero
      (fun i ↦ (hxs i.castSucc).2.2.1) (Or.inr (Or.inl ((P.isEigenvalue_iff lam).1 (hls _).1)))
      hlt hn hy hya hyb horth)

end SLProblem

end TimeScale.SelfAdjoint
