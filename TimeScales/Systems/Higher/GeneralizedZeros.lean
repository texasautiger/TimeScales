/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Higher.Basic

/-!
# Generalized zeros (Bohner & Peterson, §5.5, Definition 5.121 through Exercise 5.123)

For a real-valued `y` with derivatives `D k = y^{Δ^k}`, `y` has a generalized zero of order at
least `k` at `t` if (5.93) `y^{Δ^i}(t) = 0` for `0 ≤ i ≤ k - 1`, or (5.94) `y^{Δ^i}(t) = 0` for
`0 ≤ i ≤ k - 2` and `y^{Δ^{k-1}}(ρ(t)) y^{Δ^{k-1}}(t) < 0`.

## Main statements

* Definition 5.121: `TimeScale.Systems.HasGZ`.
* `TimeScale.Systems.isLeftScattered_of_gz`: in the case (5.94), `t` is left-scattered.
* Lemma 5.122 and Exercise 5.123: `TimeScale.Systems.gz_rho_iff`.
-/

@[expose] public section
open Set Filter Topology

namespace TimeScale.Systems

open TimeScale

variable {T : TimeScale}

/-- **Definition 5.121.** `y` (with derivatives `D k = y^{Δ^k}`) has a generalized zero of order
at least `k` at `t`: (5.93) or (5.94). -/
def HasGZ (T : TimeScale) (D : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : Prop :=
  (∀ i < k, D i t = 0) ∨ ((∀ i < k - 1, D i t = 0) ∧ D (k - 1) (T.ρ t) * D (k - 1) t < 0)

/-- In the case (5.94) of Definition 5.121, `t` is left-scattered. -/
theorem isLeftScattered_of_gz {D : ℕ → ℝ → ℝ} {k : ℕ} {t : ℝ} (ht : t ∈ T)
    (h : D k (T.ρ t) * D k t < 0) : T.IsLeftScattered t := by
  refine ⟨ht, lt_of_le_of_ne (T.rho_le t) fun e ↦ ?_⟩
  rw [e] at h
  exact (mul_self_nonneg _).not_gt h

/-- Below a left-scattered point where `y, …, y^{Δ^{m-1}}` vanish,
`y^{Δ^j}(ρ(t)) = (-1)^j y(ρ(t)) / μ(ρ(t))^j` for `j ≤ m`. -/
theorem chain_rho {D : ℕ → ℝ → ℝ} {m : ℕ} (hD : IsDeltaChain T D m) {t : ℝ}
    (ht : T.IsLeftScattered t) (h0 : ∀ i < m, D i t = 0) :
    ∀ j ≤ m, D j (T.ρ t) = (-1) ^ j * D 0 (T.ρ t) / T.μ (T.ρ t) ^ j := by
  have hσ := T.sigma_rho_of_isLeftScattered ht
  have hρ : T.ρ t ∈ T.kappa := T.mem_kappa_of_lt (T.rho_mem ht.1) ht.1 ht.rho_lt
  have hμ : 0 < T.μ (T.ρ t) := (T.mu_pos_iff _).mpr (by rw [hσ]; exact ht.rho_lt)
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hD.sigma (k := j) (by omega) hρ
    rw [hσ, h0 j (by omega), ih (by omega), smul_eq_mul] at h
    field_simp at h
    rw [eq_div_iff (pow_ne_zero _ hμ.ne'), pow_succ, pow_succ]
    linear_combination (-1 : ℝ) * h

/-- **Lemma 5.122** and **Exercise 5.123.** Given `y^{Δ^i}(t) = 0` for `i < m`, condition (5.94)
`y^{Δ^m}(ρ(t)) y^{Δ^m}(t) < 0` holds iff (5.95) `(-1)^m y(ρ(t)) y^{Δ^m}(t) < 0` holds. -/
theorem gz_rho_iff {D : ℕ → ℝ → ℝ} {m : ℕ} (hD : IsDeltaChain T D m) {t : ℝ} (ht : t ∈ T)
    (h0 : ∀ i < m, D i t = 0) :
    D m (T.ρ t) * D m t < 0 ↔ (-1) ^ m * D 0 (T.ρ t) * D m t < 0 := by
  rcases (T.rho_le t).eq_or_lt with e | hlt
  · rw [e]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · rw [h0 0 hm, mul_zero, zero_mul]
      exact iff_of_false (mul_self_nonneg _).not_gt (lt_irrefl 0)
  · have hls : T.IsLeftScattered t := ⟨ht, hlt⟩
    have hμ : 0 < T.μ (T.ρ t) :=
      (T.mu_pos_iff _).mpr (by rw [T.sigma_rho_of_isLeftScattered hls]; exact hlt)
    rw [chain_rho hD hls h0 m le_rfl,
      show (-1) ^ m * D 0 (T.ρ t) / T.μ (T.ρ t) ^ m * D m t =
        ((-1) ^ m * D 0 (T.ρ t) * D m t) / T.μ (T.ρ t) ^ m by ring,
      div_lt_iff₀ (pow_pos hμ m), zero_mul]

end TimeScale.Systems
