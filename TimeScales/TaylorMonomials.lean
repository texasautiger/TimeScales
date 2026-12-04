/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SecondOrder.Annihilator
public import TimeScales.Leibniz

/-!
# Taylor monomials `h_k(t, s)` (Bohner & Peterson, §1.6, used in §3.10)

TimeScales covers Chapter 1 only through §1.4, so we define the monomials of §1.6 here:
`h₀(t, s) = 1` and `h_{k+1}(t, s) = ∫_s^t h_k(τ, s) Δτ` (equation (1.9)).

## Main statements

* `BPCh3.hasDeltaDerivAt_taylorMono`: `h_{k+1}^Δ(t, s) = h_k(t, s)`.
* `BPCh3.norm_taylorMono_le`: `|h_k(t, s)| ≤ |t - s|^k`.
* `BPCh3.norm_taylorMono_sub_le`, `BPCh3.exists_lipschitz_taylorMono_right`: `h_k` is locally
  Lipschitz in each variable.
* `BPCh3.isRdContinuous_taylorMono_sigma`: `r ↦ h_k(t, σ(r))` is rd-continuous, which is what
  the convolution `h_k * g` of Definition 3.104 needs.
-/

@[expose] public section

open Set Filter Topology

namespace BPCh3

open TimeScale

variable (T : TimeScale)

/-- The time scale Taylor monomials `h_k(t, s)` (Bohner & Peterson, (1.9)). -/
noncomputable def taylorMono : ℕ → ℝ → ℝ → ℂ
  | 0, _, _ => 1
  | k + 1, t, s => T.deltaIntegral (fun τ ↦ taylorMono k τ s) s t

variable {T}

/-- `h_k(·, s)` is rd-continuous (indeed continuous on `T`). -/
theorem isRdContinuous_taylorMono (k : ℕ) {s : ℝ} (hs : s ∈ T) :
    T.IsRdContinuous (fun τ ↦ taylorMono T k τ s) := by
  induction k with
  | zero => exact isRdContinuous_const T 1
  | succ k ih =>
    exact IsRdContinuous.of_continuousOn fun t ht ↦
      (T.hasDeltaDerivAt_deltaIntegral ih hs ht).continuousWithinAt ht

/-- `h_{k+1}^Δ(t, s) = h_k(t, s)` on `T^κ` (Bohner & Peterson, (1.9) and Theorem 1.74). -/
theorem hasDeltaDerivAt_taylorMono (k : ℕ) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (fun u ↦ taylorMono T (k + 1) u s) (taylorMono T k t s) t :=
  T.hasDeltaDerivAt_deltaIntegral (isRdContinuous_taylorMono k hs) hs ht.1

theorem taylorMono_zero_apply (t s : ℝ) : taylorMono T 0 t s = 1 := rfl

theorem taylorMono_succ_apply (k : ℕ) (t s : ℝ) :
    taylorMono T (k + 1) t s = T.deltaIntegral (fun τ ↦ taylorMono T k τ s) s t := rfl

@[simp]
theorem taylorMono_succ_self (k : ℕ) (t : ℝ) : taylorMono T (k + 1) t t = 0 :=
  T.deltaIntegral_self _ _

/-- `h_{k+1}(ξ, u) - h_{k+1}(ξ', u) = ∫_{ξ'}^{ξ} h_k(τ, u) Δτ`. -/
theorem taylorMono_succ_sub (k : ℕ) {ξ ξ' u : ℝ} (hξ : ξ ∈ T) (hξ' : ξ' ∈ T) (hu : u ∈ T) :
    taylorMono T (k + 1) ξ u - taylorMono T (k + 1) ξ' u =
      T.deltaIntegral (fun τ ↦ taylorMono T k τ u) ξ' ξ := by
  rw [taylorMono_succ_apply, taylorMono_succ_apply,
    ← T.deltaIntegral_add_adjacent (isRdContinuous_taylorMono k hu) hu hξ' hξ]
  abel

/-- `|h_k(ξ, u)| ≤ |ξ - u|^k` for `ξ, u ∈ T`. -/
theorem norm_taylorMono_le (k : ℕ) {ξ u : ℝ} (hξ : ξ ∈ T) (hu : u ∈ T) :
    ‖taylorMono T k ξ u‖ ≤ |ξ - u| ^ k := by
  induction k generalizing ξ with
  | zero => simp [taylorMono_zero_apply]
  | succ k ih =>
    rw [taylorMono_succ_apply, pow_succ]
    refine T.norm_deltaIntegral_le_of_norm_le_abs hu hξ fun τ hτ h1 h2 ↦ ?_
    exact (ih hτ).trans (pow_le_pow_left₀ (abs_nonneg _)
      (TimeScale.abs_sub_le_of_mem_Ico_min_max h1 h2) k)

/-- `h_k` is Lipschitz in its first variable on bounded sets:
`|h_k(ξ, u) - h_k(ξ', u)| ≤ B^{k-1} |ξ - ξ'|` when `|ξ - u|, |ξ' - u| ≤ B`. -/
theorem norm_taylorMono_sub_le (k : ℕ) {ξ ξ' u B : ℝ} (hξ : ξ ∈ T) (hξ' : ξ' ∈ T) (hu : u ∈ T)
    (h1 : |ξ - u| ≤ B) (h2 : |ξ' - u| ≤ B) :
    ‖taylorMono T k ξ u - taylorMono T k ξ' u‖ ≤ B ^ (k - 1) * |ξ - ξ'| := by
  cases k with
  | zero => simp [taylorMono_zero_apply]
  | succ k =>
    rw [taylorMono_succ_sub k hξ hξ' hu, Nat.add_sub_cancel]
    refine T.norm_deltaIntegral_le_of_norm_le_abs hξ' hξ fun τ hτ hτ1 hτ2 ↦ ?_
    have hb1 := abs_le.mp h1
    have hb2 := abs_le.mp h2
    have hmin := le_min (show u - B ≤ ξ' by linarith) (show u - B ≤ ξ by linarith)
    have hmax := max_le (show ξ' ≤ u + B by linarith) (show ξ ≤ u + B by linarith)
    have : |τ - u| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (norm_taylorMono_le k hτ hu).trans (pow_le_pow_left₀ (abs_nonneg _) this k)

/-- `h_k` is Lipschitz in its second variable on bounded sets. -/
theorem exists_lipschitz_taylorMono_right (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ ξ ∈ T, ∀ u ∈ T, ∀ u' ∈ T, |ξ| ≤ R → |u| ≤ R → |u'| ≤ R →
      ‖taylorMono T k ξ u - taylorMono T k ξ u'‖ ≤ C * |u - u'| := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun ξ _ u _ u' _ _ _ _ ↦ by simp [taylorMono_zero_apply]⟩
  | succ k ih =>
    obtain ⟨C, hC, hCb⟩ := ih
    refine ⟨(2 * R) ^ k + 2 * R * C, by positivity, fun ξ hξ u hu u' hu' hξR huR hu'R ↦ ?_⟩
    have hk := isRdContinuous_taylorMono k hu
    have hk' := isRdContinuous_taylorMono k hu'
    have e : taylorMono T (k + 1) ξ u - taylorMono T (k + 1) ξ u' =
        T.deltaIntegral (fun τ ↦ taylorMono T k τ u) u u' +
          T.deltaIntegral (fun τ ↦ taylorMono T k τ u - taylorMono T k τ u') u' ξ := by
      rw [taylorMono_succ_apply, taylorMono_succ_apply, T.deltaIntegral_sub hk hk' hu' hξ,
        ← T.deltaIntegral_add_adjacent hk hu hu' hξ]
      abel
    have hR1 := abs_le.mp hξR
    have hR2 := abs_le.mp huR
    have hR3 := abs_le.mp hu'R
    have hI1 : ‖T.deltaIntegral (fun τ ↦ taylorMono T k τ u) u u'‖ ≤ (2 * R) ^ k * |u' - u| := by
      refine T.norm_deltaIntegral_le_of_norm_le_abs hu hu' fun τ hτ h1 h2 ↦ ?_
      have h3 : |τ - u| ≤ 2 * R :=
        (TimeScale.abs_sub_le_of_mem_Ico_min_max h1 h2).trans
          (abs_le.mpr ⟨by linarith, by linarith⟩)
      exact (norm_taylorMono_le k hτ hu).trans (pow_le_pow_left₀ (abs_nonneg _) h3 k)
    have hI2 : ‖T.deltaIntegral (fun τ ↦ taylorMono T k τ u - taylorMono T k τ u') u' ξ‖ ≤
        C * |u - u'| * |ξ - u'| := by
      refine T.norm_deltaIntegral_le_of_norm_le_abs hu' hξ fun τ hτ h1 h2 ↦ ?_
      have : |τ| ≤ R := abs_le.mpr ⟨by
        have := le_min (show -R ≤ u' by linarith) (show -R ≤ ξ by linarith)
        linarith, by
        have := max_le (show u' ≤ R by linarith) (show ξ ≤ R by linarith)
        linarith⟩
      exact hCb τ hτ u hu u' hu' this huR hu'R
    have hξu' : |ξ - u'| ≤ 2 * R := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [e, abs_sub_comm u' u] at *
    calc _ ≤ (2 * R) ^ k * |u - u'| + C * |u - u'| * |ξ - u'| :=
          (norm_add_le _ _).trans (add_le_add hI1 hI2)
      _ ≤ (2 * R) ^ k * |u - u'| + C * |u - u'| * (2 * R) := by
          gcongr
      _ = ((2 * R) ^ k + 2 * R * C) * |u - u'| := by ring

/-- `u ↦ h_k(ξ, u)` is continuous on `T`. -/
theorem continuousOn_taylorMono_right (k : ℕ) {ξ : ℝ} (hξ : ξ ∈ T) :
    ContinuousOn (fun u ↦ taylorMono T k ξ u) (T : Set ℝ) := by
  intro u₀ hu₀
  obtain ⟨C, hC, hCb⟩ := exists_lipschitz_taylorMono_right (T := T) k
    (show 0 ≤ |ξ| + |u₀| + 1 by positivity)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (C + 1)), by positivity, fun {u} hu hd ↦ ?_⟩
  rw [Real.dist_eq, lt_min_iff] at hd
  rw [dist_eq_norm]
  have huR : |u| ≤ |ξ| + |u₀| + 1 := by
    have := abs_sub_abs_le_abs_sub u u₀
    linarith [abs_nonneg ξ]
  calc _ ≤ C * |u - u₀| := hCb ξ hξ u hu u₀ hu₀ (by linarith [abs_nonneg u₀]) huR
        (by linarith [abs_nonneg ξ])
    _ ≤ (C + 1) * |u - u₀| := by nlinarith [abs_nonneg (u - u₀)]
    _ < (C + 1) * (ε / (C + 1)) := by gcongr; exact hd.2
    _ = ε := by field_simp

/-- `r ↦ h_k(ξ, σ(r))` is rd-continuous. -/
theorem isRdContinuous_taylorMono_sigma (k : ℕ) {ξ : ℝ} (hξ : ξ ∈ T) :
    T.IsRdContinuous (fun r ↦ taylorMono T k ξ (T.σ r)) :=
  (IsRdContinuous.of_continuousOn (continuousOn_taylorMono_right k hξ)).sigmaComp

end BPCh3
