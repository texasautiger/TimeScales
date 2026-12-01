import Mathlib

/-!
# Sandbox 1: Time Scales, Jump Operators, and Graininess

Try this file directly in your browser on `live.lean-lang.org`!
It imports only `Mathlib` and introduces the core definitions of a time scale
`T ⊆ ℝ`, forward jump `σ(t)`, and graininess `μ(t) = σ(t) - t` across three
canonical examples: `ℝ`, `hℤ`, and the quantum scale `q^ℕ₀`.
-/

open Set

namespace TimeScalesSandbox

/-- A time scale `T` is a nonempty closed subset of `ℝ`. -/
structure TimeScale where
  carrier : Set ℝ
  isClosed' : IsClosed carrier
  nonempty' : carrier.Nonempty

instance : SetLike TimeScale ℝ where
  coe T := T.carrier
  coe_injective T₁ T₂ h := by cases T₁; cases T₂; congr

namespace TimeScale

/-- Forward jump operator `σ(t) = inf {s ∈ T | t < s}` (or `t` at a maximum). -/
noncomputable def σ (T : TimeScale) (t : ℝ) : ℝ :=
  open scoped Classical in
  if ∃ s ∈ T, t < s then sInf {s : ℝ | s ∈ T ∧ t < s} else t

/-- Graininess function `μ(t) = σ(t) - t`. -/
noncomputable def μ (T : TimeScale) (t : ℝ) : ℝ :=
  T.σ t - t

theorem sigma_eq_sInf (T : TimeScale) {t : ℝ} (h : ∃ s ∈ T, t < s) :
    T.σ t = sInf {s : ℝ | s ∈ T ∧ t < s} := by
  unfold σ; simp [h]

theorem le_sigma (T : TimeScale) (t : ℝ) : t ≤ T.σ t := by
  unfold σ
  split_ifs with h
  · exact le_csInf h fun _ hs ↦ hs.2.le
  · exact le_rfl

theorem mu_nonneg (T : TimeScale) (t : ℝ) : 0 ≤ T.μ t :=
  sub_nonneg.mpr (T.le_sigma t)

/-! ### Example 1: The continuous real line `ℝ` -/

def reals : TimeScale where
  carrier := univ
  isClosed' := isClosed_univ
  nonempty' := ⟨0, trivial⟩

theorem sigma_reals (t : ℝ) : reals.σ t = t := by
  have h : ∃ s ∈ reals, t < s := ⟨t + 1, trivial, by linarith⟩
  rw [reals.sigma_eq_sInf h]
  refine le_antisymm ?_ (le_csInf h fun _ hs ↦ hs.2.le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact csInf_le ⟨t, fun _ hs ↦ hs.2.le⟩ ⟨trivial, by linarith⟩

theorem mu_reals (t : ℝ) : reals.μ t = 0 := by
  simp [μ, sigma_reals]

/-! ### Example 2: The uniform lattice `hℤ` (`h > 0`) -/

theorem isClosed_range_intCast : IsClosed (range (Int.cast : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hlt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun heq ↦ hx ⟨⌊x⌋, heq⟩
  have hgt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  refine ⟨min (x - ⌊x⌋) ((⌊x⌋ : ℝ) + 1 - x), lt_min (by linarith) (by linarith), ?_⟩
  intro y hy ⟨n, hn⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hy1 : (⌊x⌋ : ℝ) < y := by
    have := (abs_lt.mp (lt_of_lt_of_le hy (min_le_left _ _))).1
    linarith
  have hy2 : y < (⌊x⌋ : ℝ) + 1 := by
    have := (abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _))).2
    linarith
  rw [← hn] at hy1 hy2
  have hn1 : ⌊x⌋ < n := by exact_mod_cast hy1
  have hn2 : n < ⌊x⌋ + 1 := by exact_mod_cast hy2
  omega

def hIntegers (h : ℝ) (hh : 0 < h) : TimeScale where
  carrier := range (fun n : ℤ ↦ h * (n : ℝ))
  isClosed' := by
    have hhomeo : IsClosedMap (fun x : ℝ ↦ h * x) :=
      (Homeomorph.mulLeft₀ h hh.ne').isClosedMap
    have hEq : (fun x : ℝ ↦ h * x) '' range (Int.cast : ℤ → ℝ) =
        range (fun n : ℤ ↦ h * (n : ℝ)) := by
      ext y; simp [Set.mem_image, Set.mem_range]
    rw [← hEq]
    exact hhomeo _ isClosed_range_intCast
  nonempty' := ⟨0, 0, by simp⟩

theorem sigma_hIntegers {h : ℝ} (hh : 0 < h) (n : ℤ) :
    (hIntegers h hh).σ (h * n) = h * ((n + 1 : ℤ) : ℝ) := by
  have hex : ∃ s ∈ hIntegers h hh, h * (n : ℝ) < s :=
    ⟨h * ((n + 1 : ℤ) : ℝ), ⟨n + 1, rfl⟩, by push_cast; nlinarith⟩
  rw [(hIntegers h hh).sigma_eq_sInf hex]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨h * n, fun _ hs ↦ hs.2.le⟩ ⟨⟨n + 1, rfl⟩, by push_cast; nlinarith⟩
  · refine le_csInf hex ?_
    rintro _ ⟨⟨m, rfl⟩, hlt⟩
    have hnm : (n : ℝ) < (m : ℝ) := lt_of_mul_lt_mul_left hlt hh.le
    have hnmZ : n < m := by exact_mod_cast hnm
    have hleZ : n + 1 ≤ m := Int.add_one_le_iff.mpr hnmZ
    have hleR : ((n + 1 : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hleZ
    exact mul_le_mul_of_nonneg_left hleR hh.le

theorem mu_hIntegers {h : ℝ} (hh : 0 < h) (n : ℤ) :
    (hIntegers h hh).μ (h * n) = h := by
  rw [μ, sigma_hIntegers hh n]
  push_cast
  ring

/-! ### Example 3: The quantum time scale `q^ℕ₀` (`q > 1`) -/

def qNumbers (q : ℝ) (hq : 1 < q) : TimeScale where
  carrier := range (fun n : ℕ ↦ q ^ n)
  isClosed' := by
    have hmono : StrictMono (fun n : ℕ ↦ q ^ n) := pow_right_strictMono₀ hq
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro x hx
    have htend : Filter.Tendsto (fun n : ℕ ↦ q ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hq
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp htend (|x| + 2)).exists
    let S : Finset ℕ := Finset.range N
    have hne : ∀ n ∈ S, x ≠ q ^ n := fun n _ heq ↦ hx ⟨n, heq.symm⟩
    by_cases hS : S.Nonempty
    · let d := S.inf' hS (fun n ↦ |x - q ^ n|)
      have hd : 0 < d := by
        rw [Finset.lt_inf'_iff]
        intro n hn
        exact abs_pos.mpr (sub_ne_zero.mpr (hne n hn))
      refine ⟨min 1 d, lt_min one_pos hd, ?_⟩
      rintro y hy ⟨n, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy
      by_cases hn : n < N
      · have hle : d ≤ |x - q ^ n| := Finset.inf'_le _ (Finset.mem_range.mpr hn)
        have hlt : |q ^ n - x| < d := lt_of_lt_of_le hy (min_le_right _ _)
        rw [abs_sub_comm] at hlt
        linarith
      · have hge : |x| + 2 ≤ q ^ n := hN.trans (hmono.monotone (not_lt.mp hn))
        have hlt : |q ^ n - x| < 1 := lt_of_lt_of_le hy (min_le_left _ _)
        linarith [(abs_lt.mp hlt).2, le_abs_self x]
    · refine ⟨1, one_pos, ?_⟩
      rintro y hy ⟨n, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hN0 : N = 0 := by
        by_contra h0
        exact hS ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero h0)⟩
      have hge : |x| + 2 ≤ q ^ n := hN.trans (hmono.monotone (by omega))
      linarith [(abs_lt.mp hy).2, le_abs_self x]
  nonempty' := ⟨1, 0, pow_zero q⟩

theorem sigma_qNumbers {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (qNumbers q hq).σ (q ^ n) = q ^ (n + 1) := by
  have hqpos : 0 < q := by linarith
  have hlt_next : q ^ n < q ^ (n + 1) := by
    rw [pow_succ]
    have hpos : 0 < q ^ n := pow_pos hqpos n
    nlinarith
  have hex : ∃ s ∈ qNumbers q hq, q ^ n < s := ⟨q ^ (n + 1), ⟨n + 1, rfl⟩, hlt_next⟩
  rw [(qNumbers q hq).sigma_eq_sInf hex]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨q ^ n, fun _ hs ↦ hs.2.le⟩ ⟨⟨n + 1, rfl⟩, hlt_next⟩
  · refine le_csInf hex ?_
    rintro _ ⟨⟨m, rfl⟩, hlt⟩
    have hnm : n < m := (pow_lt_pow_iff_right₀ hq).mp hlt
    exact pow_le_pow_right₀ hq.le hnm

theorem mu_qNumbers {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (qNumbers q hq).μ (q ^ n) = (q - 1) * q ^ n := by
  rw [μ, sigma_qNumbers hq n, pow_succ]
  ring

/-! ### Exercise: Try completing this proof in the browser! -/

/-- Prove that every point `q^n` of the quantum scale `q^ℕ₀` (`q > 1`) has strictly
positive graininess `0 < μ(q^n)`. (Hint: use `mu_qNumbers` and `mul_pos` / `pow_pos`!) -/
theorem exercise_mu_qNumbers_pos {q : ℝ} (hq : 1 < q) (n : ℕ) :
    0 < (qNumbers q hq).μ (q ^ n) := by
  sorry

end TimeScale
end TimeScalesSandbox
