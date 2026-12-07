/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.TaylorMonomials

/-!
# Higher derivatives, Leibniz formula, and Taylor's formula on time scales

This file develops truncated time scales `T^{κ^n}`, higher delta derivatives (Bohner & Peterson,
Definition 1.27), the `n`-th order Leibniz formula (Theorem 1.32), and the generalized Taylor
polynomials and Taylor's formulas (Bohner & Peterson, §1.6: Lemmas 1.108–1.110,
Theorems 1.111–1.113).

The bundled `IsCrdDelta` predicate requires rd-continuity of the derivative at points of
`T^κ`, relative to the original time scale. `IsCrdDelta2` imposes the same condition again
on the first truncation. The latter is not in general closed under multiplication: on
`[0,1] ∪ {2}`, the derivative of `t ↦ t²` jumps at the right endpoint of the first truncation.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeScale

/-! ### Set-level truncation `truncate` and iterated domains `T^{κ^n}` (Definition 1.27) -/

/-- Set-level truncation `S^κ` (Bohner & Peterson, Definition 1.1 / Definition 1.27):
removes a maximum of `S` that is not a left-limit point of `S` (i.e., removes a left-scattered
maximum of a nontrivial closed set, and maps a singleton to `∅`). -/
def truncate (S : Set ℝ) : Set ℝ :=
  {t ∈ S | ¬(IsGreatest S t ∧ t ∉ closure (S ∩ Iio t))}

theorem mem_truncate_iff {S : Set ℝ} {t : ℝ} :
    t ∈ truncate S ↔ t ∈ S ∧ ¬(IsGreatest S t ∧ t ∉ closure (S ∩ Iio t)) :=
  Iff.rfl

theorem truncate_subset (S : Set ℝ) : truncate S ⊆ S :=
  fun _ h ↦ h.1

theorem mem_truncate_of_lt {S : Set ℝ} {t u : ℝ} (ht : t ∈ S) (hu : u ∈ S) (htu : t < u) :
    t ∈ truncate S :=
  ⟨ht, fun h ↦ not_le.mpr htu (h.1.2 hu)⟩

@[simp]
theorem truncate_empty : truncate ∅ = ∅ := by
  ext t
  simp [truncate]

theorem truncate_eq_self_of_no_max {S : Set ℝ} (h : ∀ t ∈ S, ∃ u ∈ S, t < u) :
    truncate S = S :=
  Subset.antisymm (truncate_subset S) fun t ht ↦
    let ⟨_, hu, htu⟩ := h t ht
    mem_truncate_of_lt ht hu htu

theorem subsingleton_diff_truncate (S : Set ℝ) : (S \ truncate S).Subsingleton := by
  intro a ha b hb
  have ha' : IsGreatest S a := by
    by_contra h
    exact ha.2 ⟨ha.1, fun h' ↦ h h'.1⟩
  have hb' : IsGreatest S b := by
    by_contra h
    exact hb.2 ⟨hb.1, fun h' ↦ h h'.1⟩
  exact le_antisymm (hb'.2 ha.1) (ha'.2 hb.1)

theorem isClosed_truncate {S : Set ℝ} (hS : IsClosed S) : IsClosed (truncate S) := by
  by_cases hm : ∃ m, IsGreatest S m ∧ m ∉ closure (S ∩ Iio m)
  · obtain ⟨m, hm, hmncl⟩ := hm
    have heq : truncate S = S ∩ closure (S ∩ Iio m) := by
      ext t
      constructor
      · intro ht
        refine ⟨ht.1, ?_⟩
        have hne : t ≠ m := by rintro rfl; exact ht.2 ⟨hm, hmncl⟩
        exact subset_closure ⟨ht.1, lt_of_le_of_ne (hm.2 ht.1) hne⟩
      · rintro ⟨htS, htcls⟩
        have hne : t ≠ m := fun h ↦ hmncl (h ▸ htcls)
        exact mem_truncate_of_lt htS hm.1 (lt_of_le_of_ne (hm.2 htS) hne)
    rw [heq]
    exact hS.inter isClosed_closure
  · push Not at hm
    have heq : truncate S = S := Subset.antisymm (truncate_subset S) fun t ht ↦
      ⟨ht, fun ⟨hmax, hnot⟩ ↦ hnot (hm t hmax)⟩
    rw [heq]
    exact hS

theorem truncate_coe_eq_kappa (T : TimeScale) : truncate (T : Set ℝ) = T.kappa := by
  ext t
  simp only [mem_truncate_iff, T.mem_kappa_iff]
  refine and_congr_right fun ht ↦ not_congr <| and_congr_right fun _ ↦ not_congr ?_
  rw [T.isLeftDense_iff_nhdsWithin_Iio_neBot ht, mem_closure_iff_nhdsWithin_neBot]

variable (T : TimeScale)

/-- The `n`-th truncated time scale `T^{κ^n}` (Bohner & Peterson, Definition 1.27),
defined inductively by `T^{κ^0} = T` and `T^{κ^{n+1}} = (T^{κ^n})^κ`. -/
def kappaN (n : ℕ) : Set ℝ :=
  truncate^[n] (T : Set ℝ)

@[simp]
theorem kappaN_zero : kappaN T 0 = T :=
  rfl

@[simp]
theorem kappaN_one : kappaN T 1 = T.kappa :=
  truncate_coe_eq_kappa T

@[simp]
theorem mem_kappaN_one_iff {t : ℝ} : t ∈ kappaN T 1 ↔ t ∈ T.kappa := by
  rw [kappaN_one]

theorem kappaN_succ (n : ℕ) : kappaN T (n + 1) = truncate (kappaN T n) :=
  Function.iterate_succ_apply' truncate n (T : Set ℝ)

theorem isClosed_kappaN (n : ℕ) : IsClosed (kappaN T n) := by
  induction n with
  | zero => exact T.isClosed
  | succ n ih => rw [kappaN_succ]; exact isClosed_truncate ih

theorem kappaN_succ_subset (n : ℕ) : kappaN T (n + 1) ⊆ kappaN T n := by
  rw [kappaN_succ]
  exact truncate_subset _

theorem kappaN_antitone : Antitone (kappaN T) :=
  antitone_nat_of_succ_le (kappaN_succ_subset T)

theorem kappaN_subset (n : ℕ) : kappaN T n ⊆ (T : Set ℝ) :=
  T.kappaN_antitone (Nat.zero_le n)

theorem finite_diff_kappaN (n : ℕ) : ((T : Set ℝ) \ kappaN T n).Finite := by
  induction n with
  | zero => simp [kappaN_zero]
  | succ n ih =>
    have hsub : (T : Set ℝ) \ kappaN T (n + 1) ⊆
        ((T : Set ℝ) \ kappaN T n) ∪ (kappaN T n \ truncate (kappaN T n)) := by
      intro x hx
      by_cases hxn : x ∈ kappaN T n
      · exact Or.inr ⟨hxn, by rw [← kappaN_succ]; exact hx.2⟩
      · exact Or.inl ⟨hx.1, hxn⟩
    exact (ih.union (subsingleton_diff_truncate _).finite).subset hsub

/-- Strict twice-truncated set `{t ∈ T^κ | σ(t) ∈ T^κ}`, used for `T`-based second derivatives
in Chapters 3–4 (`TimeScale.SecondOrder.kappa2`). Note that on mixed time scales such as
`T = [0, 1] ∪ {2}`, `1 ∈ kappaN T 2` while `1 ∉ kappa2 T` (see `kappa2_subset_kappaN_two` and
`kappa2_eq_kappaN_two_iff`). -/
def kappa2 : Set ℝ := {t ∈ T.kappa | T.σ t ∈ T.kappa}

variable {T}

/-- `kappaN T n` is downward-closed in `T`. -/
theorem mem_kappaN_of_le {n : ℕ} {t u : ℝ} (ht : t ∈ T) (hu : u ∈ kappaN T n) (htu : t ≤ u) :
    t ∈ kappaN T n := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rw [kappaN_succ] at hu ⊢
    rcases htu.lt_or_eq with hlt | rfl
    · exact mem_truncate_of_lt (ih hu.1) hu.1 hlt
    · exact hu

/-- Any point removed by `n` truncations lies strictly above every remaining point of `T^{κ^n}`. -/
theorem lt_of_mem_kappaN_of_not_mem {n : ℕ} {t x : ℝ} (ht : t ∈ kappaN T n) (hxT : x ∈ T)
    (hxn : x ∉ kappaN T n) : t < x := by
  by_contra hle
  exact hxn (mem_kappaN_of_le hxT ht (le_of_not_gt hle))

/-- Iterating the backward jump operator `n` times lands in `T^{κ^n}` whenever `T^{κ^n}` is
nonempty. -/
theorem rho_iter_mem_kappaN {n : ℕ} {t : ℝ} (ht : t ∈ T) (hne : (kappaN T n).Nonempty) :
    (T.ρ)^[n] t ∈ kappaN T n := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    have hne' : (kappaN T n).Nonempty := hne.mono (T.kappaN_succ_subset n)
    have hu : (T.ρ)^[n] t ∈ kappaN T n := ih hne'
    have huT : (T.ρ)^[n] t ∈ T := T.kappaN_subset n hu
    rw [Function.iterate_succ_apply', kappaN_succ]
    have hρu : T.ρ ((T.ρ)^[n] t) ∈ kappaN T n :=
      mem_kappaN_of_le (T.rho_mem huT) hu (T.rho_le _)
    refine ⟨hρu, ?_⟩
    rintro ⟨hmax, hncl⟩
    have hρeq : T.ρ ((T.ρ)^[n] t) = (T.ρ)^[n] t :=
      le_antisymm (T.rho_le _) (hmax.2 hu)
    obtain ⟨α, hα⟩ := hne
    rw [kappaN_succ] at hα
    have hαne : α ≠ T.ρ ((T.ρ)^[n] t) := fun h ↦ hα.2 ⟨h ▸ hmax, h ▸ hncl⟩
    have hαlt : α < (T.ρ)^[n] t := hρeq ▸ lt_of_le_of_ne (hmax.2 hα.1) hαne
    have hld : T.IsLeftDense ((T.ρ)^[n] t) := ⟨huT, hρeq, α, T.kappaN_subset n hα.1, hαlt⟩
    have hclT : (T.ρ)^[n] t ∈ closure ((T : Set ℝ) ∩ Iio ((T.ρ)^[n] t)) :=
      mem_closure_iff_nhdsWithin_neBot.mpr
        ((T.isLeftDense_iff_nhdsWithin_Iio_neBot huT).mp hld)
    have hsub : (T : Set ℝ) ∩ Iio ((T.ρ)^[n] t) ⊆ kappaN T n ∩ Iio ((T.ρ)^[n] t) :=
      fun x hx ↦ ⟨mem_kappaN_of_le hx.1 hu hx.2.le, hx.2⟩
    exact hncl (hρeq.symm ▸ closure_mono hsub hclT)

/-- The strict twice-truncated set `kappa2 T` is always contained in Bohner & Peterson's
inductively defined `kappaN T 2`. -/
theorem kappa2_subset_kappaN_two : kappa2 T ⊆ kappaN T 2 := by
  intro t ⟨htκ, hσκ⟩
  rw [kappaN_succ, kappaN_one]
  refine ⟨htκ, ?_⟩
  rintro ⟨hmax, hncl⟩
  have hnld : ¬T.IsLeftDense t := by
    intro hld
    have hclT : t ∈ closure ((T : Set ℝ) ∩ Iio t) :=
      mem_closure_iff_nhdsWithin_neBot.mpr
        ((T.isLeftDense_iff_nhdsWithin_Iio_neBot htκ.1).mp hld)
    have hsub : (T : Set ℝ) ∩ Iio t ⊆ T.kappa ∩ Iio t :=
      fun x hx ↦ ⟨T.mem_kappa_of_lt hx.1 htκ.1 hx.2, hx.2⟩
    exact hncl (closure_mono hsub hclT)
  have hnotmax : ¬IsGreatest (T : Set ℝ) t := fun hm ↦ htκ.2 ⟨hm, hnld⟩
  have hex : ∃ s ∈ T, t < s := by
    by_contra h
    push Not at h
    exact hnotmax ⟨htκ.1, h⟩
  obtain ⟨s, hsT, hts⟩ := hex
  have hs_notκ : s ∉ T.kappa := fun hsκ ↦ not_le.mpr hts (hmax.2 hsκ)
  have hσ_le : T.σ t ≤ s := T.sigma_le_of_lt hsT hts
  have hσ_eq : T.σ t = s := by
    rcases hσ_le.lt_or_eq with hlt | heq
    · exfalso
      have hlt_t : t < T.σ t := by
        rcases (T.le_sigma t).lt_or_eq with h | h
        · exact h
        · exfalso
          have hrd : T.IsRightDense t := ⟨htκ.1, h.symm, s, hsT, hts⟩
          obtain ⟨u, huT, htu, hus⟩ := (T.isRightDense_iff htκ.1).mp hrd (s - t) (sub_pos.mpr hts)
          have huκ : u ∈ T.kappa := T.mem_kappa_of_lt huT hsT (by linarith)
          exact not_le.mpr htu (hmax.2 huκ)
      exact not_le.mpr hlt_t (hmax.2 hσκ)
    · exact heq
  exact hs_notκ (hσ_eq ▸ hσκ)

/-- `kappa2 T` equals `kappaN T 2` precisely when `T` has no left-dense point whose forward jump
leaves `T.kappa` (i.e., `T` does not end with a left-dense point followed by an isolated max). -/
theorem kappa2_eq_kappaN_two_iff :
    kappa2 T = kappaN T 2 ↔ ∀ t ∈ T.kappa, T.σ t ∉ T.kappa → ¬T.IsLeftDense t := by
  constructor
  · intro heq t htκ hσnotκ hld
    have ht2 : t ∈ kappaN T 2 := by
      rw [kappaN_succ, kappaN_one]
      refine ⟨htκ, fun ⟨_, hncl⟩ ↦ ?_⟩
      have hclT : t ∈ closure ((T : Set ℝ) ∩ Iio t) :=
        mem_closure_iff_nhdsWithin_neBot.mpr
          ((T.isLeftDense_iff_nhdsWithin_Iio_neBot htκ.1).mp hld)
      have hsub : (T : Set ℝ) ∩ Iio t ⊆ T.kappa ∩ Iio t :=
        fun x hx ↦ ⟨T.mem_kappa_of_lt hx.1 htκ.1 hx.2, hx.2⟩
      exact hncl (closure_mono hsub hclT)
    rw [← heq] at ht2
    exact hσnotκ ht2.2
  · intro h
    refine Subset.antisymm kappa2_subset_kappaN_two fun t ht2 ↦ ?_
    rw [kappaN_succ, kappaN_one] at ht2
    refine ⟨ht2.1, ?_⟩
    by_contra hσnotκ
    have hnld := h t ht2.1 hσnotκ
    have hmax : IsGreatest T.kappa t := by
      refine ⟨ht2.1, fun s hsκ ↦ ?_⟩
      by_contra hlt
      have hts : t < s := lt_of_not_ge hlt
      have hσle : T.σ t ≤ s := T.sigma_le_of_lt hsκ.1 hts
      exact hσnotκ (T.kappaN_one ▸
        mem_kappaN_of_le (n := 1) (T.sigma_mem ht2.1.1) (T.kappaN_one ▸ hsκ) hσle)
    have hncl : t ∉ closure (T.kappa ∩ Iio t) := by
      intro hcl
      have hclT : t ∈ closure ((T : Set ℝ) ∩ Iio t) :=
        closure_mono (inter_subset_inter_left _ T.kappa_subset) hcl
      exact hnld ((T.isLeftDense_iff_nhdsWithin_Iio_neBot ht2.1.1).mpr
        (mem_closure_iff_nhdsWithin_neBot.mp hclT))
    exact ht2.2 ⟨hmax, hncl⟩

theorem kappa2_eq_kappaN_two_of_kappa_eq_self (h : T.kappa = (T : Set ℝ)) :
    kappa2 T = kappaN T 2 :=
  kappa2_eq_kappaN_two_iff.mpr fun _ htκ hσnotκ _ ↦
    hσnotκ (h.symm ▸ T.sigma_mem htκ.1)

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

/-! ### Bundled truncated time scales `T^{κ^n}` and iterated `Δ`-derivatives -/

variable (T)

/-- The `n`-th truncated time scale `T^{κ^n}` bundled as a `TimeScale`,
assuming `kappaN T n` is nonempty. -/
def kappaScale (n : ℕ) (hne : (kappaN T n).Nonempty) : TimeScale :=
  ⟨kappaN T n, T.isClosed_kappaN n, hne⟩

@[simp]
theorem coe_kappaScale (n : ℕ) (hne : (kappaN T n).Nonempty) :
    (T.kappaScale n hne : Set ℝ) = kappaN T n :=
  rfl

theorem kappaScale_zero (hne : (kappaN T 0).Nonempty) : T.kappaScale 0 hne = T :=
  TimeScale.ext fun _ ↦ Iff.rfl

@[simp]
theorem kappaScale_kappa (n : ℕ) (hne : (kappaN T n).Nonempty) :
    (T.kappaScale n hne).kappa = kappaN T (n + 1) := by
  rw [← truncate_coe_eq_kappa, coe_kappaScale, kappaN_succ]

theorem kappaScale_kappaN (n m : ℕ) (hne : (kappaN T n).Nonempty) :
    (T.kappaScale n hne).kappaN m = kappaN T (n + m) := by
  simp only [kappaN, coe_kappaScale, ← Function.iterate_add_apply, Nat.add_comm]

variable {T}

/-- Within-neighborhoods in `T^{κ^n}` agree with those in `T` at every point of `T^{κ^n}`. -/
theorem nhdsWithin_kappaScale {n : ℕ} (hne : (kappaN T n).Nonempty) {t : ℝ}
    (ht : t ∈ kappaN T n) :
    𝓝[(T.kappaScale n hne : Set ℝ)] t = 𝓝[(T : Set ℝ)] t := by
  rw [coe_kappaScale]
  let F : Set ℝ := (T : Set ℝ) \ kappaN T n
  have hFcl : IsClosed F := (T.finite_diff_kappaN n).isClosed
  have htF : t ∉ F := fun h ↦ h.2 ht
  have hmem : Fᶜ ∈ 𝓝 t := hFcl.isOpen_compl.mem_nhds htF
  have heq : (T : Set ℝ) ∩ Fᶜ = kappaN T n := by
    ext x
    simp only [F, mem_inter_iff, mem_compl_iff, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨hxT, h⟩ ↦ h hxT, fun hx ↦ ⟨T.kappaN_subset n hx, fun _ ↦ hx⟩⟩
  rw [← heq, inter_comm, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hmem)]

/-- The forward jump operator of `T^{κ^n}` agrees with `T.σ` whenever `T.σ t ∈ T^{κ^n}`. -/
theorem sigma_kappaScale_eq {n : ℕ} (hne : (kappaN T n).Nonempty) {t : ℝ}
    (ht : t ∈ kappaN T n) (hσ : T.σ t ∈ kappaN T n) :
    (T.kappaScale n hne).σ t = T.σ t := by
  set S := T.kappaScale n hne
  have htT : t ∈ T := T.kappaN_subset n ht
  by_cases hexS : ∃ s ∈ S, t < s
  · obtain ⟨s₀, hs₀S, hts₀⟩ := hexS
    have hs₀T : s₀ ∈ T := T.kappaN_subset n hs₀S
    apply le_antisymm
    · rcases (T.le_sigma t).lt_or_eq with hlt | heq
      · exact S.sigma_le_of_lt hσ hlt
      · have hrd : T.IsRightDense t := ⟨htT, heq.symm, s₀, hs₀T, hts₀⟩
        have hrdS : S.IsRightDense t := by
          rw [S.isRightDense_iff ht]
          intro ε hε
          obtain ⟨u, huT, htu, huε⟩ := (T.isRightDense_iff htT).mp hrd
            (min ε (s₀ - t)) (lt_min hε (sub_pos.mpr hts₀))
          have hus₀ : u < s₀ := by linarith [min_le_right ε (s₀ - t)]
          have huε' : u < t + ε := by linarith [min_le_left ε (s₀ - t)]
          exact ⟨u, mem_kappaN_of_le huT hs₀S hus₀.le, htu, huε'⟩
        rw [hrdS.sigma_eq, ← heq]
    · rcases (S.le_sigma t).lt_or_eq with hlt | heq
      · exact T.sigma_le_of_lt (T.kappaN_subset n (S.sigma_mem ht)) hlt
      · have hrdS : S.IsRightDense t := ⟨ht, heq.symm, s₀, hs₀S, hts₀⟩
        have hrd : T.IsRightDense t := by
          rw [T.isRightDense_iff htT]
          intro ε hε
          obtain ⟨u, huS, htu, huε⟩ := (S.isRightDense_iff ht).mp hrdS ε hε
          exact ⟨u, T.kappaN_subset n huS, htu, huε⟩
        rw [hrd.sigma_eq, ← heq]
  · rw [S.sigma_eq_self_of_not_exists hexS]
    rcases (T.le_sigma t).lt_or_eq with hlt | heq
    · exact absurd ⟨T.σ t, hσ, hlt⟩ hexS
    · exact heq

/-- If `t < u` with `t, u ∈ T^{κ^n}`, then `σ` of `T^{κ^n}` agrees with `T.σ` at `t`. -/
theorem sigma_kappaScale_eq_of_lt {n : ℕ} (hne : (kappaN T n).Nonempty) {t u : ℝ}
    (ht : t ∈ kappaN T n) (hu : u ∈ kappaN T n) (htu : t < u) :
    (T.kappaScale n hne).σ t = T.σ t := by
  have hσ : T.σ t ∈ kappaN T n :=
    mem_kappaN_of_le (T.sigma_mem (T.kappaN_subset n ht)) hu
      (T.sigma_le_of_lt (T.kappaN_subset n hu) htu)
  exact sigma_kappaScale_eq hne ht hσ

/-- `HasDeltaDerivAt` on `T^{κ^n}` agrees with `HasDeltaDerivAt` on `T` when `T.σ t ∈ T^{κ^n}`. -/
theorem hasDeltaDerivAt_kappaScale_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hne : (kappaN T n).Nonempty) {f : ℝ → E} {f' : E} {t : ℝ}
    (ht : t ∈ kappaN T n) (hσ : T.σ t ∈ kappaN T n) :
    (T.kappaScale n hne).HasDeltaDerivAt f f' t ↔ T.HasDeltaDerivAt f f' t := by
  unfold HasDeltaDerivAt
  rw [nhdsWithin_kappaScale hne ht, sigma_kappaScale_eq hne ht hσ]

/-- `deltaDeriv` on `T^{κ^n}` agrees with `T.deltaDeriv` whenever `T.σ t ∈ T^{κ^n}`. -/
theorem deltaDeriv_kappaScale_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hne : (kappaN T n).Nonempty) (f : ℝ → E) {t : ℝ}
    (ht : t ∈ kappaN T n) (hσ : T.σ t ∈ kappaN T n) :
    (T.kappaScale n hne).deltaDeriv f t = T.deltaDeriv f t := by
  have hpred : (fun f' ↦ (T.kappaScale n hne).HasDeltaDerivAt f f' t) =
      (fun f' ↦ T.HasDeltaDerivAt f f' t) :=
    funext fun _ ↦ propext (hasDeltaDerivAt_kappaScale_iff hne ht hσ)
  exact congrArg
    (fun P : E → Prop ↦ open scoped Classical in if h : ∃ f', P f' then h.choose else 0) hpred

/-- Rd-continuity transfers to the first truncation if the forward jump stays in it
at all points of its kappa set. -/
theorem IsRdContinuous.kappaScale {α : Type*} [TopologicalSpace α] {f : ℝ → α}
    (hf : T.IsRdContinuous f) (hκ : (kappaN T 1).Nonempty)
    (hσ : ∀ t ∈ kappaN T 2, T.σ t ∈ T.kappa) :
    (T.kappaScale 1 hκ).IsRdContinuous f := by
  let S := T.kappaScale 1 hκ
  have hsub : (S : Set ℝ) ⊆ T := T.kappaN_subset 1
  constructor
  · intro t ht hsigma
    by_cases htk : t ∈ S.kappa
    · have ht2 : t ∈ kappaN T 2 := by simpa [S] using htk
      have heq : S.σ t = T.σ t :=
        sigma_kappaScale_eq hκ ht (T.kappaN_one ▸ hσ t ht2)
      exact (hf.continuousWithinAt_of_sigma_eq t (hsub ht) (heq ▸ hsigma)).mono hsub
    · rw [S.mem_kappa_iff] at htk
      push Not at htk
      obtain ⟨hmax, hnot_ld⟩ := htk ht
      have hnot_rd : ¬S.IsRightDense t := fun hrd ↦ by
        obtain ⟨s, hs, hts⟩ := hrd.exists_gt
        exact not_lt_of_ge (hmax.2 hs) hts
      have hev : ∀ᶠ s in 𝓝[(S : Set ℝ)] t, s = t := by
        filter_upwards [S.eventually_le_of_not_isRightDense ht hnot_rd,
          S.eventually_ge_of_not_isLeftDense ht hnot_ld] with s hle hge
        exact le_antisymm hle hge
      exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by rw [hs])
  · intro t hld
    have hldT : T.IsLeftDense t := (T.isLeftDense_iff (hsub hld.mem)).mpr fun ε hε ↦ by
      obtain ⟨s, hs, hεs, hst⟩ := (S.isLeftDense_iff hld.mem).mp hld ε hε
      exact ⟨s, hsub hs, hεs, hst⟩
    obtain ⟨l, hl⟩ := hf.exists_left_limit t hldT
    exact ⟨l, hl.mono_left (nhdsWithin_mono _ (inter_subset_inter_left _ hsub))⟩

/-- Rd-continuity on the first truncation extends to the original time scale. -/
theorem isRdContinuous_of_kappaScale {α : Type*} [TopologicalSpace α] {f : ℝ → α}
    (hf : ∀ h : (kappaN T 1).Nonempty, (T.kappaScale 1 h).IsRdContinuous f) :
    T.IsRdContinuous f where
  continuousWithinAt_of_sigma_eq x hx hσ := by
    by_cases hk : x ∈ T.kappa
    · have hne : (kappaN T 1).Nonempty := ⟨x, by simpa using hk⟩
      have hxS : x ∈ (T.kappaScale 1 hne : Set ℝ) := by simpa using hk
      have hsS : T.σ x ∈ kappaN T 1 := by simpa [hσ] using hxS
      have hσS : (T.kappaScale 1 hne).σ x = x := by
        rw [sigma_kappaScale_eq hne hxS hsS, hσ]
      have hc := (hf hne).continuousWithinAt_of_sigma_eq x hxS hσS
      rw [ContinuousWithinAt, nhdsWithin_kappaScale hne hxS] at hc
      exact hc
    · have hm : IsGreatest (T : Set ℝ) x ∧ ¬T.IsLeftDense x := by
        by_contra h
        exact hk ⟨hx, h⟩
      have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] x, s = x := by
        filter_upwards [T.eventually_ge_of_not_isLeftDense hx hm.2, self_mem_nhdsWithin]
          with s hs hst
        exact le_antisymm (hm.1.2 hst) hs
      exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by rw [hs])
  exists_left_limit x hld := by
    have hk : x ∈ T.kappa := T.mem_kappa_of_isLeftDense hld
    have hne : (kappaN T 1).Nonempty := ⟨x, by simpa using hk⟩
    let S := T.kappaScale 1 hne
    have hxS : x ∈ (S : Set ℝ) := by simpa [S] using hk
    have hset : (S : Set ℝ) ∩ Iio x = (T : Set ℝ) ∩ Iio x := by
      ext y
      constructor
      · rintro ⟨hy, hyx⟩
        exact ⟨T.kappaN_subset 1 hy, hyx⟩
      · rintro ⟨hy, hyx⟩
        exact ⟨by simpa [S] using T.mem_kappa_of_lt hy hld.mem hyx, hyx⟩
    have hldS : S.IsLeftDense x := by
      apply (S.isLeftDense_iff_nhdsWithin_Iio_neBot hxS).mpr
      rw [hset]
      exact (T.isLeftDense_iff_nhdsWithin_Iio_neBot hld.mem).mp hld
    obtain ⟨l, hl⟩ := (hf hne).exists_left_limit x hldS
    exact ⟨l, hset ▸ hl⟩

/-- On any interval `[a, b)` with `b ∈ T^{κ^n}`, the `Δ`-measure of `T^{κ^n}` agrees with
that of `T`. -/
theorem deltaMeasure_restrict_Ico_kappaScale {n : ℕ} (hne : (kappaN T n).Nonempty)
    {a b : ℝ} (hb : b ∈ kappaN T n) :
    (T.kappaScale n hne).deltaMeasure.restrict (Ico a b) = T.deltaMeasure.restrict (Ico a b) := by
  set S := T.kappaScale n hne
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have hsIco : MeasurableSet (s ∩ Ico a b) := hs.inter measurableSet_Ico
  rw [deltaMeasure, deltaMeasure, FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
    Measure.restrict_apply hsIco, Measure.restrict_apply hsIco,
    Measure.sum_apply _ hsIco, Measure.sum_apply _ hsIco]
  have hvol : s ∩ Ico a b ∩ (S : Set ℝ) = s ∩ Ico a b ∩ (T : Set ℝ) := by
    ext x
    simp only [mem_inter_iff, mem_Ico, S, coe_kappaScale]
    exact ⟨fun ⟨h1, hx⟩ ↦ ⟨h1, T.kappaN_subset n hx⟩,
      fun ⟨⟨hxs, hax, hxb⟩, hxT⟩ ↦ ⟨⟨hxs, hax, hxb⟩, mem_kappaN_of_le hxT hb hxb.le⟩⟩
  rw [hvol]
  congr 1
  -- Compare the atomic sums on `s ∩ Ico a b`.
  refine tsum_eq_tsum_of_ne_zero_bij
    (i := fun (u : Function.support fun t : T.rightScatteredSet ↦
        (ENNReal.ofReal (T.μ t) • Measure.dirac (t : ℝ)) (s ∩ Ico a b)) ↦
      ⟨(u.1 : ℝ), by
        have hmem : (u.1 : ℝ) ∈ s ∩ Ico a b := by
          by_contra hnot
          apply u.2
          simp [Measure.dirac_apply' _ hsIco, hnot]
        have huS : (u.1 : ℝ) ∈ kappaN T n := mem_kappaN_of_le u.1.2.mem hb hmem.2.2.le
        have hσeq := sigma_kappaScale_eq_of_lt hne huS hb hmem.2.2
        exact ⟨huS, hσeq.symm ▸ u.1.2.lt_sigma⟩⟩)
    ?_ ?_ ?_
  · intro u₁ u₂ h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : S.rightScatteredSet ↦ (z : ℝ)) h
  · intro v hv
    have hmem : (v : ℝ) ∈ s ∩ Ico a b := by
      by_contra hnot
      apply hv
      simp [Measure.dirac_apply' _ hsIco, hnot]
    have hσeq := sigma_kappaScale_eq_of_lt hne v.2.mem hb hmem.2.2
    have hvRS : T.IsRightScattered (v : ℝ) := ⟨T.kappaN_subset n v.2.mem, hσeq ▸ v.2.lt_sigma⟩
    have hμeq : S.μ (v : ℝ) = T.μ (v : ℝ) := by unfold TimeScale.μ; rw [hσeq]
    refine ⟨⟨⟨v, hvRS⟩, ?_⟩, Subtype.ext rfl⟩
    change (ENNReal.ofReal (T.μ v) • Measure.dirac (v : ℝ)) (s ∩ Ico a b) ≠ 0
    rw [← hμeq]
    exact hv
  · intro u
    have hmem : (u.1 : ℝ) ∈ s ∩ Ico a b := by
      by_contra hnot
      apply u.2
      simp [Measure.dirac_apply' _ hsIco, hnot]
    have huS : (u.1 : ℝ) ∈ kappaN T n := mem_kappaN_of_le u.1.2.mem hb hmem.2.2.le
    have hσeq := sigma_kappaScale_eq_of_lt hne huS hb hmem.2.2
    have hμeq : S.μ (u.1 : ℝ) = T.μ (u.1 : ℝ) := by unfold TimeScale.μ; rw [hσeq]
    change (ENNReal.ofReal (S.μ (u.1 : ℝ)) • Measure.dirac (u.1 : ℝ)) (s ∩ Ico a b) =
      (ENNReal.ofReal (T.μ (u.1 : ℝ)) • Measure.dirac (u.1 : ℝ)) (s ∩ Ico a b)
    rw [hμeq]

/-- For endpoints `a, b ∈ T^{κ^n}`, the `Δ`-integral on `T^{κ^n}` equals the `Δ`-integral on `T`. -/
theorem deltaIntegral_kappaScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hne : (kappaN T n).Nonempty) (f : ℝ → E) {a b : ℝ}
    (ha : a ∈ kappaN T n) (hb : b ∈ kappaN T n) :
    (T.kappaScale n hne).deltaIntegral f a b = T.deltaIntegral f a b := by
  unfold deltaIntegral
  split_ifs
  · rw [deltaMeasure_restrict_Ico_kappaScale hne hb]
  · rw [deltaMeasure_restrict_Ico_kappaScale hne ha]

variable (T)

/-- The `Δ`-derivative taken on the `n`-th truncated time scale `T^{κ^n}`
(returns `0` if `T^{κ^n}` is empty). -/
noncomputable def deltaDerivOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : ℝ → E) : ℝ → E :=
  open scoped Classical in
  if h : (kappaN T n).Nonempty then (T.kappaScale n h).deltaDeriv f else 0

/-- Forward-jump composition `f ∘ σ` taken on the `n`-th truncated time scale `T^{κ^n}`
(returns `f` if `T^{κ^n}` is empty). -/
noncomputable def sigmaCompOn {α : Type*} (n : ℕ) (f : ℝ → α) : ℝ → α :=
  open scoped Classical in
  if h : (kappaN T n).Nonempty then (T.kappaScale n h).sigmaComp f else f

/-- The `n`-th iterated delta derivative `f^{Δ^n}` (Bohner & Peterson, Definition 1.27),
where the `(k + 1)`-st derivative is taken with respect to the time scale `T^{κ^k}`. -/
noncomputable def iterDeltaDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℕ → (ℝ → E) → (ℝ → E)
  | 0, f => f
  | n + 1, f => T.deltaDerivOn n (iterDeltaDeriv n f)

/-- `f` is `n` times `Δ`-differentiable on `T` (Bohner & Peterson, Definition 1.27):
for each `k < n` (whenever `T^{κ^k}` is nonempty), `f^{Δ^k}` is `Δ`-differentiable on
`T^{κ^k}` at every point of `T^{κ^{k+1}}`. -/
def IsDeltaDiffN {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : ℝ → E) : Prop :=
  ∀ k < n, ∀ (h : (kappaN T k).Nonempty), ∀ t ∈ kappaN T (k + 1),
    (T.kappaScale k h).DeltaDifferentiableAt (iterDeltaDeriv T k f) t

/-- Delta differentiability with an rd-continuous derivative at each point of `T^κ`. -/
def IsCrdDelta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) : Prop :=
  T.DeltaDifferentiableOn f T.kappa ∧
    ∀ t ∈ T.kappa, T.IsRdContinuousAt (T.deltaDeriv f) t

/-- Two levels of delta differentiability with rd-continuous derivatives. -/
def IsCrdDelta2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) : Prop :=
  T.IsCrdDelta f ∧ ∀ h : (kappaN T 1).Nonempty,
    (T.kappaScale 1 h).IsCrdDelta (T.deltaDeriv f)

/-- The generalized Taylor polynomial `g_k(t, s)` (Bohner & Peterson, (1.7)). -/
noncomputable def gPoly : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, t, s => T.deltaIntegral (fun τ ↦ gPoly k (T.σ τ) s) s t

/-- The generalized Taylor polynomial `h_k(t, s)` (Bohner & Peterson, (1.9)). -/
noncomputable def hPoly : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, t, s => T.deltaIntegral (fun τ ↦ hPoly k τ s) s t

@[simp]
theorem iterDeltaDeriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : iterDeltaDeriv T 0 f = f :=
  rfl

theorem iterDeltaDeriv_succ_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : ℝ → E) :
    iterDeltaDeriv T (n + 1) f = T.deltaDerivOn n (iterDeltaDeriv T n f) :=
  rfl

@[simp]
theorem deltaDerivOn_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : T.deltaDerivOn 0 f = T.deltaDeriv f := by
  have hne : (kappaN T 0).Nonempty := T.nonempty
  simp only [deltaDerivOn, hne, ↓reduceDIte, kappaScale_zero]

@[simp]
theorem sigmaCompOn_zero {α : Type*} (f : ℝ → α) :
    T.sigmaCompOn 0 f = T.sigmaComp f := by
  have hne : (kappaN T 0).Nonempty := T.nonempty
  simp only [sigmaCompOn, hne, ↓reduceDIte, kappaScale_zero]

@[simp]
theorem iterDeltaDeriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : iterDeltaDeriv T 1 f = T.deltaDeriv f := by
  simp [iterDeltaDeriv]

variable {T}

theorem IsCrdDelta.continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : T.IsCrdDelta f) : ContinuousOn f (T : Set ℝ) :=
  T.continuousOn_of_hasDeltaDerivAt fun t ht ↦ (hf.1 t ht).hasDeltaDerivAt

theorem IsCrdDelta.isRdContinuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : T.IsCrdDelta f) : T.IsRdContinuous f :=
  .of_continuousOn hf.continuousOn

/-- The chosen delta derivative is rd-continuous on the original time scale as well. -/
theorem IsCrdDelta.isRdContinuous_deltaDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : T.IsCrdDelta f) :
    T.IsRdContinuous (T.deltaDeriv f) := by
  apply isRdContinuous_iff_forall_isRdContinuousAt.mpr
  intro t ht
  by_cases hk : t ∈ T.kappa
  · exact hf.2 t hk
  · have hm : IsGreatest (T : Set ℝ) t ∧ ¬T.IsLeftDense t := by
      by_contra h
      exact hk ⟨ht, h⟩
    have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, s = t := by
      filter_upwards [T.eventually_ge_of_not_isLeftDense ht hm.2, self_mem_nhdsWithin]
        with s hs hst
      exact le_antisymm (hm.1.2 hst) hs
    exact ⟨fun _ ↦ tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by rw [hs]),
      fun hld ↦ (hm.2 hld).elim⟩

/-- Equality on `T^κ` preserves rd-continuity at points of `T^κ`. -/
theorem IsRdContinuousAt.congr_kappa {α : Type*} [TopologicalSpace α]
    {f g : ℝ → α} {t : ℝ} (hf : T.IsRdContinuousAt f t) (ht : t ∈ T.kappa)
    (heq : ∀ s ∈ T.kappa, f s = g s) : T.IsRdContinuousAt g t := by
  have hne : (kappaN T 1).Nonempty := ⟨t, T.kappaN_one ▸ ht⟩
  have hmem : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, s ∈ T.kappa := by
    rw [← T.nhdsWithin_kappaScale hne (T.kappaN_one ▸ ht)]
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact T.kappaN_one ▸ hs
  exact hf.congr_of_eventuallyEq (hmem.mono fun s hs ↦ heq s hs) (heq t ht)

theorem IsCrdDelta.exists_isRdContinuous_eqOn_Ico {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : T.IsCrdDelta f) {a t : ℝ}
    (_ha : a ∈ T) (_ht : t ∈ T) (_hat : a ≤ t) :
    ∃ g' : ℝ → E, T.IsRdContinuous g' ∧
      Set.EqOn g' (T.deltaDeriv f) ((T : Set ℝ) ∩ Ico a t) :=
  ⟨T.deltaDeriv f, hf.isRdContinuous_deltaDeriv, fun _ _ ↦ rfl⟩

theorem IsCrdDelta2.continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : T.IsCrdDelta2 f) : ContinuousOn f (T : Set ℝ) :=
  hf.1.continuousOn

theorem IsCrdDelta2.isRdContinuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : T.IsCrdDelta2 f) : T.IsRdContinuous f :=
  hf.1.isRdContinuous

theorem isCrdDelta_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : TimeScale) (c : E) :
    T.IsCrdDelta (fun _ ↦ c) := by
  refine ⟨fun t _ ↦ (T.hasDeltaDerivAt_const c t).deltaDifferentiableAt, fun t ht ↦ ?_⟩
  apply (isRdContinuousAt_const T (0 : E) t).congr_kappa ht
  intro s hs
  exact ((T.hasDeltaDerivAt_const c s).deltaDeriv_eq hs).symm

theorem IsCrdDelta.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : T.IsCrdDelta f) (heq : ∀ t ∈ T, f t = g t) :
    T.IsCrdDelta g := by
  have hd : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (T.deltaDeriv f t) t :=
    fun t ht ↦ (hf.1 t ht).hasDeltaDerivAt.congr ht.1 heq
  refine ⟨fun t ht ↦ (hd t ht).deltaDifferentiableAt, fun t ht ↦ ?_⟩
  apply (hf.2 t ht).congr_kappa ht
  intro s hs
  exact (hd s hs).deltaDeriv_eq hs |>.symm

theorem IsCrdDelta.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : T.IsCrdDelta f) (hg : T.IsCrdDelta g) :
    T.IsCrdDelta (fun t ↦ f t + g t) := by
  have hd : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (fun t ↦ f t + g t)
      (T.deltaDeriv f t + T.deltaDeriv g t) t :=
    fun t ht ↦ (hf.1 t ht).hasDeltaDerivAt.add (hg.1 t ht).hasDeltaDerivAt
  refine ⟨fun t ht ↦ (hd t ht).deltaDifferentiableAt, fun t ht ↦ ?_⟩
  apply ((hf.2 t ht).add (hg.2 t ht)).congr_kappa ht
  intro s hs
  exact ((hd s hs).deltaDeriv_eq hs).symm

theorem IsCrdDelta.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : T.IsCrdDelta f) : T.IsCrdDelta (fun t ↦ -f t) := by
  have hd : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (fun t ↦ -f t) (-T.deltaDeriv f t) t :=
    fun t ht ↦ (hf.1 t ht).hasDeltaDerivAt.neg
  refine ⟨fun t ht ↦ (hd t ht).deltaDifferentiableAt, fun t ht ↦ ?_⟩
  apply (hf.2 t ht).neg.congr_kappa ht
  intro s hs
  exact ((hd s hs).deltaDeriv_eq hs).symm

theorem IsCrdDelta.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : T.IsCrdDelta f) (hg : T.IsCrdDelta g) :
    T.IsCrdDelta (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsCrdDelta.const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : T.IsCrdDelta f) (c : ℝ) : T.IsCrdDelta (fun t ↦ c • f t) := by
  have hd : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (fun t ↦ c • f t) (c • T.deltaDeriv f t) t :=
    fun t ht ↦ (hf.1 t ht).hasDeltaDerivAt.const_smul c
  refine ⟨fun t ht ↦ (hd t ht).deltaDifferentiableAt, fun t ht ↦ ?_⟩
  apply ((hf.2 t ht).const_smul c).congr_kappa ht
  intro s hs
  exact ((hd s hs).deltaDeriv_eq hs).symm

/-- Products of continuously delta-differentiable functions are continuously
delta-differentiable on the original time scale. -/
theorem IsCrdDelta.mul {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
    {f g : ℝ → 𝕂} (hf : T.IsCrdDelta f) (hg : T.IsCrdDelta g) :
    T.IsCrdDelta (fun t ↦ f t * g t) := by
  have hd : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (fun t ↦ f t * g t)
      (T.deltaDeriv f t * g t + f (T.σ t) * T.deltaDeriv g t) t :=
    fun t ht ↦ (hf.1 t ht).hasDeltaDerivAt.mul (hg.1 t ht).hasDeltaDerivAt ht.1
  refine ⟨fun t ht ↦ (hd t ht).deltaDifferentiableAt, fun t ht ↦ ?_⟩
  have hσf : T.IsRdContinuous (fun s ↦ f (T.σ s)) := hf.isRdContinuous.sigmaComp
  apply (((hf.2 t ht).mul (hg.isRdContinuous.isRdContinuousAt ht.1)).add
    ((hσf.isRdContinuousAt ht.1).mul (hg.2 t ht))).congr_kappa ht
  intro s hs
  exact ((hd s hs).deltaDeriv_eq hs).symm

/-- Transfer to the first truncation when its forward jump agrees on its derivative domain. -/
theorem IsCrdDelta.kappaScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : T.IsCrdDelta f) (hκ : (kappaN T 1).Nonempty)
    (hσ : ∀ t ∈ kappaN T 2, T.σ t ∈ T.kappa) :
    (T.kappaScale 1 hκ).IsCrdDelta f := by
  let S := T.kappaScale 1 hκ
  have hdiff : ∀ t ∈ S.kappa, S.HasDeltaDerivAt f (T.deltaDeriv f t) t := by
    intro t ht
    have ht2 : t ∈ kappaN T 2 := by simpa [S] using ht
    have ht1 : t ∈ kappaN T 1 := T.kappaN_succ_subset 1 ht2
    have htκ : t ∈ T.kappa := T.kappaN_one ▸ ht1
    exact (T.hasDeltaDerivAt_kappaScale_iff hκ ht1 (T.kappaN_one ▸ hσ t ht2)).mpr
      (hf.1 t htκ).hasDeltaDerivAt
  refine ⟨fun t ht ↦ (hdiff t ht).deltaDifferentiableAt, fun t ht ↦ ?_⟩
  have hrd : S.IsRdContinuous (T.deltaDeriv f) :=
    hf.isRdContinuous_deltaDeriv.kappaScale hκ hσ
  apply (hrd.isRdContinuousAt (S.kappa_subset ht)).congr_kappa ht
  intro s hs
  exact ((hdiff s hs).deltaDeriv_eq hs).symm

theorem IsCrdDelta2.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : T.IsCrdDelta2 f) (heq : ∀ t ∈ T, f t = g t) :
    T.IsCrdDelta2 g := by
  refine ⟨hf.1.congr heq, fun h ↦ (hf.2 h).congr ?_⟩
  intro t ht
  have htκ : t ∈ T.kappa := T.kappaN_one ▸ ht
  exact ((hf.1.1 t htκ).hasDeltaDerivAt.congr htκ.1 heq).deltaDeriv_eq htκ |>.symm

theorem IsCrdDelta2.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : T.IsCrdDelta2 f) (hg : T.IsCrdDelta2 g) :
    T.IsCrdDelta2 (fun t ↦ f t + g t) := by
  refine ⟨hf.1.add hg.1, fun h ↦ ((hf.2 h).add (hg.2 h)).congr ?_⟩
  intro t ht
  have htκ : t ∈ T.kappa := T.kappaN_one ▸ ht
  exact (((hf.1.1 t htκ).hasDeltaDerivAt.add (hg.1.1 t htκ).hasDeltaDerivAt).deltaDeriv_eq
    htκ).symm

theorem IsCrdDelta2.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : T.IsCrdDelta2 f) : T.IsCrdDelta2 (fun t ↦ -f t) := by
  refine ⟨hf.1.neg, fun h ↦ (hf.2 h).neg.congr ?_⟩
  intro t ht
  have htκ : t ∈ T.kappa := T.kappaN_one ▸ ht
  exact ((hf.1.1 t htκ).hasDeltaDerivAt.neg.deltaDeriv_eq htκ).symm

theorem IsCrdDelta2.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : T.IsCrdDelta2 f) (hg : T.IsCrdDelta2 g) :
    T.IsCrdDelta2 (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsCrdDelta2.const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : T.IsCrdDelta2 f) (c : ℝ) :
    T.IsCrdDelta2 (fun t ↦ c • f t) := by
  refine ⟨hf.1.const_smul c, fun h ↦ ((hf.2 h).const_smul c).congr ?_⟩
  intro t ht
  have htκ : t ∈ T.kappa := T.kappaN_one ▸ ht
  exact (((hf.1.1 t htκ).hasDeltaDerivAt.const_smul c).deltaDeriv_eq htκ).symm

private theorem hasDeltaDerivAt_const_mul_algebra {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] {f : ℝ → A} {f' : A} {t : ℝ}
    (hf : T.HasDeltaDerivAt f f' t) (c : A) :
    T.HasDeltaDerivAt (fun s ↦ c * f s) (c * f') t := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    simpa only [zero_mul] using T.hasDeltaDerivAt_const (0 : A) t ε hε
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    filter_upwards [hf (ε / ‖c‖) (div_pos hε hcpos)] with s hfs
    have hid : (c * f (T.σ t) - c * f s) - (T.σ t - s) • (c * f') =
        c * ((f (T.σ t) - f s) - (T.σ t - s) • f') := by
      rw [mul_sub, mul_sub, Algebra.mul_smul_comm]
    rw [hid]
    calc ‖c * ((f (T.σ t) - f s) - (T.σ t - s) • f')‖
        ≤ ‖c‖ * ‖(f (T.σ t) - f s) - (T.σ t - s) • f'‖ := norm_mul_le _ _
      _ ≤ ‖c‖ * (ε / ‖c‖ * |T.σ t - s|) := by gcongr
      _ = ε * |T.σ t - s| := by field_simp

theorem IsCrdDelta.const_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f : ℝ → A} (hf : T.IsCrdDelta f) (c : A) :
    T.IsCrdDelta (fun t ↦ c * f t) := by
  have hd : ∀ t ∈ T.kappa,
      T.HasDeltaDerivAt (fun t ↦ c * f t) (c * T.deltaDeriv f t) t :=
    fun t ht ↦ hasDeltaDerivAt_const_mul_algebra (hf.1 t ht).hasDeltaDerivAt c
  refine ⟨fun t ht ↦ (hd t ht).deltaDifferentiableAt, fun t ht ↦ ?_⟩
  apply ((hf.2 t ht).const_mul c).congr_kappa ht
  intro s hs
  exact ((hd s hs).deltaDeriv_eq hs).symm

theorem IsCrdDelta2.const_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f : ℝ → A} (hf : T.IsCrdDelta2 f) (c : A) :
    T.IsCrdDelta2 (fun t ↦ c * f t) := by
  refine ⟨hf.1.const_mul c, fun h ↦ ((hf.2 h).const_mul c).congr ?_⟩
  intro t ht
  have htκ : t ∈ T.kappa := T.kappaN_one ▸ ht
  exact ((hasDeltaDerivAt_const_mul_algebra (hf.1.1 t htκ).hasDeltaDerivAt c).deltaDeriv_eq
    htκ).symm

theorem isCrdDelta2_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : TimeScale) (c : E) :
    T.IsCrdDelta2 (fun _ ↦ c) := by
  refine ⟨T.isCrdDelta_const c, fun h ↦ ?_⟩
  -- The chosen derivative is zero on the whole truncated scale.
  have heq : ∀ t ∈ (T.kappaScale 1 h : Set ℝ), T.deltaDeriv (fun _ ↦ c) t = 0 :=
    fun t ht ↦ (T.hasDeltaDerivAt_const c t).deltaDeriv_eq (T.kappaN_one ▸ ht)
  exact ((T.kappaScale 1 h).isCrdDelta_const (0 : E)).congr fun t ht ↦ (heq t ht).symm

theorem IsCrdDelta2.isDeltaDiffN_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : T.IsCrdDelta2 f) : T.IsDeltaDiffN 2 f := by
  intro k hk h t ht
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · have ht' : t ∈ T.kappa := by simpa using ht
    simpa only [kappaScale_zero, iterDeltaDeriv_zero] using hf.1.1 t ht'
  · have ht' : t ∈ (T.kappaScale 1 h).kappa := by simpa using ht
    simpa only [iterDeltaDeriv_one] using (hf.2 h).1 t ht'

variable (T)

theorem deltaDerivOn_eq_of_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (h : (kappaN T n).Nonempty) (f : ℝ → E) :
    T.deltaDerivOn n f = (T.kappaScale n h).deltaDeriv f := by
  simp only [deltaDerivOn, h, ↓reduceDIte]

theorem sigmaCompOn_eq_of_nonempty {α : Type*} {n : ℕ} (h : (kappaN T n).Nonempty) (f : ℝ → α) :
    T.sigmaCompOn n f = (T.kappaScale n h).sigmaComp f := by
  simp only [sigmaCompOn, h, ↓reduceDIte]

/-- On `kappa2 T`, the second iterated derivative `iterDeltaDeriv T 2 f` agrees with
`T.deltaDeriv (T.deltaDeriv f)`. -/
theorem iterDeltaDeriv_two_eq_of_mem_kappa2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {t : ℝ} (ht : t ∈ kappa2 T) :
    iterDeltaDeriv T 2 f t = T.deltaDeriv (T.deltaDeriv f) t := by
  have hne : (kappaN T 1).Nonempty := ⟨t, T.kappaN_one ▸ ht.1⟩
  rw [iterDeltaDeriv_succ_apply, deltaDerivOn_eq_of_nonempty T hne, iterDeltaDeriv_one]
  exact deltaDeriv_kappaScale_eq hne (T.deltaDeriv f) (T.kappaN_one ▸ ht.1) (T.kappaN_one ▸ ht.2)

variable {T}

theorem IsDeltaDiffN.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {f : ℝ → E} (h : T.IsDeltaDiffN n f) (hmn : m ≤ n) : T.IsDeltaDiffN m f :=
  fun k hk ↦ h k (lt_of_lt_of_le hk hmn)

/-- Key compatibility lemma: if `f` is `(m + 1)` times `Δ`-differentiable on `T`, then for every
`k ≤ m`, `f^{Δ^k}` has `T^{κ^m}`-`Δ`-derivative `f^{Δ^{k+1}}(t)` at every `t ∈ T^{κ^{m+1}}`. -/
theorem hasDeltaDerivAt_kappaScale_iterDeltaDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {m k : ℕ} {f : ℝ → E}
    (hf : T.IsDeltaDiffN (m + 1) f) (hm : (kappaN T m).Nonempty) (hkm : k ≤ m)
    {t : ℝ} (ht : t ∈ kappaN T (m + 1)) :
    (T.kappaScale m hm).HasDeltaDerivAt (iterDeltaDeriv T k f)
      (iterDeltaDeriv T (k + 1) f t) t := by
  set S := T.kappaScale m hm
  have htS : t ∈ S := T.kappaN_succ_subset m ht
  rcases hkm.eq_or_lt with rfl | hklt
  · rw [iterDeltaDeriv_succ_apply, deltaDerivOn_eq_of_nonempty T hm]
    exact (hf k (Nat.lt_succ_self k) hm t ht).hasDeltaDerivAt
  · have hk : (kappaN T k).Nonempty := hm.mono (T.kappaN_antitone hklt.le)
    have hk1 : (kappaN T (k + 1)).Nonempty := hm.mono (T.kappaN_antitone hklt)
    set Tk := T.kappaScale k hk
    set Tk1 := T.kappaScale (k + 1) hk1
    have hS_sub_Tk1 : (S : Set ℝ) ⊆ (Tk1 : Set ℝ) := T.kappaN_antitone hklt
    have hS_sub_Tk : (S : Set ℝ) ⊆ (Tk : Set ℝ) := T.kappaN_antitone hklt.le
    have hTk_deriv : ∀ u ∈ S,
        Tk.HasDeltaDerivAt (iterDeltaDeriv T k f) (iterDeltaDeriv T (k + 1) f u) u := by
      intro u huS
      rw [iterDeltaDeriv_succ_apply, deltaDerivOn_eq_of_nonempty T hk]
      exact (hf k (by omega) hk u (hS_sub_Tk1 huS)).hasDeltaDerivAt
    by_cases hσeq : S.σ t = Tk.σ t
    · have hnhds : 𝓝[(S : Set ℝ)] t = 𝓝[(Tk : Set ℝ)] t := by
        rw [nhdsWithin_kappaScale hm htS, nhdsWithin_kappaScale hk (hS_sub_Tk htS)]
      have hbase := hTk_deriv t htS
      unfold HasDeltaDerivAt at hbase ⊢
      rwa [hnhds, hσeq]
    · -- `t` must be the greatest element of `S` (otherwise `Tk.σ t ∈ S` so `S.σ t = Tk.σ t`).
      have hmaxS : IsGreatest (S : Set ℝ) t := by
        refine ⟨htS, fun u huS ↦ ?_⟩
        by_contra hlt
        have htu : t < u := lt_of_not_ge hlt
        have hσS : S.σ t = T.σ t := sigma_kappaScale_eq_of_lt hm htS huS htu
        have hσTk : Tk.σ t = T.σ t :=
          sigma_kappaScale_eq_of_lt hk (hS_sub_Tk htS) (hS_sub_Tk huS) htu
        exact hσeq (hσS.trans hσTk.symm)
      -- `f^{Δ^{k+1}}` is continuous on `Tk1`, hence rd-continuous on `S`.
      have hg'cont : ContinuousOn (iterDeltaDeriv T (k + 1) f) (Tk1 : Set ℝ) :=
        Tk1.continuousOn_of_hasDeltaDerivAt (f' := iterDeltaDeriv T (k + 2) f) fun u huκ ↦ by
          rw [kappaScale_kappa] at huκ
          rw [show iterDeltaDeriv T (k + 2) f = T.deltaDerivOn (k + 1) (iterDeltaDeriv T (k + 1) f)
            from rfl, deltaDerivOn_eq_of_nonempty T hk1]
          exact (hf (k + 1) (by omega) hk1 u huκ).hasDeltaDerivAt
      have hg'rd : S.IsRdContinuous (iterDeltaDeriv T (k + 1) f) :=
        IsRdContinuous.of_continuousOn (hg'cont.mono hS_sub_Tk1)
      -- `f^{Δ^k}` is continuous on `S`.
      have hgcont : ContinuousOn (iterDeltaDeriv T k f) (S : Set ℝ) := fun u huS ↦
        ((hTk_deriv u huS).continuousWithinAt (hS_sub_Tk huS)).mono hS_sub_Tk
      -- Compare `f^{Δ^k}` with `G u = f^{Δ^k}(t) + ∫_t^u f^{Δ^{k+1}} Δ_S` on `S`.
      let G : ℝ → E := fun u ↦
        iterDeltaDeriv T k f t + S.deltaIntegral (iterDeltaDeriv T (k + 1) f) t u
      have hGderiv : ∀ u ∈ S, S.HasDeltaDerivAt G (iterDeltaDeriv T (k + 1) f u) u := fun u huS ↦ by
        simpa only [zero_add] using
          (S.hasDeltaDerivAt_const (iterDeltaDeriv T k f t) u).add
            (S.hasDeltaDerivAt_deltaIntegral hg'rd htS huS)
      have heq : ∀ u ∈ S, iterDeltaDeriv T k f u = G u := by
        intro u huS
        have hut : u ≤ t := hmaxS.2 huS
        have hmvi := S.norm_sub_le_of_hasDeltaDerivAt (f := fun r ↦ iterDeltaDeriv T k f r - G r)
          (M := 0) huS htS hut (fun r hrS _ hrt ↦ ?_) (fun _ ↦ (hgcont t htS).sub
            ((hGderiv t htS).continuousWithinAt htS))
        · rw [zero_mul] at hmvi
          have hsub0 : (iterDeltaDeriv T k f t - G t) - (iterDeltaDeriv T k f u - G u) = 0 :=
            norm_eq_zero.mp (le_antisymm hmvi (norm_nonneg _))
          have hGt : G t = iterDeltaDeriv T k f t := by simp [G]
          rw [hGt, sub_self, zero_sub, neg_eq_zero, sub_eq_zero] at hsub0
          exact hsub0
        · have hσS : S.σ r = T.σ r := sigma_kappaScale_eq_of_lt hm hrS htS hrt
          have hσTk : Tk.σ r = T.σ r :=
            sigma_kappaScale_eq_of_lt hk (hS_sub_Tk hrS) (hS_sub_Tk htS) hrt
          have hnhds : 𝓝[(S : Set ℝ)] r = 𝓝[(Tk : Set ℝ)] r := by
            rw [nhdsWithin_kappaScale hm hrS, nhdsWithin_kappaScale hk (hS_sub_Tk hrS)]
          have hgr : S.HasDeltaDerivAt (iterDeltaDeriv T k f) (iterDeltaDeriv T (k + 1) f r) r := by
            have hbase := hTk_deriv r hrS
            unfold HasDeltaDerivAt at hbase ⊢
            rwa [hnhds, hσS, ← hσTk]
          exact ⟨0, by simpa only [sub_self] using hgr.sub (hGderiv r hrS), by simp⟩
      exact (hGderiv t htS).congr htS fun u huS ↦ (heq u huS).symm

variable (T)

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
  simp only [gPoly_zero_apply, iterDeltaDeriv_zero, iterDeltaDeriv_one, one_mul] at *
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
  simp only [hPoly_zero_apply, iterDeltaDeriv_zero, iterDeltaDeriv_one, one_mul] at *
  rw [hI]
  ring

/-! ### Helper lemmas for sums, continuity, and `kappaN` -/

/-- Linearity of `HasDeltaDerivAt` over finite sums. -/
theorem HasDeltaDerivAt.sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : TimeScale} {s : Finset ι} {f : ι → ℝ → E} {f' : ι → E} {t : ℝ}
    (h : ∀ i ∈ s, S.HasDeltaDerivAt (f i) (f' i) t) :
    S.HasDeltaDerivAt (fun u ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using S.hasDeltaDerivAt_const (0 : E) t
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- Every left-dense point of `T` belongs to `T^{κ^n}` for all `n`. -/
theorem mem_kappaN_of_isLeftDense {n : ℕ} {t : ℝ} (hld : T.IsLeftDense t) :
    t ∈ kappaN T n := by
  induction n with
  | zero => exact hld.mem
  | succ n ih =>
    rw [kappaN_succ]
    refine ⟨ih, fun ⟨_, hncl⟩ ↦ hncl ?_⟩
    have hclT : t ∈ closure ((T : Set ℝ) ∩ Iio t) :=
      mem_closure_iff_nhdsWithin_neBot.mpr
        ((T.isLeftDense_iff_nhdsWithin_Iio_neBot hld.mem).mp hld)
    have hsub : (T : Set ℝ) ∩ Iio t ⊆ kappaN T n ∩ Iio t :=
      fun x hx ↦ ⟨mem_kappaN_of_le hx.1 ih hx.2.le, hx.2⟩
    exact closure_mono hsub hclT

/-- A function agreeing with an rd-continuous function on `T^{κ^n}` is rd-continuous on `T`
(every removed point of `T \ T^{κ^n}` is isolated in `T`). -/
theorem isRdContinuous_of_eqOn_kappaN {α : Type*} [TopologicalSpace α] {n : ℕ}
    {f g : ℝ → α} (hg : T.IsRdContinuous g) (heq : ∀ t ∈ kappaN T n, f t = g t) :
    T.IsRdContinuous f where
  continuousWithinAt_of_sigma_eq t ht hσ := by
    by_cases htn : t ∈ kappaN T n
    · have hne : (kappaN T n).Nonempty := ⟨t, htn⟩
      have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, s ∈ kappaN T n := by
        rw [← nhdsWithin_kappaScale hne htn]
        exact self_mem_nhdsWithin
      exact (hg.continuousWithinAt_of_sigma_eq t ht hσ).congr_of_eventuallyEq
        (hev.mono fun s hs ↦ heq s hs) (heq t htn)
    · have hnld : ¬T.IsLeftDense t := fun hld ↦ htn (mem_kappaN_of_isLeftDense hld)
      have hnrd : ¬T.IsRightDense t := by
        intro hrd
        have hsub : (T : Set ℝ) ∩ Ioi t ⊆ (T : Set ℝ) \ kappaN T n := fun s ⟨hsT, hts⟩ ↦
          ⟨hsT, fun hsn ↦ htn (mem_kappaN_of_le ht hsn hts.le)⟩
        have hfin : ((T : Set ℝ) ∩ Ioi t).Finite := (T.finite_diff_kappaN n).subset hsub
        have hcl : IsClosed ((T : Set ℝ) ∩ Ioi t) := hfin.isClosed
        have hmem : t ∈ closure ((T : Set ℝ) ∩ Ioi t) :=
          mem_closure_iff_nhdsWithin_neBot.mpr
            ((T.isRightDense_iff_nhdsWithin_Ioi_neBot ht).mp hrd)
        rw [hcl.closure_eq] at hmem
        exact lt_irrefl t hmem.2
      have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, s = t := by
        filter_upwards [T.eventually_le_of_not_isRightDense ht hnrd,
          T.eventually_ge_of_not_isLeftDense ht hnld] with s h1 h2
        exact le_antisymm h1 h2
      exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by rw [hs])
  exists_left_limit t hld := by
    obtain ⟨l, hl⟩ := hg.exists_left_limit t hld
    have htn : t ∈ kappaN T n := mem_kappaN_of_isLeftDense hld
    refine ⟨l, hl.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s ⟨hsT, hst⟩
    exact (heq s (mem_kappaN_of_le hsT htn hst.le)).symm

/-- `h_k(·, s)` is continuous on `T` for every `k` and `s ∈ T`. -/
theorem continuousOn_hPoly (k : ℕ) {s : ℝ} (hs : s ∈ T) :
    ContinuousOn (fun τ ↦ hPoly T k τ s) (T : Set ℝ) := by
  cases k with
  | zero => exact continuousOn_const
  | succ k => exact fun t ht ↦ (hasDeltaDerivAt_hPoly k hs ht).continuousWithinAt ht

/-- `g_k(·, s)` is continuous on `T` for every `k` and `s ∈ T`. -/
theorem continuousOn_gPoly (k : ℕ) {s : ℝ} (hs : s ∈ T) :
    ContinuousOn (fun τ ↦ gPoly T k τ s) (T : Set ℝ) := by
  cases k with
  | zero => exact continuousOn_const
  | succ k => exact fun t ht ↦ (hasDeltaDerivAt_gPoly k hs ht).continuousWithinAt ht

/-! ### Theorem 1.32: The `n`-th Order Leibniz Formula -/

/-- Operator alphabet `{σ, Δ}` for the higher-order Leibniz formula (Theorem 1.32). -/
inductive Op where
  | sigma
  | delta
  deriving DecidableEq

variable (T)

/-- Apply a word `Λ : List Op` of jump/derivative operators to `f`. The head of `Λ` is applied
outermost on the truncated time scale `T^{κ^{Λ.length}}`, matching Definition 1.27. -/
noncomputable def applyOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List Op → (ℝ → E) → (ℝ → E)
  | [], f => f
  | .sigma :: Λ, f => T.sigmaCompOn Λ.length (applyOp Λ f)
  | .delta :: Λ, f => T.deltaDerivOn Λ.length (applyOp Λ f)

@[simp]
theorem applyOp_nil {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    applyOp T [] f = f :=
  rfl

@[simp]
theorem applyOp_cons_sigma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : List Op) (f : ℝ → E) :
    applyOp T (Op.sigma :: Λ) f = T.sigmaCompOn Λ.length (applyOp T Λ f) :=
  rfl

@[simp]
theorem applyOp_cons_delta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : List Op) (f : ℝ → E) :
    applyOp T (Op.delta :: Λ) f = T.deltaDerivOn Λ.length (applyOp T Λ f) :=
  rfl

/-- `leibnizWords n k` is the finite set `S_k^{(n)}` of all length-`n` words over `{σ, Δ}`
containing `k` copies of `σ` and `n - k` copies of `Δ` (Bohner & Peterson, Theorem 1.32). -/
def leibnizWords : ℕ → ℕ → Finset (List Op)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | n + 1, 0 => (leibnizWords n 0).image (Op.delta :: ·)
  | n + 1, k + 1 =>
      (leibnizWords n (k + 1)).image (Op.delta :: ·) ∪
      (leibnizWords n k).image (Op.sigma :: ·)

variable {T}

/-- Membership characterization of `S_k^{(n)}`: words of length `n` with `k` copies of `σ`. -/
theorem mem_leibnizWords {n k : ℕ} {Λ : List Op} :
    Λ ∈ leibnizWords n k ↔ Λ.length = n ∧ Λ.count Op.sigma = k := by
  induction n generalizing k Λ with
  | zero =>
    cases k with
    | zero =>
      cases Λ with
      | nil => simp [leibnizWords]
      | cons op rest => simp [leibnizWords]
    | succ k =>
      cases Λ with
      | nil => simp [leibnizWords]
      | cons op rest => simp [leibnizWords]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [leibnizWords, Finset.mem_image]
      constructor
      · rintro ⟨Λ', hΛ', rfl⟩
        obtain ⟨hl, hc⟩ := ih.mp hΛ'
        simp [hl, hc]
      · rintro ⟨hl, hc⟩
        cases Λ with
        | nil => simp at hl
        | cons op rest =>
          cases op with
          | sigma => simp at hc
          | delta =>
            refine ⟨rest, ih.mpr ⟨by simpa using hl, by simpa using hc⟩, rfl⟩
    | succ k =>
      simp only [leibnizWords, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨Λ', hΛ', rfl⟩ | ⟨Λ', hΛ', rfl⟩)
        · obtain ⟨hl, hc⟩ := ih.mp hΛ'
          simp [hl, hc]
        · obtain ⟨hl, hc⟩ := ih.mp hΛ'
          simp [hl, hc]
      · rintro ⟨hl, hc⟩
        cases Λ with
        | nil => simp at hl
        | cons op rest =>
          cases op with
          | delta =>
            left
            refine ⟨rest, ih.mpr ⟨by simpa using hl, by simpa using hc⟩, rfl⟩
          | sigma =>
            right
            refine ⟨rest, ih.mpr ⟨by simpa using hl, by simpa using hc⟩, rfl⟩

theorem leibnizWords_eq_empty_of_gt {n k : ℕ} (h : n < k) : leibnizWords n k = ∅ := by
  ext Λ
  simp only [mem_leibnizWords, Finset.notMem_empty, iff_false, not_and]
  intro hlen hcnt
  have hle : Λ.count Op.sigma ≤ Λ.length := List.count_le_length
  omega

theorem leibnizWords_disjoint (n k : ℕ) :
    Disjoint ((leibnizWords n (k + 1)).image (Op.delta :: ·))
      ((leibnizWords n k).image (Op.sigma :: ·)) := by
  rw [Finset.disjoint_left]
  intro Λ h1 h2
  rw [Finset.mem_image] at h1 h2
  obtain ⟨_, _, rfl⟩ := h1
  obtain ⟨_, _, h⟩ := h2
  cases h

/-- The cardinality of `S_k^{(n)}` is the binomial coefficient `n.choose k`. -/
theorem card_leibnizWords (n k : ℕ) : (leibnizWords n k).card = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [leibnizWords]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [leibnizWords, Nat.choose_zero_right]
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), ih 0]
      simp
    | succ k =>
      simp only [leibnizWords, Nat.choose_succ_succ]
      rw [Finset.card_union_of_disjoint (leibnizWords_disjoint n k),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
        ih (k + 1), ih k, add_comm]

/-- **Theorem 1.32 (`n`-th Order Leibniz Formula)** (Bohner & Peterson):
`(f * g)^{Δ^n}(t) = ∑_{k=0}^{n} (∑_{Λ ∈ S_k^{(n)}} f^Λ(t)) * g^{Δ^k}(t)`
for all `t ∈ T^{κ^n}` whenever `g` is `n` times `Δ`-differentiable and every intermediate
operator word `f^Λ` (`Λ.length = m < n`) is `Δ`-differentiable on `T^{κ^m}` at every point
of `T^{κ^{m+1}}`. -/
theorem iterDeltaDeriv_mul {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
    [CompleteSpace 𝕂] [SecondCountableTopology 𝕂] [MeasurableSpace 𝕂] [BorelSpace 𝕂]
    {f g : ℝ → 𝕂} (n : ℕ)
    (hf : ∀ m < n, ∀ Λ : List Op, Λ.length = m → ∀ (h : (kappaN T m).Nonempty),
      ∀ u ∈ kappaN T (m + 1), (T.kappaScale m h).DeltaDifferentiableAt (applyOp T Λ f) u)
    (hg : T.IsDeltaDiffN n g)
    {t : ℝ} (ht : t ∈ kappaN T n) :
    iterDeltaDeriv T n (fun s ↦ f s * g s) t =
      ∑ k ∈ Finset.range (n + 1),
        (∑ Λ ∈ leibnizWords n k, applyOp T Λ f t) * iterDeltaDeriv T k g t := by
  induction n generalizing t with
  | zero =>
    simp [leibnizWords]
  | succ n ih =>
    have hne : (kappaN T n).Nonempty := ⟨t, T.kappaN_succ_subset n ht⟩
    set S := T.kappaScale n hne
    have htS : t ∈ S := T.kappaN_succ_subset n ht
    have hih : ∀ u ∈ S, iterDeltaDeriv T n (fun s ↦ f s * g s) u =
        ∑ k ∈ Finset.range (n + 1),
          (∑ Λ ∈ leibnizWords n k, applyOp T Λ f u) * iterDeltaDeriv T k g u :=
      fun u hu ↦ ih (fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)) (hg.mono (Nat.le_succ n)) hu
    let D : ℕ → 𝕂 := fun k ↦ ∑ Λ ∈ leibnizWords n k, applyOp T (Op.delta :: Λ) f t
    let Sig : ℕ → 𝕂 := fun k ↦ ∑ Λ ∈ leibnizWords n k, applyOp T (Op.sigma :: Λ) f t
    let G : ℕ → 𝕂 := fun k ↦ iterDeltaDeriv T k g t
    have hterm : ∀ k ∈ Finset.range (n + 1),
        S.HasDeltaDerivAt
          (fun u ↦ (∑ Λ ∈ leibnizWords n k, applyOp T Λ f u) * iterDeltaDeriv T k g u)
          (D k * G k + Sig k * G (k + 1)) t := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hAk : S.HasDeltaDerivAt (fun u ↦ ∑ Λ ∈ leibnizWords n k, applyOp T Λ f u) (D k) t := by
        refine HasDeltaDerivAt.sum fun Λ hΛ ↦ ?_
        have hlen : Λ.length = n := (mem_leibnizWords.mp hΛ).1
        have hd := (hf n (Nat.lt_succ_self n) Λ hlen hne t ht).hasDeltaDerivAt
        have hval : applyOp T (Op.delta :: Λ) f t = S.deltaDeriv (applyOp T Λ f) t := by
          rw [applyOp_cons_delta, hlen, deltaDerivOn_eq_of_nonempty T hne]
        rwa [← hval] at hd
      have hgk : S.HasDeltaDerivAt (iterDeltaDeriv T k g) (G (k + 1)) t :=
        hasDeltaDerivAt_kappaScale_iterDeltaDeriv hg hne hkn ht
      have hmul := hAk.mul hgk htS
      have hσeq : (∑ Λ ∈ leibnizWords n k, applyOp T Λ f (S.σ t)) = Sig k := by
        refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
        have hlen : Λ.length = n := (mem_leibnizWords.mp hΛ).1
        rw [applyOp_cons_sigma, hlen, sigmaCompOn_eq_of_nonempty T hne]
        rfl
      simpa only [hσeq, G] using hmul
    have hsum : S.HasDeltaDerivAt (iterDeltaDeriv T n (fun s ↦ f s * g s))
        (∑ k ∈ Finset.range (n + 1), (D k * G k + Sig k * G (k + 1))) t :=
      (HasDeltaDerivAt.sum hterm).congr htS fun u hu ↦ (hih u hu).symm
    have hderiv : iterDeltaDeriv T (n + 1) (fun s ↦ f s * g s) t =
        ∑ k ∈ Finset.range (n + 1), (D k * G k + Sig k * G (k + 1)) := by
      rw [iterDeltaDeriv_succ_apply, deltaDerivOn_eq_of_nonempty T hne]
      exact hsum.deltaDeriv_eq (by rw [kappaScale_kappa]; exact ht)
    rw [hderiv, Finset.sum_add_distrib]
    have hD_top : D (n + 1) = 0 := by
      simp [D, leibnizWords_eq_empty_of_gt (Nat.lt_succ_self n)]
    have hcoeff0 : ∑ Λ ∈ leibnizWords (n + 1) 0, applyOp T Λ f t = D 0 := by
      simp only [leibnizWords, D]
      exact Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)
    have hcoeff_succ : ∀ j, ∑ Λ ∈ leibnizWords (n + 1) (j + 1), applyOp T Λ f t =
        D (j + 1) + Sig j := by
      intro j
      simp only [leibnizWords, D, Sig]
      rw [Finset.sum_union (leibnizWords_disjoint n j),
        Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2),
        Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
    rw [Finset.sum_range_succ'
      (fun k ↦ (∑ Λ ∈ leibnizWords (n + 1) k, applyOp T Λ f t) * G k)]
    rw [hcoeff0]
    have hsplit : ∑ k ∈ Finset.range (n + 1), D k * G k =
        ∑ j ∈ Finset.range (n + 1), D (j + 1) * G (j + 1) + D 0 * G 0 := by
      rw [Finset.sum_range_succ (fun j ↦ D (j + 1) * G (j + 1)) n, hD_top, zero_mul, add_zero,
        ← Finset.sum_range_succ' (fun k ↦ D k * G k) n]
    rw [hsplit]
    have hcomb : ∑ j ∈ Finset.range (n + 1), (D (j + 1) + Sig j) * G (j + 1) =
        ∑ j ∈ Finset.range (n + 1), D (j + 1) * G (j + 1) +
        ∑ j ∈ Finset.range (n + 1), Sig j * G (j + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ add_mul _ _ _
    have hrhs : ∑ j ∈ Finset.range (n + 1),
        (∑ Λ ∈ leibnizWords (n + 1) (j + 1), applyOp T Λ f t) * G (j + 1) =
        ∑ j ∈ Finset.range (n + 1), (D (j + 1) + Sig j) * G (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff_succ j]
    rw [hrhs, hcomb]
    abel

/-! ### Lemmas 1.108–1.110 and Theorems 1.111–1.113 (General Taylor's Formulas) -/

/-- General telescoping derivative identity underlying Lemma 1.108 on any time scale `S`. -/
theorem hasDeltaDerivAt_taylor_sum_aux (S : TimeScale) {F p : ℕ → ℝ → ℝ} {p0' t : ℝ} {n : ℕ}
    (ht : t ∈ S) (hn : 1 ≤ n)
    (hF : ∀ k < n, S.HasDeltaDerivAt (F k) (F (k + 1) t) t)
    (hp0 : S.HasDeltaDerivAt (p 0) p0' t)
    (hp : ∀ k, k + 1 < n → S.HasDeltaDerivAt (p (k + 1)) (p k (S.σ t)) t) :
    S.HasDeltaDerivAt (fun s ↦ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * F k s * p k s)
      ((-1 : ℝ) ^ (n - 1) * F n t * p (n - 1) (S.σ t) + F 0 t * p0') t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    have h0 := (hF 0 (by omega)).mul' hp0 ht
    simpa only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, Nat.sub_self,
      add_comm] using h0
  | succ m ih =>
    have hprev := ih (by omega) (fun k hk ↦ hF k (by omega)) (fun k hk ↦ hp k (by omega))
    have hlast := ((hF (m + 1) (by omega)).mul' (hp m (by omega)) ht).const_mul
      ((-1 : ℝ) ^ (m + 1))
    have hadd := hprev.add hlast
    have hfn : (fun s ↦ ∑ k ∈ Finset.range (m + 1 + 1), (-1 : ℝ) ^ k * F k s * p k s) =
        fun s ↦ (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * F k s * p k s) +
          (-1 : ℝ) ^ (m + 1) * (F (m + 1) s * p (m + 1) s) := by
      funext s
      rw [Finset.sum_range_succ]
      ring
    have hval : ((-1 : ℝ) ^ m * F (m + 1) t * p m (S.σ t) + F 0 t * p0') +
        (-1 : ℝ) ^ (m + 1) * (F (m + 1) t * p m (S.σ t) + F (m + 2) t * p (m + 1) (S.σ t)) =
        (-1 : ℝ) ^ (m + 1) * F (m + 2) t * p (m + 1) (S.σ t) + F 0 t * p0' := by
      rw [pow_succ]
      ring
    rw [hfn]
    simpa only [Nat.add_sub_cancel, hval] using hadd

/-- **Lemma 1.108** (Bohner & Peterson): if `f` is `n` times `Δ`-differentiable (`n ≥ 1`) and
`p_k` (`0 ≤ k ≤ n - 1`) satisfy `p_{k+1}^Δ(t) = p_k(σ(t))` on `T^{κ^{n-1}}`, then
`(∑_{k=0}^{n-1} (-1)^k f^{Δ^k} p_k)^Δ(t) = (-1)^{n-1} f^{Δ^n}(t) p_{n-1}(σ(t)) + f(t) p_0^Δ(t)`. -/
theorem hasDeltaDerivAt_taylor_sum {f : ℝ → ℝ} {p : ℕ → ℝ → ℝ} {p0' t : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (ht : t ∈ kappaN T n)
    (hf : T.IsDeltaDiffN n f)
    (hp0 : (T.kappaScale (n - 1) ⟨t, T.kappaN_antitone (Nat.sub_le n 1) ht⟩).HasDeltaDerivAt
      (p 0) p0' t)
    (hp : ∀ k, k + 1 < n →
      (T.kappaScale (n - 1) ⟨t, T.kappaN_antitone (Nat.sub_le n 1) ht⟩).HasDeltaDerivAt
        (p (k + 1))
        (p k ((T.kappaScale (n - 1) ⟨t, T.kappaN_antitone (Nat.sub_le n 1) ht⟩).σ t)) t) :
    (T.kappaScale (n - 1) ⟨t, T.kappaN_antitone (Nat.sub_le n 1) ht⟩).HasDeltaDerivAt
      (fun s ↦ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * iterDeltaDeriv T k f s * p k s)
      ((-1 : ℝ) ^ (n - 1) * iterDeltaDeriv T n f t *
        p (n - 1) ((T.kappaScale (n - 1) ⟨t, T.kappaN_antitone (Nat.sub_le n 1) ht⟩).σ t) +
        f t * p0') t := by
  have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hf' : T.IsDeltaDiffN (n - 1 + 1) f := hn'.symm ▸ hf
  have ht' : t ∈ kappaN T (n - 1 + 1) := hn'.symm ▸ ht
  have hne : (kappaN T (n - 1)).Nonempty := ⟨t, T.kappaN_antitone (Nat.sub_le n 1) ht⟩
  exact hasDeltaDerivAt_taylor_sum_aux (T.kappaScale (n - 1) hne)
    (T.kappaN_antitone (Nat.sub_le n 1) ht) hn
    (fun k hk ↦ hasDeltaDerivAt_kappaScale_iterDeltaDeriv hf' hne (by omega) ht') hp0 hp

/-- **Lemma 1.109** (Bohner & Peterson): for all `t ∈ T`, `n ≥ 1`, and `k < n`,
`g_n(ρ^k(t), t) = 0`. -/
theorem gPoly_rho_iter_eq_zero {n k : ℕ} {t : ℝ} (ht : t ∈ T) (hn : 1 ≤ n) (hk : k < n) :
    gPoly T n ((T.ρ)^[k] t) t = 0 := by
  induction k generalizing n with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact gPoly_succ_self T m t
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    have hrho_mem : ∀ j, (T.ρ)^[j] t ∈ T := by
      intro j
      induction j with
      | zero => exact ht
      | succ j ihj => rw [Function.iterate_succ_apply']; exact T.rho_mem ihj
    set u := (T.ρ)^[k] t
    have huT : u ∈ T := hrho_mem k
    have hρuT : T.ρ u ∈ T := T.rho_mem huT
    have hprev : gPoly T (m + 2) u t = 0 := ih (by omega) (by omega)
    have hsplit : gPoly T (m + 2) (T.ρ u) t =
        gPoly T (m + 2) u t -
          T.deltaIntegral (fun τ ↦ gPoly T (m + 1) (T.σ τ) t) (T.ρ u) u := by
      rw [gPoly_succ_apply, gPoly_succ_apply]
      have hadj : T.deltaIntegral (fun τ ↦ gPoly T (m + 1) (T.σ τ) t) t (T.ρ u) +
          T.deltaIntegral (fun τ ↦ gPoly T (m + 1) (T.σ τ) t) (T.ρ u) u =
          T.deltaIntegral (fun τ ↦ gPoly T (m + 1) (T.σ τ) t) t u :=
        T.deltaIntegral_add_adjacent (isRdContinuous_gPoly (m + 1) ht).sigmaComp ht hρuT huT
      linarith
    rw [Function.iterate_succ_apply', hsplit, hprev, zero_sub]
    rcases (T.rho_le u).eq_or_lt with hρeq | hρlt
    · rw [hρeq, T.deltaIntegral_self, neg_zero]
    · have hσρ : T.σ (T.ρ u) = u := T.sigma_rho_of_isLeftScattered ⟨huT, hρlt⟩
      have hgm : gPoly T (m + 1) u t = 0 := ih (by omega) (by omega)
      have hstep := T.deltaIntegral_sigma (fun τ ↦ gPoly T (m + 1) (T.σ τ) t) hρuT
      rw [hσρ, hgm, smul_zero] at hstep
      rw [hstep, neg_zero]

/-- If `ρ^{m+1}(t) < ρ^m(t)` for `t ∈ T`, then all steps `ρ^{j+1}(t) < ρ^j(t)` (`j ≤ m`) are
strict, and hence `ρ^j(t) ∈ T^{κ^j}` for all `j ≤ m + 1`. -/
private theorem rho_iter_mem_kappaN_of_rho_lt {m : ℕ} {t : ℝ} (ht : t ∈ T)
    (hlt : T.ρ ((T.ρ)^[m] t) < (T.ρ)^[m] t) :
    ∀ j ≤ m + 1, (T.ρ)^[j] t ∈ kappaN T j := by
  have hrho_mem : ∀ j, (T.ρ)^[j] t ∈ T := by
    intro j
    induction j with
    | zero => exact ht
    | succ j ihj => rw [Function.iterate_succ_apply']; exact T.rho_mem ihj
  have hstrict : ∀ j ≤ m, T.ρ ((T.ρ)^[j] t) < (T.ρ)^[j] t := by
    intro j hjm
    rcases (T.rho_le ((T.ρ)^[j] t)).lt_or_eq with h | heq
    · exact h
    · exfalso
      have hconst : ∀ d, (T.ρ)^[j + d] t = (T.ρ)^[j] t := by
        intro d
        induction d with
        | zero => simp
        | succ d ihd =>
          rw [← Nat.add_assoc, Function.iterate_succ_apply', ihd, heq]
      have hm1 : (T.ρ)^[m] t = (T.ρ)^[j] t := by
        have := hconst (m - j)
        rwa [Nat.add_sub_cancel' hjm] at this
      rw [hm1, heq] at hlt
      exact lt_irrefl _ hlt
  intro j hj
  induction j with
  | zero => exact ht
  | succ j ihj =>
    have hj_mem : (T.ρ)^[j] t ∈ kappaN T j := ihj (by omega)
    have hlt_j : T.ρ ((T.ρ)^[j] t) < (T.ρ)^[j] t := hstrict j (by omega)
    rw [Function.iterate_succ_apply', kappaN_succ]
    exact mem_truncate_of_lt (mem_kappaN_of_le (T.rho_mem (hrho_mem j)) hj_mem hlt_j.le)
      hj_mem hlt_j

/-- **Lemma 1.110** (Bohner & Peterson), pointwise form along the backward orbit `(T.ρ)^[j] t`:
for `n ≥ 1`, `t ∈ T`, and `f` `(n - 1)` times `Δ`-differentiable along `(T.ρ)^[j] t`,
`∑_{k=0}^{n-1} (-1)^k f^{Δ^k}(ρ^{n-1}(t)) g_k(ρ^{n-1}(t), t) = f(t)`. -/
theorem taylor_sum_rho_iter_eq_of_along {f : ℝ → ℝ} {n : ℕ} {t : ℝ} (ht : t ∈ T) (hn : 1 ≤ n)
    (hf : ∀ j, 1 ≤ j → j < n → ∀ k < j, ∀ (h : (kappaN T k).Nonempty),
      (T.ρ)^[j] t ∈ kappaN T (k + 1) →
        (T.kappaScale k h).DeltaDifferentiableAt (iterDeltaDeriv T k f) ((T.ρ)^[j] t)) :
    ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ k * iterDeltaDeriv T k f ((T.ρ)^[n - 1] t) *
        gPoly T k ((T.ρ)^[n - 1] t) t = f t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hrho_mem : ∀ j, (T.ρ)^[j] t ∈ T := by
    intro j
    induction j with
    | zero => exact ht
    | succ j ihj => rw [Function.iterate_succ_apply']; exact T.rho_mem ihj
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hih : ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * iterDeltaDeriv T k f ((T.ρ)^[m] t) * gPoly T k ((T.ρ)^[m] t) t = f t :=
      ih (by omega) (fun j hj1 hjm ↦ hf j hj1 (by omega))
    set u := (T.ρ)^[m] t
    set s := T.ρ u
    have huT : u ∈ T := hrho_mem m
    have hsT : s ∈ T := T.rho_mem huT
    have hs_iter : (T.ρ)^[m + 1] t = s := Function.iterate_succ_apply' T.ρ m t
    rw [Nat.add_sub_cancel, hs_iter]
    rcases (T.rho_le u).eq_or_lt with hsu | hsu
    · change s = u at hsu
      rw [Finset.sum_range_succ, hsu, gPoly_rho_iter_eq_zero ht (by omega) (Nat.lt_succ_self m),
        mul_zero, add_zero]
      exact hih
    · have hσs : T.σ s = u := T.sigma_rho_of_isLeftScattered ⟨huT, hsu⟩
      have hmem := rho_iter_mem_kappaN_of_rho_lt ht hsu
      have hu_m : u ∈ kappaN T m := hmem m (by omega)
      have hs_m1 : s ∈ kappaN T (m + 1) := hs_iter ▸ hmem (m + 1) le_rfl
      have hstep_f : ∀ k ≤ m,
          iterDeltaDeriv T k f u =
            iterDeltaDeriv T k f s + T.μ s * iterDeltaDeriv T (k + 1) f s := by
        intro k hkm
        have hk : (kappaN T k).Nonempty := ⟨u, T.kappaN_antitone hkm hu_m⟩
        have hu_k : u ∈ kappaN T k := T.kappaN_antitone hkm hu_m
        have hs_k1 : s ∈ kappaN T (k + 1) := T.kappaN_antitone (by omega) hs_m1
        have hs_k : s ∈ kappaN T k := T.kappaN_succ_subset k hs_k1
        have hdiff := (hf (m + 1) (by omega) (by omega) k (by omega) hk (hs_iter.symm ▸ hs_k1))
          |>.hasDeltaDerivAt
        rw [hs_iter] at hdiff
        have hσk : (T.kappaScale k hk).σ s = u := by
          rw [sigma_kappaScale_eq_of_lt hk hs_k hu_k hsu, hσs]
        have hμk : (T.kappaScale k hk).μ s = T.μ s := by
          unfold TimeScale.μ
          rw [hσk, hσs]
        have happ := hdiff.apply_sigma hs_k
        rw [hσk, hμk, smul_eq_mul] at happ
        rw [iterDeltaDeriv_succ_apply, deltaDerivOn_eq_of_nonempty T hk]
        exact happ
      have hstep_g : ∀ k, gPoly T (k + 1) u t = gPoly T (k + 1) s t + T.μ s * gPoly T k u t := by
        intro k
        rw [gPoly_succ_apply, gPoly_succ_apply]
        have hadj : T.deltaIntegral (fun τ ↦ gPoly T k (T.σ τ) t) t s +
            T.deltaIntegral (fun τ ↦ gPoly T k (T.σ τ) t) s u =
            T.deltaIntegral (fun τ ↦ gPoly T k (T.σ τ) t) t u :=
          T.deltaIntegral_add_adjacent (isRdContinuous_gPoly k ht).sigmaComp ht hsT huT
        have hstep := T.deltaIntegral_sigma (fun τ ↦ gPoly T k (T.σ τ) t) hsT
        rw [hσs, smul_eq_mul] at hstep
        linarith
      let A : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * iterDeltaDeriv T k f s * gPoly T k s t
      let B : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * iterDeltaDeriv T k f s * gPoly T k u t
      let C : ℕ → ℝ := fun k ↦
        (-1 : ℝ) ^ k * T.μ s * iterDeltaDeriv T (k + 1) f s * gPoly T k u t
      have hih' : ∑ k ∈ Finset.range (m + 1), (B k + C k) = f t := by
        rw [← hih]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hstep_f k hkm]
        dsimp only [B, C]
        ring
      have hB0 : B 0 = A 0 := by simp [A, B]
      have hBsucc : ∀ k, B (k + 1) = A (k + 1) - C k := by
        intro k
        dsimp only [A, B, C]
        rw [hstep_g k, pow_succ]
        ring
      have hCm : C m = A (m + 1) := by
        have hBm1 : B (m + 1) = 0 := by
          dsimp only [B]
          rw [gPoly_rho_iter_eq_zero ht (by omega) (Nat.lt_succ_self m), mul_zero]
        linarith [hBsucc m]
      rw [← hih', Finset.sum_add_distrib, Finset.sum_range_succ' B m, hB0,
        Finset.sum_range_succ C m, hCm]
      have hcancel : (∑ k ∈ Finset.range m, B (k + 1)) + ∑ k ∈ Finset.range m, C k =
          ∑ k ∈ Finset.range m, A (k + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by linarith [hBsucc k]
      change ∑ k ∈ Finset.range (m + 1 + 1), A k = _
      rw [Finset.sum_range_succ A (m + 1), Finset.sum_range_succ' A m]
      linarith

/-- **Lemma 1.110** (Bohner & Peterson): for `n ≥ 1`, `t ∈ T`, and `f` `(n - 1)` times
`Δ`-differentiable,
`∑_{k=0}^{n-1} (-1)^k f^{Δ^k}(ρ^{n-1}(t)) g_k(ρ^{n-1}(t), t) = f(t)`. -/
theorem taylor_sum_rho_iter_eq {f : ℝ → ℝ} {n : ℕ} {t : ℝ} (ht : t ∈ T) (hn : 1 ≤ n)
    (hf : T.IsDeltaDiffN (n - 1) f) :
    ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ k * iterDeltaDeriv T k f ((T.ρ)^[n - 1] t) *
        gPoly T k ((T.ρ)^[n - 1] t) t = f t :=
  taylor_sum_rho_iter_eq_of_along ht hn fun _ _ hjn k hk h hmem ↦ hf k (by omega) h _ hmem

/-- **Theorem 1.111 (Taylor's Formula via `g_k`)** (Bohner & Peterson):
for `n ≥ 1`, `f` `n` times `Δ`-differentiable with `f^{Δ^n} ∈ C_rd`, `α ∈ T^{κ^{n-1}}`,
and `t ∈ T`,
`f(t) = ∑_{k=0}^{n-1} (-1)^k g_k(α, t) f^{Δ^k}(α)`
`+ ∫_α^{ρ^{n-1}(t)} (-1)^{n-1} g_{n-1}(σ(τ), t) f^{Δ^n}(τ) Δτ`. -/
theorem taylor_via_gPoly {f : ℝ → ℝ} {n : ℕ} {α t : ℝ} (hn : 1 ≤ n)
    (hα : α ∈ kappaN T (n - 1)) (ht : t ∈ T)
    (hf : T.IsDeltaDiffN n f)
    (hrd : T.IsRdContinuous (iterDeltaDeriv T n f)) :
    f t =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * gPoly T k α t * iterDeltaDeriv T k f α +
        T.deltaIntegral (fun τ ↦
          (-1 : ℝ) ^ (n - 1) * gPoly T (n - 1) (T.σ τ) t * iterDeltaDeriv T n f τ)
          α ((T.ρ)^[n - 1] t) := by
  set β := (T.ρ)^[n - 1] t
  have hβ : β ∈ kappaN T (n - 1) := rho_iter_mem_kappaN ht ⟨α, hα⟩
  let F : ℝ → ℝ := fun τ ↦
    ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * iterDeltaDeriv T k f τ * gPoly T k τ t
  let h : ℝ → ℝ := fun τ ↦
    (-1 : ℝ) ^ (n - 1) * gPoly T (n - 1) (T.σ τ) t * iterDeltaDeriv T n f τ
  have hhrd : T.IsRdContinuous h :=
    ((isRdContinuous_const T ((-1 : ℝ) ^ (n - 1))).mul
      (isRdContinuous_gPoly (n - 1) ht).sigmaComp).mul hrd
  have hftc_le : ∀ {a b : ℝ}, a ∈ kappaN T (n - 1) → b ∈ kappaN T (n - 1) → a ≤ b →
      T.deltaIntegral h a b = F b - F a := by
    intro a b ha hb hab
    have haT : a ∈ T := T.kappaN_subset (n - 1) ha
    have hbT : b ∈ T := T.kappaN_subset (n - 1) hb
    refine T.deltaIntegral_eq_sub_of_hasDeltaDerivAt_on haT hbT hab
      (fun τ hτ ↦ hhrd.isRdContinuousAt hτ.1) ?_ ?_
    · intro τ ⟨hτT, _, hτb⟩
      have hτn1 : τ ∈ kappaN T (n - 1) := mem_kappaN_of_le hτT hb hτb.le
      have hτn : τ ∈ kappaN T n := by
        rw [show n = n - 1 + 1 from (Nat.sub_add_cancel hn).symm, kappaN_succ]
        exact mem_truncate_of_lt hτn1 hb hτb
      have hστn1 : T.σ τ ∈ kappaN T (n - 1) :=
        mem_kappaN_of_le (T.sigma_mem hτT) hb (T.sigma_le_of_lt hbT hτb)
      have hne : (kappaN T (n - 1)).Nonempty := ⟨τ, hτn1⟩
      have hσeq : (T.kappaScale (n - 1) hne).σ τ = T.σ τ :=
        sigma_kappaScale_eq hne hτn1 hστn1
      have hp0 : (T.kappaScale (n - 1) hne).HasDeltaDerivAt (fun u ↦ gPoly T 0 u t) 0 τ :=
        (T.kappaScale (n - 1) hne).hasDeltaDerivAt_const 1 τ
      have hp : ∀ k, k + 1 < n → (T.kappaScale (n - 1) hne).HasDeltaDerivAt
          (fun u ↦ gPoly T (k + 1) u t) (gPoly T k ((T.kappaScale (n - 1) hne).σ τ) t) τ := by
        intro k _
        rw [hσeq, hasDeltaDerivAt_kappaScale_iff hne hτn1 hστn1]
        exact hasDeltaDerivAt_gPoly k ht hτT
      have h108 := hasDeltaDerivAt_taylor_sum (p := fun k u ↦ gPoly T k u t) hn hτn hf hp0 hp
      rw [hσeq, mul_zero, add_zero, hasDeltaDerivAt_kappaScale_iff hne hτn1 hστn1] at h108
      have hval : (-1 : ℝ) ^ (n - 1) * iterDeltaDeriv T n f τ * gPoly T (n - 1) (T.σ τ) t =
          h τ := by
        dsimp only [h]
        ring
      rwa [hval] at h108
    · intro hld
      have hterm_cont : ∀ k ∈ Finset.range n,
          ContinuousWithinAt (fun τ ↦ (-1 : ℝ) ^ k * iterDeltaDeriv T k f τ * gPoly T k τ t)
            (T : Set ℝ) b := by
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        have hbk1 : b ∈ kappaN T (k + 1) := mem_kappaN_of_isLeftDense hld
        have hne_k : (kappaN T k).Nonempty := ⟨b, T.kappaN_succ_subset k hbk1⟩
        have hcont_f : ContinuousWithinAt (iterDeltaDeriv T k f) (T : Set ℝ) b := by
          have hc := (hf k hkn hne_k b hbk1).hasDeltaDerivAt.continuousWithinAt
            (T.kappaN_succ_subset k hbk1)
          unfold ContinuousWithinAt at hc ⊢
          rwa [nhdsWithin_kappaScale hne_k (T.kappaN_succ_subset k hbk1)] at hc
        have hcont_g : ContinuousWithinAt (fun τ ↦ gPoly T k τ t) (T : Set ℝ) b :=
          continuousOn_gPoly k ht b hbT
        exact (continuousWithinAt_const.mul hcont_f).mul hcont_g
      have hsum_cont : ∀ s : Finset ℕ, (∀ k ∈ s,
          ContinuousWithinAt (fun τ ↦ (-1 : ℝ) ^ k * iterDeltaDeriv T k f τ * gPoly T k τ t)
            (T : Set ℝ) b) →
          ContinuousWithinAt (fun τ ↦ ∑ k ∈ s, (-1 : ℝ) ^ k * iterDeltaDeriv T k f τ *
            gPoly T k τ t) (T : Set ℝ) b := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simpa using continuousWithinAt_const
        | insert a s ha ih =>
          intro hs
          have h1 := hs a (Finset.mem_insert_self a s)
          have h2 := ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
          have hadd : ContinuousWithinAt
              (fun τ ↦ (-1 : ℝ) ^ a * iterDeltaDeriv T a f τ * gPoly T a τ t +
                ∑ k ∈ s, (-1 : ℝ) ^ k * iterDeltaDeriv T k f τ * gPoly T k τ t)
              (T : Set ℝ) b := h1.add h2
          simpa only [Finset.sum_insert ha] using hadd
      exact hsum_cont (Finset.range n) hterm_cont
  have hftc : T.deltaIntegral h α β = F β - F α := by
    rcases le_total α β with hle | hle
    · exact hftc_le hα hβ hle
    · rw [T.deltaIntegral_symm, hftc_le hβ hα hle, neg_sub]
  have hFβ : F β = f t := taylor_sum_rho_iter_eq ht hn (hf.mono (Nat.sub_le n 1))
  have hFα : F α = ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * gPoly T k α t * iterDeltaDeriv T k f α :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Iterated delta derivatives of `h_m(·, s)` satisfy `h_m^{Δ^k}(u, s) = h_{m-k}(u, s)` on
`T^{κ^k}` for `k ≤ m`, `h_m` is `(m + 1)` times `Δ`-differentiable, and its `(m + 1)`-st
derivative vanishes on `T^{κ^{m+1}}`. -/
private theorem iterDeltaDeriv_hPoly_spec (m : ℕ) {s : ℝ} (hs : s ∈ T) :
    (∀ k ≤ m, ∀ u ∈ kappaN T k,
      iterDeltaDeriv T k (fun x ↦ hPoly T m x s) u = hPoly T (m - k) u s) ∧
    T.IsDeltaDiffN (m + 1) (fun x ↦ hPoly T m x s) ∧
    (∀ u ∈ kappaN T (m + 1), iterDeltaDeriv T (m + 1) (fun x ↦ hPoly T m x s) u = 0) := by
  have hstep : ∀ k ≤ m,
      (∀ u ∈ kappaN T k,
        iterDeltaDeriv T k (fun x ↦ hPoly T m x s) u = hPoly T (m - k) u s) ∧
      (∀ (h : (kappaN T k).Nonempty), ∀ u ∈ kappaN T (k + 1),
        (T.kappaScale k h).HasDeltaDerivAt (iterDeltaDeriv T k (fun x ↦ hPoly T m x s))
          (if k < m then hPoly T (m - (k + 1)) u s else 0) u) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun u _ ↦ by simp, fun h u hu ↦ ?_⟩
      rw [kappaScale_zero, iterDeltaDeriv_zero]
      by_cases hm : 0 < m
      · simp only [hm, ↓reduceIte]
        have hm' : m = (m - 1) + 1 := by omega
        have hd := hasDeltaDerivAt_hPoly (m - 1) hs (T.kappaN_subset 1 hu)
        simpa only [← hm'] using hd
      · have hm0 : m = 0 := by omega
        subst hm0
        simp only [lt_irrefl, ↓reduceIte]
        exact T.hasDeltaDerivAt_const 1 u
    | succ k ih =>
      intro hkm
      obtain ⟨heq_k, hderiv_k⟩ := ih (by omega)
      have heq_k1 : ∀ u ∈ kappaN T (k + 1),
          iterDeltaDeriv T (k + 1) (fun x ↦ hPoly T m x s) u = hPoly T (m - (k + 1)) u s := by
        intro u hu
        have hne : (kappaN T k).Nonempty := ⟨u, T.kappaN_succ_subset k hu⟩
        have hd := hderiv_k hne u hu
        have hkm' : k < m := by omega
        simp only [hkm', ↓reduceIte] at hd
        rw [iterDeltaDeriv_succ_apply, deltaDerivOn_eq_of_nonempty T hne]
        exact hd.deltaDeriv_eq (by rw [kappaScale_kappa]; exact hu)
      refine ⟨heq_k1, fun h u hu ↦ ?_⟩
      set S := T.kappaScale (k + 1) h
      have huS : u ∈ S := T.kappaN_succ_subset (k + 1) hu
      by_cases hklt : k + 1 < m
      · simp only [hklt, ↓reduceIte]
        have hm' : m - (k + 1) = (m - (k + 2)) + 1 := by omega
        have hbase : S.HasDeltaDerivAt (fun x ↦ hPoly T (m - (k + 1)) x s)
            (hPoly T (m - (k + 2)) u s) u := by
          have hrdS : S.IsRdContinuous (fun τ ↦ hPoly T (m - (k + 2)) τ s) :=
            IsRdContinuous.of_continuousOn
              ((continuousOn_hPoly (m - (k + 2)) hs).mono (T.kappaN_subset (k + 1)))
          have hG := (S.hasDeltaDerivAt_const (hPoly T (m - (k + 1)) u s) u).add
            (S.hasDeltaDerivAt_deltaIntegral hrdS huS huS)
          rw [zero_add] at hG
          refine hG.congr huS fun v hvS ↦ ?_
          rw [deltaIntegral_kappaScale h _ huS hvS, hm', hPoly_succ_apply, hPoly_succ_apply]
          exact T.deltaIntegral_add_adjacent (isRdContinuous_hPoly (m - (k + 2)) hs)
            hs (T.kappaN_subset (k + 1) huS) (T.kappaN_subset (k + 1) hvS)
        exact hbase.congr huS fun v hvS ↦ (heq_k1 v hvS).symm
      · simp only [hklt, ↓reduceIte]
        have hm0 : m - (k + 1) = 0 := by omega
        have hconst : S.HasDeltaDerivAt (fun _ ↦ (1 : ℝ)) 0 u := S.hasDeltaDerivAt_const 1 u
        exact hconst.congr huS fun v hvS ↦ by rw [heq_k1 v hvS, hm0, hPoly_zero_apply]
  refine ⟨fun k hkm ↦ (hstep k hkm).1, ?_, ?_⟩
  · intro k hk h u hu
    exact ((hstep k (by omega)).2 h u hu).deltaDifferentiableAt
  · intro u hu
    have hne : (kappaN T m).Nonempty := ⟨u, T.kappaN_succ_subset m hu⟩
    have hd := (hstep m le_rfl).2 hne u hu
    simp only [lt_irrefl, ↓reduceIte] at hd
    rw [iterDeltaDeriv_succ_apply, deltaDerivOn_eq_of_nonempty T hne]
    exact hd.deltaDeriv_eq (by rw [kappaScale_kappa]; exact hu)

/-- **Theorem 1.112 (Duality between `h_n` and `g_n`)** (Bohner & Peterson):
`h_n(t, s) = (-1)^n g_n(s, t)` for all `t ∈ T` and `s ∈ T^{κ^n}`. -/
theorem hPoly_eq_neg_one_pow_mul_gPoly (n : ℕ) {t s : ℝ} (ht : t ∈ T) (hs : s ∈ kappaN T n) :
    hPoly T n t s = (-1 : ℝ) ^ n * gPoly T n s t := by
  have hsT : s ∈ T := T.kappaN_subset n hs
  obtain ⟨hderiv, hdiff, hzero⟩ := iterDeltaDeriv_hPoly_spec n hsT
  have hrd : T.IsRdContinuous (iterDeltaDeriv T (n + 1) (fun x ↦ hPoly T n x s)) :=
    isRdContinuous_of_eqOn_kappaN (isRdContinuous_const T 0) hzero
  have htay := taylor_via_gPoly (f := fun x ↦ hPoly T n x s) (n := n + 1) (α := s) (t := t)
    (Nat.succ_pos n) (by simpa using hs) ht hdiff hrd
  simp only [Nat.add_sub_cancel] at htay
  have hβ : (T.ρ)^[n] t ∈ kappaN T n := rho_iter_mem_kappaN ht ⟨s, hs⟩
  have hint : T.deltaIntegral (fun τ ↦
      (-1 : ℝ) ^ n * gPoly T n (T.σ τ) t *
        iterDeltaDeriv T (n + 1) (fun x ↦ hPoly T n x s) τ) s ((T.ρ)^[n] t) = 0 := by
    have hcongr : T.deltaIntegral (fun τ ↦
        (-1 : ℝ) ^ n * gPoly T n (T.σ τ) t *
          iterDeltaDeriv T (n + 1) (fun x ↦ hPoly T n x s) τ) s ((T.ρ)^[n] t) =
        T.deltaIntegral (fun _ ↦ (0 : ℝ)) s ((T.ρ)^[n] t) := by
      refine T.deltaIntegral_congr_Ico fun τ ⟨hτT, _, hτmax⟩ ↦ ?_
      have hmax_mem : max s ((T.ρ)^[n] t) ∈ kappaN T n := by
        rcases le_total s ((T.ρ)^[n] t) with hle | hle
        · rwa [max_eq_right hle]
        · rwa [max_eq_left hle]
      have hτn : τ ∈ kappaN T n := mem_kappaN_of_le hτT hmax_mem hτmax.le
      have hτn1 : τ ∈ kappaN T (n + 1) := by
        rw [kappaN_succ]
        exact mem_truncate_of_lt hτn hmax_mem hτmax
      rw [hzero τ hτn1, mul_zero]
    rw [hcongr, T.deltaIntegral_const hsT (T.kappaN_subset n hβ) (0 : ℝ), smul_zero]
  rw [hint, add_zero, Finset.sum_range_succ] at htay
  have hsum0 : ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ k * gPoly T k s t * iterDeltaDeriv T k (fun x ↦ hPoly T n x s) s = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    rw [hderiv k hkn.le s (T.kappaN_antitone hkn.le hs)]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n - k by omega)
    rw [hm, hPoly_succ_self, mul_zero]
  rw [hsum0, zero_add, hderiv n le_rfl s hs, Nat.sub_self, hPoly_zero_apply, mul_one] at htay
  exact htay

/-- **Theorem 1.113 (Taylor's Formula via `h_k`)** (Bohner & Peterson):
for `n ≥ 1`, `f` `n` times `Δ`-differentiable with `f^{Δ^n} ∈ C_rd`, `α ∈ T^{κ^{n-1}}`,
and `t ∈ T`,
`f(t) = ∑_{k=0}^{n-1} h_k(t, α) f^{Δ^k}(α) + ∫_α^{ρ^{n-1}(t)} h_{n-1}(t, σ(τ)) f^{Δ^n}(τ) Δτ`. -/
theorem taylor_via_hPoly {f : ℝ → ℝ} {n : ℕ} {α t : ℝ} (hn : 1 ≤ n)
    (hα : α ∈ kappaN T (n - 1)) (ht : t ∈ T)
    (hf : T.IsDeltaDiffN n f)
    (hrd : T.IsRdContinuous (iterDeltaDeriv T n f)) :
    f t =
      ∑ k ∈ Finset.range n, hPoly T k t α * iterDeltaDeriv T k f α +
        T.deltaIntegral (fun τ ↦
          hPoly T (n - 1) t (T.σ τ) * iterDeltaDeriv T n f τ)
          α ((T.ρ)^[n - 1] t) := by
  have hg := taylor_via_gPoly hn hα ht hf hrd
  have hβ : (T.ρ)^[n - 1] t ∈ kappaN T (n - 1) := rho_iter_mem_kappaN ht ⟨α, hα⟩
  have hsum : ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * gPoly T k α t * iterDeltaDeriv T k f α =
      ∑ k ∈ Finset.range n, hPoly T k t α * iterDeltaDeriv T k f α := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n - 1 := by
      have := Finset.mem_range.mp hk
      omega
    rw [hPoly_eq_neg_one_pow_mul_gPoly k ht (T.kappaN_antitone hk' hα)]
  have hint : T.deltaIntegral (fun τ ↦
      (-1 : ℝ) ^ (n - 1) * gPoly T (n - 1) (T.σ τ) t * iterDeltaDeriv T n f τ)
      α ((T.ρ)^[n - 1] t) =
      T.deltaIntegral (fun τ ↦
        hPoly T (n - 1) t (T.σ τ) * iterDeltaDeriv T n f τ)
      α ((T.ρ)^[n - 1] t) := by
    refine T.deltaIntegral_congr_Ico fun τ ⟨hτT, _, hτmax⟩ ↦ ?_
    have hmax_mem : max α ((T.ρ)^[n - 1] t) ∈ kappaN T (n - 1) := by
      rcases le_total α ((T.ρ)^[n - 1] t) with hle | hle
      · rwa [max_eq_right hle]
      · rwa [max_eq_left hle]
    have hστ : T.σ τ ∈ kappaN T (n - 1) :=
      mem_kappaN_of_le (T.sigma_mem hτT) hmax_mem
        (T.sigma_le_of_lt (T.kappaN_subset (n - 1) hmax_mem) hτmax)
    rw [hPoly_eq_neg_one_pow_mul_gPoly (n - 1) ht hστ]
  rw [hsum, hint] at hg
  exact hg

end TimeScale
