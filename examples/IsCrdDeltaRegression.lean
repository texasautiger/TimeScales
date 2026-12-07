import TimeScales.LinearEquations
import TimeScales.Examples

/-!
Regression checks for the `IsCrdDelta` API. Run with:

```
lake env lean examples/IsCrdDeltaRegression.lean
```
-/

open TimeScale

-- At the endpoint 1, truncating [0, 1] ∪ {2} changes the forward jump.
private def mixed : TimeScale where
  carrier := Set.Icc (0 : ℝ) 1 ∪ {2}
  isClosed' := isClosed_Icc.union isClosed_singleton
  nonempty' := ⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩

private theorem mixed_one_mem : (1 : ℝ) ∈ mixed := by
  change (1 : ℝ) ∈ Set.Icc 0 1 ∪ {2}
  exact Or.inl ⟨zero_le_one, le_rfl⟩

private theorem mixed_two_mem : (2 : ℝ) ∈ mixed := by
  change (2 : ℝ) ∈ Set.Icc 0 1 ∪ {2}
  exact Or.inr rfl

private theorem mixed_one_leftDense : mixed.IsLeftDense 1 := by
  apply (mixed.isLeftDense_iff mixed_one_mem).mpr
  intro ε hε
  refine ⟨1 - min ε 1 / 2, ?_, ?_, ?_⟩
  · change 1 - min ε 1 / 2 ∈ Set.Icc (0 : ℝ) 1 ∪ {2}
    left
    have hpos : 0 < min ε 1 := lt_min hε zero_lt_one
    have hle : min ε 1 ≤ 1 := min_le_right _ _
    constructor <;> linarith
  · have hle : min ε 1 ≤ ε := min_le_left _ _
    have hpos : 0 < min ε 1 := lt_min hε zero_lt_one
    linarith
  · have hpos : 0 < min ε 1 := lt_min hε zero_lt_one
    linarith

private theorem mixed_sigma_one : mixed.σ 1 = 2 := by
  rw [mixed.sigma_eq_sInf ⟨2, mixed_two_mem, by norm_num⟩]
  have hset : {s : ℝ | s ∈ mixed ∧ 1 < s} = {2} := by
    ext s
    change (s ∈ Set.Icc (0 : ℝ) 1 ∪ {2} ∧ 1 < s) ↔ s ∈ ({2} : Set ℝ)
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro (⟨⟨_, hs⟩ | hs, hlt⟩)
      · linarith
      · exact hs
    · intro hs
      subst s
      exact ⟨Or.inr rfl, by norm_num⟩
  rw [hset]
  simp

private theorem mixed_two_not_kappa : (2 : ℝ) ∉ mixed.kappa := by
  intro h
  apply h.2
  refine ⟨⟨mixed_two_mem, ?_⟩, ?_⟩
  · intro s hs
    change s ∈ Set.Icc (0 : ℝ) 1 ∪ {2} at hs
    rcases hs with hs | hs
    · linarith [hs.2]
    · simp only [Set.mem_singleton_iff] at hs
      linarith
  · intro hld
    obtain ⟨s, hs, hslo, hshi⟩ := (mixed.isLeftDense_iff mixed_two_mem).mp hld 1 (by norm_num)
    change s ∈ Set.Icc (0 : ℝ) 1 ∪ {2} at hs
    rcases hs with hs | hs
    · linarith [hs.2]
    · simp only [Set.mem_singleton_iff] at hs
      linarith

private theorem mixed_one_mem_kappa_two : (1 : ℝ) ∈ kappaN mixed 2 := by
  have hκ : (1 : ℝ) ∈ mixed.kappa :=
    mixed.mem_kappa_of_lt mixed_one_mem mixed_two_mem (by norm_num)
  rw [kappaN_succ, kappaN_one]
  refine ⟨hκ, fun ⟨_, hncl⟩ ↦ ?_⟩
  have hcl : (1 : ℝ) ∈ closure ((mixed : Set ℝ) ∩ Set.Iio 1) :=
    mem_closure_iff_nhdsWithin_neBot.mpr
      ((mixed.isLeftDense_iff_nhdsWithin_Iio_neBot mixed_one_mem).mp mixed_one_leftDense)
  have hsub : (mixed : Set ℝ) ∩ Set.Iio 1 ⊆ mixed.kappa ∩ Set.Iio 1 :=
    fun _ hx ↦ ⟨mixed.mem_kappa_of_lt hx.1 mixed_one_mem hx.2, hx.2⟩
  exact hncl (closure_mono hsub hcl)

example : ¬(∀ t ∈ kappaN mixed 2, mixed.σ t ∈ mixed.kappa) := by
  intro hσ
  have h := hσ 1 mixed_one_mem_kappa_two
  rw [mixed_sigma_one] at h
  exact mixed_two_not_kappa h

private theorem crd_id (T : TimeScale) : T.IsCrdDelta (fun t : ℝ ↦ t) := by
  refine ⟨fun t _ ↦ (T.hasDeltaDerivAt_id t).deltaDifferentiableAt, fun t ht ↦ ?_⟩
  apply (isRdContinuousAt_const T (1 : ℝ) t).congr_kappa ht
  intro s hs
  exact ((T.hasDeltaDerivAt_id s).deltaDeriv_eq hs).symm

example : mixed.IsCrdDelta (fun t ↦ t * t) :=
  (crd_id mixed).mul (crd_id mixed)

-- Product closure must not require a jump-preservation hypothesis.
example (T : TimeScale) {f g : ℝ → ℂ}
    (hf : T.IsCrdDelta f) (hg : T.IsCrdDelta g) :
    T.IsCrdDelta (fun t ↦ f t * g t) :=
  hf.mul hg

-- Transfer to the first truncation still requires jump preservation.
example (T : TimeScale) {f : ℝ → ℂ} (hf : T.IsCrdDelta f)
    (hκ : (kappaN T 1).Nonempty)
    (hσ : ∀ t ∈ kappaN T 2, T.σ t ∈ T.kappa) :
    (T.kappaScale 1 hκ).IsCrdDelta f :=
  hf.kappaScale hκ hσ

example (hκ : (kappaN reals 1).Nonempty) :
    (reals.kappaScale 1 hκ).IsCrdDelta (fun t : ℝ ↦ t) :=
  (crd_id reals).kappaScale hκ (by intro t _; simp)

-- Constant and linear closure should work for arbitrary real normed spaces.
example (T : TimeScale) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) : T.IsCrdDelta (fun _ ↦ c) :=
  T.isCrdDelta_const c

example (T : TimeScale) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : T.IsCrdDelta f) (hg : T.IsCrdDelta g) (a : ℝ) :
    T.IsCrdDelta (fun t ↦ a • (f t - g t)) :=
  (hf.sub hg).const_smul a

example (T : TimeScale) {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {f : ℝ → A} (hf : T.IsCrdDelta f) (c : A) :
    T.IsCrdDelta (fun t ↦ c * f t) :=
  hf.const_mul c

example : reals.IsCrdDelta (fun _ ↦ (2 : ℂ) * (3 : ℂ)) :=
  (reals.isCrdDelta_const (2 : ℂ)).mul (reals.isCrdDelta_const (3 : ℂ))

-- Both terminal-value theorems must work on arbitrary time scales without hσ.
example (T : TimeScale) {p f : ℝ → ℂ} (hp : T.IsRegressive p)
    (hf : T.IsRdContinuous f) {b : ℝ} (hb : b ∈ T) (y : ℂ) :
    T.IsCrdDelta (T.variationOfConstantsBackward p f b y) :=
  T.isCrdDelta_variationOfConstantsBackward hp hf hb y

example (T : TimeScale) {p f : ℝ → ℝ} (hp : T.IsRegressive p)
    (hf : T.IsRdContinuous f) {b : ℝ} (hb : b ∈ T) (y : ℝ) :
    T.IsCrdDelta (T.variationOfConstantsBackwardReal p f b y) :=
  T.isCrdDelta_variationOfConstantsBackwardReal hp hf hb y

example : reals.IsCrdDelta (reals.variationOfConstantsBackwardReal 0 0 0 1) :=
  reals.isCrdDelta_variationOfConstantsBackwardReal
    (isRegressive_zero reals) (isRdContinuous_const reals 0) (mem_reals 0) 1
