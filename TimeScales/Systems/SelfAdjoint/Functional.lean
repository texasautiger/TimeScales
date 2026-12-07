/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.SelfAdjoint.Picone
public import TimeScales.SelfAdjoint.Disconjugacy

/-!
# The quadratic functional (Bohner & Peterson, §5.3, Definition 5.52)

## Main definitions

* `TimeScale.Systems.IsPiecewiseC1rdM T u u' a c`: `u ∈ C¹_prd([a, c])` with derivative `u'`.
* `TimeScale.Systems.IsAdmissibleM T a b u u'`: `u ∈ C¹_prd([a, b])` with `u(a) = u(b) = 0`.
* `TimeScale.Systems.quadFunctionalM T P Q a b u u'`: `ℱ(u) = ∫_a^b {(u^Δ)* P u^Δ - (u^σ)* Q u^σ} Δt`.
* `TimeScale.Systems.IsPosDefFunctional T P Q a b` (Definition 5.52): `ℱ > 0`.

## Main statements

* `TimeScale.Systems.picone_integral`: the integrated form of Picone's identity on an interval where `X` is
  invertible, for `u ∈ C¹_prd`.

## Implementation notes

Vectors in `𝕂ⁿ` are column matrices `Matrix n Unit 𝕂`, so that the matrix calculus of the
previous files applies; the integrand of `ℱ` is the real part of the `1 × 1` matrix
`(u^Δ)* P u^Δ - (u^σ)* Q u^σ` (which is real for Hermitian `P`, `Q`). As in Chapter 4, a function
in `C¹_prd` is given together with its derivative `u'`.
-/

@[expose] public section
open Set Filter Topology Matrix MeasureTheory
open scoped ComplexOrder

namespace TimeScale.Systems

open TimeScale TimeScale.SelfAdjoint

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale} {t : ℝ}
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {P Q : ℝ → Matrix n n 𝕂}

section Defs

variable (T)

/-- `u ∈ C¹_prd([a, c])` with (piecewise) derivative `u'`: on each interval of a finite partition
of `[a, c]` by points of `T`, `u` agrees with a `C¹_rd` function whose derivative is `u'`. -/
def IsPiecewiseC1rdM (u u' : ℝ → Matrix n Unit 𝕂) (a c : ℝ) : Prop :=
  ∃ (N : ℕ) (τ : ℕ → ℝ) (v v' : ℕ → ℝ → Matrix n Unit 𝕂), τ 0 = a ∧ τ N = c ∧
    (∀ i ≤ N, τ i ∈ T) ∧ (∀ i < N, τ i ≤ τ (i + 1)) ∧
    ∀ i < N, T.IsRdContinuous (v' i) ∧ (∀ t ∈ T.kappa, HasMDerivAt T (v i) (v' i t) t) ∧
      (∀ t ∈ T, τ i ≤ t → t ≤ τ (i + 1) → u t = v i t) ∧
      (∀ t ∈ T, τ i ≤ t → t < τ (i + 1) → u' t = v' i t)

/-- The admissible class: `u ∈ C¹_prd([a, b])` with `u(a) = u(b) = 0`. -/
def IsAdmissibleM (a b : ℝ) (u u' : ℝ → Matrix n Unit 𝕂) : Prop :=
  IsPiecewiseC1rdM T u u' a b ∧ u a = 0 ∧ u b = 0

/-- The integrand `(u^Δ)* P u^Δ - (u^σ)* Q u^σ` of `ℱ` (its real part). -/
noncomputable def quadIntegrand (P Q : ℝ → Matrix n n 𝕂) (u u' : ℝ → Matrix n Unit 𝕂) (t : ℝ) :
    ℝ :=
  RCLike.re (((u' t)ᴴ * P t * u' t - (u (T.σ t))ᴴ * Q t * u (T.σ t)) () ())

/-- The quadratic functional `ℱ(u) = ∫_a^b {(u^Δ)* P u^Δ - (u^σ)* Q u^σ}(t) Δt`. -/
noncomputable def quadFunctionalM (P Q : ℝ → Matrix n n 𝕂) (a b : ℝ)
    (u u' : ℝ → Matrix n Unit 𝕂) : ℝ :=
  T.deltaIntegral (quadIntegrand T P Q u u') a b

/-- **Definition 5.52.** `ℱ` is positive definite: `ℱ(u) ≥ 0` for every admissible `u`, with
equality only for `u = 0`. -/
def IsPosDefFunctional (P Q : ℝ → Matrix n n 𝕂) (a b : ℝ) : Prop :=
  ∀ u u', IsAdmissibleM T a b u u' →
    0 ≤ quadFunctionalM T P Q a b u u' ∧
      (quadFunctionalM T P Q a b u u' = 0 → ∀ t ∈ T, a ≤ t → t ≤ b → u t = 0)

end Defs

/-! ### Partitions -/

section Partition

theorem clamp_mem {c e x : ℝ} (hc : c ∈ T) (he : e ∈ T) (hx : x ∈ T) :
    max c (min x e) ∈ T := by
  rcases max_choice c (min x e) with h | h <;> rw [h]
  · exact hc
  · rcases min_choice x e with h' | h' <;> rw [h']
    · exact hx
    · exact he

/-- A `C¹_prd` function on `[a, b]` is `C¹_prd` on every subinterval `[c, e]`. -/
theorem IsPiecewiseC1rdM.restrict {u u' : ℝ → Matrix n Unit 𝕂} {a b c e : ℝ}
    (h : IsPiecewiseC1rdM T u u' a b) (hc : c ∈ T) (he : e ∈ T) (hac : a ≤ c) (hce : c ≤ e)
    (heb : e ≤ b) : IsPiecewiseC1rdM T u u' c e := by
  classical
  obtain ⟨N, τ, v, v', h0, hN, hT, hmono, hp⟩ := h
  set τ' : ℕ → ℝ := fun k ↦ max c (min (τ k) e) with hτ'
  refine ⟨N, τ', fun i ↦ if τ' i < τ' (i + 1) then v i else fun _ ↦ u (τ' i),
    fun i ↦ if τ' i < τ' (i + 1) then v' i else fun _ ↦ 0, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [τ', h0, min_eq_left (hac.trans hce), max_eq_left hac]
  · simp only [τ', hN, min_eq_right heb, max_eq_right hce]
  · exact fun i hi ↦ clamp_mem hc he (hT i hi)
  · exact fun i hi ↦ max_le_max le_rfl (min_le_min (hmono i hi) le_rfl)
  · intro i hi
    obtain ⟨hrd, hd, huv, hu'v⟩ := hp i hi
    by_cases hlt : τ' i < τ' (i + 1)
    · simp only [hlt, ite_true]
      have h1 : τ i ≤ τ' i := le_max_of_le_right (le_min le_rfl (by
        by_contra hh
        rw [not_le] at hh
        have : τ' i = e := by
          simp only [τ', min_eq_right hh.le, max_eq_right hce]
        have : τ' (i + 1) ≤ e := max_le hce (min_le_right _ _)
        linarith))
      have h2 : τ' (i + 1) ≤ τ (i + 1) := by
        have : c < τ' (i + 1) := lt_of_le_of_lt (le_max_left _ _) hlt
        simp only [τ'] at this ⊢
        rw [max_eq_right (lt_max_iff.mp this |>.resolve_left (lt_irrefl c)).le]
        exact min_le_left _ _
      exact ⟨hrd, hd, fun t ht h1' h2' ↦ huv t ht (h1.trans h1') (h2'.trans h2),
        fun t ht h1' h2' ↦ hu'v t ht (h1.trans h1') (h2'.trans_le h2)⟩
    · simp only [hlt, ite_false]
      have heq : τ' (i + 1) = τ' i :=
        le_antisymm (not_lt.mp hlt) (max_le_max le_rfl (min_le_min (hmono i hi) le_rfl))
      refine ⟨isRdContinuous_const T _, fun t _ ↦ hasMDerivAt_const _, fun t _ h1 h2 ↦ ?_,
        fun t _ h1 h2 ↦ absurd (h1.trans_lt (h2.trans_le heq.le)) (lt_irrefl _)⟩
      rw [le_antisymm (h2.trans heq.le) h1]

/-- Telescoping a `Δ`-integral over a partition. -/
theorem deltaIntegral_telescope {g G : ℝ → ℝ} {N : ℕ} {τ : ℕ → ℝ}
    (hmono : ∀ i < N, τ i ≤ τ (i + 1))
    (h : ∀ i < N, IntegrableOn g (Ico (τ i) (τ (i + 1))) T.deltaMeasure ∧
      T.deltaIntegral g (τ i) (τ (i + 1)) = G (τ (i + 1)) - G (τ i)) :
    IntegrableOn g (Ico (τ 0) (τ N)) T.deltaMeasure ∧
      T.deltaIntegral g (τ 0) (τ N) = G (τ N) - G (τ 0) := by
  suffices ∀ k ≤ N, τ 0 ≤ τ k ∧ IntegrableOn g (Ico (τ 0) (τ k)) T.deltaMeasure ∧
      T.deltaIntegral g (τ 0) (τ k) = G (τ k) - G (τ 0) from
    (this N le_rfl).2
  intro k hk
  induction k with
  | zero => simp [T.deltaIntegral_self]
  | succ k ih =>
    obtain ⟨h0k, hi, he⟩ := ih (by omega)
    obtain ⟨hi', he'⟩ := h k (by omega)
    obtain ⟨hi'', he''⟩ := deltaIntegral_add_adjacent_of_integrableOn h0k (hmono k (by omega))
      hi hi'
    refine ⟨h0k.trans (hmono k (by omega)), hi'', ?_⟩
    rw [← he'', he, he']
    ring

end Partition

/-! ### Helpers -/

section Helpers

theorem _root_.ContinuousWithinAt.matrix_inv' {A : ℝ → Matrix n n 𝕂} {s : Set ℝ}
    (h : ContinuousWithinAt A s t) (hu : IsUnit (A t)) :
    ContinuousWithinAt (fun r ↦ (A r)⁻¹) s t := by
  have hdet : (A t).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hc : ContinuousAt Inv.inv (A t) := continuousAt_matrix_inv _ (by
    have : (Ring.inverse : 𝕂 → 𝕂) = Inv.inv := Ring.inverse_eq_inv'
    rw [this]
    exact continuousAt_inv₀ hdet)
  exact hc.comp_continuousWithinAt h

theorem continuous_reEntry : Continuous (fun M : Matrix Unit Unit 𝕂 ↦ RCLike.re (M () ())) :=
  RCLike.continuous_re.comp ((continuous_apply ()).comp (continuous_apply ()))

theorem HasMDerivAt.re_entry {F : ℝ → Matrix Unit Unit 𝕂} {A : Matrix Unit Unit 𝕂}
    (h : HasMDerivAt T F A t) :
    T.HasDeltaDerivAt (fun s ↦ RCLike.re (F s () ())) (RCLike.re (A () ())) t := by
  have h' := (h () ()).clm_comp (RCLike.reCLM (K := 𝕂))
  simpa using h'

theorem continuousOn_of_hasMDerivAt_kappa {m k : Type*} [Fintype m] [Fintype k]
    {v : ℝ → Matrix m k 𝕂} {v' : ℝ → Matrix m k 𝕂}
    (hd : ∀ t ∈ T.kappa, HasMDerivAt T v (v' t) t) : ContinuousOn v (T : Set ℝ) := by
  intro t ht
  refine continuousWithinAt_pi.mpr fun i ↦ continuousWithinAt_pi.mpr fun j ↦ ?_
  exact T.continuousOn_of_hasDeltaDerivAt (fun s hs ↦ hd s hs i j) t ht

theorem _root_.TimeScale.IsRdContinuous.conjTranspose' {m k : Type*} {A : ℝ → Matrix m k 𝕂}
    (h : T.IsRdContinuous A) : T.IsRdContinuous (fun t ↦ (A t)ᴴ) :=
  h.comp_continuous (h := fun M : Matrix m k 𝕂 ↦ Mᴴ) continuous_id.matrix_conjTranspose

theorem _root_.TimeScale.IsRdContinuous.reEntry {A : ℝ → Matrix Unit Unit 𝕂}
    (h : T.IsRdContinuous A) : T.IsRdContinuous (fun t ↦ RCLike.re (A t () ())) :=
  h.comp_continuous (h := fun M : Matrix Unit Unit 𝕂 ↦ RCLike.re (M () ())) continuous_reEntry

/-- `(X⁻¹ u)^Δ = (X^σ)⁻¹ P⁻¹ (P u^Δ - Z u)` with `Z = P X^Δ X⁻¹`. -/
theorem hasMDerivAt_inv_mul (hyp : SAHyp T P Q) {X : ℝ → Matrix n n 𝕂} {m : Type*} [Fintype m]
    (hX : IsInMD T P X) (ht : t ∈ T.kappa) (hU₁ : IsUnit (X t)) (hU₂ : IsUnit (X (T.σ t)))
    {u : ℝ → Matrix n m 𝕂} {u' : Matrix n m 𝕂} (hu : HasMDerivAt T u u' t) :
    HasMDerivAt T (fun s ↦ (X s)⁻¹ * u s)
      ((X (T.σ t))⁻¹ * ((P t)⁻¹ * (P t * u' - quasi T P X t * (X t)⁻¹ * u t))) t := by
  have h := ((hX.hasMDerivAt ht).inv ht hU₁ hU₂).mul hu (T.kappa_subset ht)
  convert h using 1
  have hPu := (isUnit_iff_isUnit_det _).mp (hyp.isUnit_P t (T.kappa_subset ht))
  simp only [quasi, Matrix.mul_sub, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left (h := hPu),
    Matrix.neg_mul]
  abel

end Helpers

/-! ### The integrated Picone identity -/

section PiconeIntegral

variable {X Y : ℝ → Matrix n n 𝕂}

/-- The function differentiated in Picone's identity (real part). -/
noncomputable def piconeG (T : TimeScale) (P : ℝ → Matrix n n 𝕂) (X Y : ℝ → Matrix n n 𝕂)
    (u : ℝ → Matrix n Unit 𝕂) (α : Matrix n Unit 𝕂) (t : ℝ) : ℝ :=
  RCLike.re (((u t)ᴴ * (quasi T P X t * (X t)⁻¹ * u t) + αᴴ * ((X t)⁻¹ * u t) +
    ((X t)⁻¹ * u t)ᴴ * α - αᴴ * ((X t)⁻¹ * Y t) * α) () ())

/-- `z = P u^Δ - Z u - (X⁻¹)* α`. -/
noncomputable def piconeZ (T : TimeScale) (P : ℝ → Matrix n n 𝕂) (X : ℝ → Matrix n n 𝕂)
    (u u' : ℝ → Matrix n Unit 𝕂) (α : Matrix n Unit 𝕂) (t : ℝ) : Matrix n Unit 𝕂 :=
  P t * u' t - quasi T P X t * (X t)⁻¹ * u t - ((X t)⁻¹)ᴴ * α

/-- The remainder `z* D z` in Picone's identity (real part), `D = X (X^σ)⁻¹ P⁻¹`. -/
noncomputable def piconeRem (T : TimeScale) (P : ℝ → Matrix n n 𝕂) (X : ℝ → Matrix n n 𝕂)
    (u u' : ℝ → Matrix n Unit 𝕂) (α : Matrix n Unit 𝕂) (t : ℝ) : ℝ :=
  RCLike.re (((piconeZ T P X u u' α t)ᴴ * (X t * (X (T.σ t))⁻¹ * (P t)⁻¹) *
    piconeZ T P X u u' α t) () ())

/-- Picone's identity integrated over one smooth piece `[s, e']` of `[c, e]`: the remainder agrees
on `[s, e')` with an rd-continuous function, and the integral identity holds. -/
theorem picone_piece (hyp : SAHyp T P Q) (hX : IsPrepared T P Q X) (hY : IsInMD T P Y)
    {c e : ℝ} (hc : c ∈ T) (he : e ∈ T.kappa) (hce : c ≤ e)
    (hU : ∀ t ∈ T, c ≤ t → t ≤ e → IsUnit (X t))
    (hW : ∀ t ∈ T, c ≤ t → t < e → wronskianM T P X Y t = 1)
    {s e' : ℝ} (hs : s ∈ T) (he' : e' ∈ T) (hcs : c ≤ s) (hse : s ≤ e') (he'e : e' ≤ e)
    {v v' : ℝ → Matrix n Unit 𝕂} (hrd : T.IsRdContinuous v')
    (hd : ∀ t ∈ T.kappa, HasMDerivAt T v (v' t) t) (α : Matrix n Unit 𝕂) :
    ∃ R : ℝ → ℝ, T.IsRdContinuous R ∧
      (∀ t ∈ T, s ≤ t → t < e' → R t = piconeRem T P X v v' α t) ∧
      T.IsRdContinuous (quadIntegrand T P Q v v') ∧
      T.deltaIntegral (fun t ↦ quadIntegrand T P Q v v' t - R t) s e' =
        piconeG T P X Y v α e' - piconeG T P X Y v α s := by
  have heT := T.kappa_subset he
  have hcT : ∀ t ∈ T, max c (min t e) ∈ T := fun t ht ↦ clamp_mem hc heT ht
  have hcI : ∀ t, c ≤ max c (min t e) ∧ max c (min t e) ≤ e := fun t ↦
    ⟨le_max_left _ _, max_le hce (min_le_right _ _)⟩
  have hcl : ∀ t, c ≤ t → t ≤ e → max c (min t e) = t := fun t h1 h2 ↦ by
    rw [min_eq_left h2, max_eq_right h1]
  have hκ : ∀ t ∈ T, t ≤ e → t ∈ T.kappa := fun t ht h ↦ mem_kappa_of_le' ht he h
  have hclc : Continuous (fun t : ℝ ↦ max c (min t e)) := by fun_prop
  -- clamped `X`, `X⁻¹` and `P X^Δ`
  set Xc : ℝ → Matrix n n 𝕂 := fun t ↦ X (max c (min t e)) with hXc_def
  set qc : ℝ → Matrix n n 𝕂 := fun t ↦ quasi T P X (max c (min t e)) with hqc_def
  have hXc : ContinuousOn Xc (T : Set ℝ) :=
    hX.1.1.continuousOn.comp hclc.continuousOn (fun t ht ↦ hcT t ht)
  have hXci : ContinuousOn (fun t ↦ (Xc t)⁻¹) (T : Set ℝ) := fun t ht ↦
    (hXc t ht).matrix_inv' (hU _ (hcT t ht) (hcI t).1 (hcI t).2)
  have hqc : ContinuousOn qc (T : Set ℝ) :=
    hX.1.1.continuousOn_quasi.comp hclc.continuousOn
      (fun t ht ↦ hκ _ (hcT t ht) (hcI t).2)
  have hqcT : ContinuousOn qc (T : Set ℝ) := hqc
  have hXc_rd := IsRdContinuous.of_continuousOn hXc
  have hXci_rd := IsRdContinuous.of_continuousOn hXci
  have hqc_rd := IsRdContinuous.of_continuousOn hqcT
  have hvc := continuousOn_of_hasMDerivAt_kappa hd
  have hv_rd := IsRdContinuous.of_continuousOn hvc
  -- the rd-continuous representative of the remainder
  set zc : ℝ → Matrix n Unit 𝕂 := fun t ↦
    P t * v' t - qc t * (Xc t)⁻¹ * v t - ((Xc t)⁻¹)ᴴ * α with hzc_def
  have hzc : T.IsRdContinuous zc :=
    ((hyp.rdContinuous_P.matrix_mul hrd).sub ((hqc_rd.matrix_mul hXci_rd).matrix_mul hv_rd)).sub
      (hXci_rd.conjTranspose'.matrix_mul (isRdContinuous_const T α))
  set R : ℝ → ℝ := fun t ↦ RCLike.re (((zc t)ᴴ * (Xc t * (Xc (T.σ t))⁻¹ * (P t)⁻¹) * zc t) () ())
    with hR_def
  have hR : T.IsRdContinuous R :=
    (((hzc.conjTranspose'.matrix_mul ((hXc_rd.matrix_mul hXci_rd.sigmaComp).matrix_mul
      hyp.rdContinuous_inv_P)).matrix_mul hzc)).reEntry
  have hF : T.IsRdContinuous (quadIntegrand T P Q v v') :=
    (((hrd.conjTranspose'.matrix_mul hyp.rdContinuous_P).matrix_mul hrd).sub
      ((hv_rd.sigmaComp.conjTranspose'.matrix_mul hyp.rdContinuous_Q).matrix_mul
        hv_rd.sigmaComp)).reEntry
  -- agreement on `[s, e')`
  have hRe : ∀ t ∈ T, s ≤ t → t < e' → R t = piconeRem T P X v v' α t := by
    intro t ht h1 h2
    have hσ : T.σ t ≤ e := (T.sigma_le_of_lt he' h2).trans he'e
    simp only [R, zc, Xc, qc, piconeRem, piconeZ, sigmaComp]
    rw [hcl t (hcs.trans h1) (h2.le.trans he'e), hcl _ ((hcs.trans h1).trans (T.le_sigma t)) hσ]
  refine ⟨R, hR, hRe, hF, ?_⟩
  -- the fundamental theorem of calculus
  refine deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico (hF.sub hR) hs he' hse
    (fun r hr h1 h2 ↦ ?_) ?_
  · have hrT := hr
    have hrκ : r ∈ T.kappa := hκ r hr ((h2.trans_le he'e).le)
    have hσ : T.σ r ≤ e' := T.sigma_le_of_lt he' h2
    have hr2 : r ∈ kappa2 T := ⟨hrκ, hκ _ (T.sigma_mem hr) (hσ.trans he'e)⟩
    have hP := picone hyp hX hY hr2 (hU r hr (hcs.trans h1) (h2.le.trans he'e))
      (hU _ (T.sigma_mem hr) ((hcs.trans h1).trans (T.le_sigma r)) (hσ.trans he'e))
      (hW r hr (hcs.trans h1) (h2.trans_le he'e)) (hd r hrκ) α
    have h := hP.re_entry
    convert h using 1
    · rfl
    · rw [hRe r hr h1 h2]
      simp only [quadIntegrand, piconeRem, piconeZ, Matrix.sub_apply, map_sub]
  · have he'κ := hκ e' he' he'e
    have hXe := (hX.1.1.continuousOn e' he')
    have hXie := hXe.matrix_inv' (hU e' he' (hcs.trans hse) he'e)
    have hqe := continuousWithinAt_of_continuousOn_kappa hX.1.1.continuousOn_quasi he'
    have hYe := hY.continuousOn e' he'
    have hve := hvc e' he'
    have hα : ContinuousWithinAt (fun _ : ℝ ↦ α) (T : Set ℝ) e' := continuousWithinAt_const
    refine continuous_reEntry.continuousAt.comp_continuousWithinAt ?_
    exact ((((hve.conjTranspose'.matrix_mul' ((hqe.matrix_mul' hXie).matrix_mul' hve)).add
      (continuousWithinAt_const.matrix_mul' (hXie.matrix_mul' hve))).add
      ((hXie.matrix_mul' hve).conjTranspose'.matrix_mul' hα)).sub
      ((continuousWithinAt_const.matrix_mul' (hXie.matrix_mul' hYe)).matrix_mul' hα))

/-! #### Quadratic forms -/

theorem quad_entry_eq (D : Matrix n n 𝕂) (z : Matrix n Unit 𝕂) :
    (zᴴ * D * z) () () = star (fun i ↦ z i ()) ⬝ᵥ D *ᵥ (fun i ↦ z i ()) := by
  simp only [Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem re_quad_nonneg {D : Matrix n n 𝕂} (hD : D.PosSemidef) (z : Matrix n Unit 𝕂) :
    0 ≤ RCLike.re ((zᴴ * D * z) () ()) := by
  rw [quad_entry_eq]
  exact (RCLike.nonneg_iff.mp (hD.dotProduct_mulVec_nonneg _)).1

theorem eq_zero_of_re_quad_eq_zero {D : Matrix n n 𝕂} (hD : D.PosSemidef) (hu : IsUnit D)
    {z : Matrix n Unit 𝕂} (h : RCLike.re ((zᴴ * D * z) () ()) = 0) : z = 0 := by
  rw [quad_entry_eq] at h
  have h0 : star (fun i ↦ z i ()) ⬝ᵥ D *ᵥ (fun i ↦ z i ()) = 0 := by
    have hnn := RCLike.nonneg_iff.mp (hD.dotProduct_mulVec_nonneg (fun i ↦ z i ()))
    exact RCLike.ext (by simpa using h) (by simpa using hnn.2)
  have hDz := (hD.dotProduct_mulVec_zero_iff).mp h0
  have hz : (fun i ↦ z i ()) = 0 := by
    have hinj := mulVec_injective_of_isUnit hu
    exact hinj (by rw [hDz, mulVec_zero])
  ext i j
  exact congrFun hz i

/-! #### Pieces -/

theorem mono_of_step {N : ℕ} {τ : ℕ → ℝ} (hmono : ∀ i < N, τ i ≤ τ (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ N) : τ i ≤ τ j := by
  induction j with
  | zero => rw [Nat.le_zero.mp hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hmono j (by omega))
    · rw [le_antisymm hij h]

theorem exists_piece {N : ℕ} {τ : ℕ → ℝ} (hmono : ∀ i < N, τ i ≤ τ (i + 1)) (hN : 0 < N)
    {t : ℝ} (h0 : τ 0 ≤ t) (h1 : t ≤ τ N) : ∃ i < N, τ i ≤ t ∧ t ≤ τ (i + 1) := by
  classical
  have hex : ∃ k, t ≤ τ k ∧ k ≤ N := ⟨N, h1, le_rfl⟩
  obtain ⟨hk1, hk2⟩ := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hk0 | hkpos
  · refine ⟨0, hN, h0, ?_⟩
    rw [hk0] at hk1
    exact hk1.trans (hmono 0 hN)
  · refine ⟨Nat.find hex - 1, by omega, ?_, by rw [Nat.sub_add_cancel hkpos]; exact hk1⟩
    have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    simp only [not_and_or, not_le] at hmin
    rcases hmin with h | h
    · exact h.le
    · omega

variable (T) in
theorem IsPiecewiseC1rdM.data {u u' : ℝ → Matrix n Unit 𝕂} {a c : ℝ}
    (h : IsPiecewiseC1rdM T u u' a c) :
    ∃ (N : ℕ) (τ : ℕ → ℝ) (v v' : ℕ → ℝ → Matrix n Unit 𝕂), τ 0 = a ∧ τ N = c ∧
      (∀ i ≤ N, τ i ∈ T) ∧ (∀ i < N, τ i ≤ τ (i + 1)) ∧ (∀ i ≤ N, a ≤ τ i ∧ τ i ≤ c) ∧
      ∀ i < N, T.IsRdContinuous (v' i) ∧ (∀ t ∈ T.kappa, HasMDerivAt T (v i) (v' i t) t) ∧
        (∀ t ∈ T, τ i ≤ t → t ≤ τ (i + 1) → u t = v i t) ∧
        (∀ t ∈ T, τ i ≤ t → t < τ (i + 1) → u' t = v' i t) := by
  obtain ⟨N, τ, v, v', h0, hN, hT, hmono, hp⟩ := h
  exact ⟨N, τ, v, v', h0, hN, hT, hmono, fun k hk ↦
    ⟨h0 ▸ mono_of_step hmono (Nat.zero_le k) hk, hN ▸ mono_of_step hmono hk le_rfl⟩, hp⟩

theorem integrableOn_partition {g : ℝ → ℝ} {N : ℕ} {τ : ℕ → ℝ}
    (hmono : ∀ i < N, τ i ≤ τ (i + 1))
    (h : ∀ i < N, IntegrableOn g (Ico (τ i) (τ (i + 1))) T.deltaMeasure) :
    IntegrableOn g (Ico (τ 0) (τ N)) T.deltaMeasure := by
  suffices ∀ k ≤ N, IntegrableOn g (Ico (τ 0) (τ k)) T.deltaMeasure from this N le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have h0k := mono_of_step hmono (Nat.zero_le k) (by omega : k ≤ N)
    rw [← Ico_union_Ico_eq_Ico h0k (hmono k (by omega))]
    exact (ih (by omega)).union (h k (by omega))

theorem deltaIntegral_sub' {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ico a b) T.deltaMeasure) (hg : IntegrableOn g (Ico a b) T.deltaMeasure) :
    T.deltaIntegral (fun t ↦ f t - g t) a b = T.deltaIntegral f a b - T.deltaIntegral g a b := by
  rw [T.deltaIntegral_of_le (fun t ↦ f t - g t) hab, T.deltaIntegral_of_le f hab,
    T.deltaIntegral_of_le g hab]
  exact integral_sub hf hg

/-- A matrix function with zero derivative on `[s, t)` takes the same value at `s` and `t`. -/
theorem eq_of_hasMDerivAt_zero_Ico {m k : Type*} [Fintype m] [Fintype k] {F : ℝ → Matrix m k 𝕂}
    {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) (hst : s ≤ t)
    (hF : ∀ r ∈ T, s ≤ r → r < t → HasMDerivAt T F 0 r)
    (hc : ContinuousWithinAt F (T : Set ℝ) t) : F t = F s := by
  ext i j
  have h := T.norm_sub_le_of_hasDeltaDerivAt (f := fun r ↦ F r i j) (M := 0) hs ht hst
    (fun r hr h1 h2 ↦ ⟨0, hF r hr h1 h2 i j, by simp⟩)
    (fun _ ↦ continuousWithinAt_entry hc i j)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-- **Picone's identity, integrated** over `[c, e]` for `u ∈ C¹_prd([c, e])`, where `X` is
invertible on `[c, e]` and `W(X, Y) = I` on `[c, e)`:
`ℱ_c^e(u) = G(e) - G(c) + ∫_c^e z* D z Δt`. -/
theorem picone_integral (hyp : SAHyp T P Q) (hX : IsPrepared T P Q X) (hY : IsInMD T P Y)
    {c e : ℝ} (hc : c ∈ T) (he : e ∈ T.kappa) (hce : c ≤ e)
    (hU : ∀ t ∈ T, c ≤ t → t ≤ e → IsUnit (X t))
    (hW : ∀ t ∈ T, c ≤ t → t < e → wronskianM T P X Y t = 1)
    {u u' : ℝ → Matrix n Unit 𝕂} (hu : IsPiecewiseC1rdM T u u' c e) (α : Matrix n Unit 𝕂) :
    IntegrableOn (quadIntegrand T P Q u u') (Ico c e) T.deltaMeasure ∧
    IntegrableOn (piconeRem T P X u u' α) (Ico c e) T.deltaMeasure ∧
    T.deltaIntegral (quadIntegrand T P Q u u') c e =
      piconeG T P X Y u α e - piconeG T P X Y u α c +
        T.deltaIntegral (piconeRem T P X u u' α) c e := by
  obtain ⟨N, τ, v, v', h0, hN, hT, hmono, hI, hp⟩ := hu.data T
  have hpiece : ∀ i < N,
      IntegrableOn (quadIntegrand T P Q u u') (Ico (τ i) (τ (i + 1))) T.deltaMeasure ∧
      IntegrableOn (piconeRem T P X u u' α) (Ico (τ i) (τ (i + 1))) T.deltaMeasure ∧
      T.deltaIntegral (fun t ↦ quadIntegrand T P Q u u' t - piconeRem T P X u u' α t)
        (τ i) (τ (i + 1)) = piconeG T P X Y u α (τ (i + 1)) - piconeG T P X Y u α (τ i) := by
    intro i hi
    obtain ⟨hrd, hd, huv, hu'v⟩ := hp i hi
    have hs := hT i hi.le
    have he' := hT (i + 1) hi
    have hse := hmono i hi
    obtain ⟨R, hR, hRe, hF, hFTC⟩ := picone_piece hyp hX hY hc he hce hU hW hs he'
      (hI i hi.le).1 hse (hI (i + 1) hi).2 hrd hd α
    have hqe : ∀ t ∈ T, τ i ≤ t → t < τ (i + 1) →
        quadIntegrand T P Q u u' t = quadIntegrand T P Q (v i) (v' i) t := by
      intro t ht h1 h2
      simp only [quadIntegrand]
      rw [hu'v t ht h1 h2, huv _ (T.sigma_mem ht) (h1.trans (T.le_sigma t))
        (T.sigma_le_of_lt he' h2)]
    have hre : ∀ t ∈ T, τ i ≤ t → t < τ (i + 1) → piconeRem T P X u u' α t = R t := by
      intro t ht h1 h2
      rw [hRe t ht h1 h2]
      simp only [piconeRem, piconeZ]
      rw [hu'v t ht h1 h2, huv t ht h1 h2.le]
    obtain ⟨iF, eF⟩ := deltaIntegral_congr_Ico_ae (f := quadIntegrand T P Q u u') hs he' hse hF
      measure_empty (fun t ht h1 h2 _ ↦ hqe t ht h1 h2)
    obtain ⟨iR, eR⟩ := deltaIntegral_congr_Ico_ae (f := piconeRem T P X u u' α) hs he' hse hR
      measure_empty (fun t ht h1 h2 _ ↦ hre t ht h1 h2)
    refine ⟨iF, iR, ?_⟩
    rw [deltaIntegral_sub' hse iF iR, eF, eR, ← T.deltaIntegral_sub hF hR hs he', hFTC]
    simp only [piconeG]
    rw [huv _ he' hse le_rfl, huv _ hs le_rfl hse]
  have hall := deltaIntegral_telescope
    (g := fun t ↦ quadIntegrand T P Q u u' t - piconeRem T P X u u' α t)
    (G := piconeG T P X Y u α) hmono
    (fun i hi ↦ ⟨((hpiece i hi).1.sub (hpiece i hi).2.1), (hpiece i hi).2.2⟩)
  have iF := integrableOn_partition hmono (fun i hi ↦ (hpiece i hi).1)
  have iR := integrableOn_partition hmono (fun i hi ↦ (hpiece i hi).2.1)
  rw [h0, hN] at hall iF iR
  refine ⟨iF, iR, ?_⟩
  rw [← hall.2, deltaIntegral_sub' hce iF iR]
  ring

/-- If the remainder `z* D z` (with `α = 0`) vanishes a.e. on `[c, e)` and `D ≥ 0`, then `X⁻¹ u` is
constant on `[c, e]`. -/
theorem picone_rem_zero (hyp : SAHyp T P Q) (hX : IsPrepared T P Q X) (hY : IsInMD T P Y)
    {c e : ℝ} (hc : c ∈ T) (he : e ∈ T.kappa) (hce : c ≤ e)
    (hU : ∀ t ∈ T, c ≤ t → t ≤ e → IsUnit (X t))
    (hW : ∀ t ∈ T, c ≤ t → t < e → wronskianM T P X Y t = 1)
    {u u' : ℝ → Matrix n Unit 𝕂} (hu : IsPiecewiseC1rdM T u u' c e)
    (hD : ∀ t ∈ T, c ≤ t → t < e → (X t * (X (T.σ t))⁻¹ * (P t)⁻¹).PosSemidef)
    (h0 : ∀ᵐ t ∂(T.deltaMeasure.restrict (Ico c e)), piconeRem T P X u u' 0 t = 0) :
    ∀ t ∈ T, c ≤ t → t ≤ e → (X t)⁻¹ * u t = (X c)⁻¹ * u c := by
  obtain ⟨N, τ, v, v', h0', hN, hT, hmono, hI, hp⟩ := hu.data T
  have hκ : ∀ t ∈ T, t ≤ e → t ∈ T.kappa := fun t ht h ↦ mem_kappa_of_le' ht he h
  -- constancy on each piece
  have hpiece : ∀ i < N, ∀ t ∈ T, τ i ≤ t → t ≤ τ (i + 1) →
      (X t)⁻¹ * u t = (X (τ i))⁻¹ * u (τ i) := by
    intro i hi
    obtain ⟨hrd, hd, huv, hu'v⟩ := hp i hi
    have hs := hT i hi.le
    have he' := hT (i + 1) hi
    have hcs := (hI i hi.le).1
    have he'e := (hI (i + 1) hi).2
    obtain ⟨R, hR, hRe, -, -⟩ := picone_piece hyp hX hY hc he hce hU hW hs he' hcs (hmono i hi)
      he'e hrd hd 0
    have hre : ∀ t ∈ T, τ i ≤ t → t < τ (i + 1) → piconeRem T P X u u' 0 t = R t := by
      intro t ht h1 h2
      rw [hRe t ht h1 h2]
      simp only [piconeRem, piconeZ]
      rw [hu'v t ht h1 h2, huv t ht h1 h2.le]
    have hR0 : ∀ᵐ r ∂(T.deltaMeasure.restrict (Ico (τ i) (τ (i + 1)))), R r = 0 := by
      have h0'' := ae_restrict_of_ae_restrict_of_subset (Ico_subset_Ico hcs he'e) h0
      filter_upwards [h0'', ae_restrict_of_ae T.ae_mem_deltaMeasure,
        ae_restrict_mem measurableSet_Ico] with r hr hrT hrI
      rw [← hre r hrT hrI.1 hrI.2]
      exact hr
    have hvc := continuousOn_of_hasMDerivAt_kappa hd
    intro t ht h1 h2
    have hderiv : ∀ r ∈ T, τ i ≤ r → r < t →
        HasMDerivAt T (fun s ↦ (X s)⁻¹ * v i s) 0 r := by
      intro r hr hr1 hr2
      have hr2' : r < τ (i + 1) := hr2.trans_le h2
      have hrκ := hκ r hr (hr2'.le.trans he'e)
      have hσ : T.σ r ≤ τ (i + 1) := T.sigma_le_of_lt he' hr2'
      have hU₁ := hU r hr (hcs.trans hr1) (hr2'.le.trans he'e)
      have hU₂ := hU _ (T.sigma_mem hr) ((hcs.trans hr1).trans (T.le_sigma r)) (hσ.trans he'e)
      have hz : piconeZ T P X u u' 0 r = 0 := by
        have hRr := eq_zero_of_ae_eq_zero hR he' hR0 hr hr1 hr2'
        rw [← hre r hr hr1 hr2'] at hRr
        have hDu : IsUnit (X r * (X (T.σ r))⁻¹ * (P r)⁻¹) :=
          (hU₁.mul ((isUnit_nonsing_inv_iff).mpr hU₂)).mul
            ((isUnit_nonsing_inv_iff).mpr (hyp.isUnit_P r hr))
        exact eq_zero_of_re_quad_eq_zero (hD r hr (hcs.trans hr1) (hr2'.trans_le he'e)) hDu hRr
      have h := hasMDerivAt_inv_mul hyp hX.1.1 hrκ hU₁ hU₂ (hd r hrκ)
      convert h using 1
      simp only [piconeZ, Matrix.mul_zero, sub_zero] at hz
      rw [← hu'v r hr hr1 hr2', ← huv r hr hr1 hr2'.le, hz, Matrix.mul_zero, Matrix.mul_zero]
    have hct : ContinuousWithinAt (fun s ↦ (X s)⁻¹ * v i s) (T : Set ℝ) t :=
      ((hX.1.1.continuousOn t ht).matrix_inv' (hU t ht (hcs.trans h1) (h2.trans he'e))).matrix_mul'
        (hvc t ht)
    have := eq_of_hasMDerivAt_zero_Ico hs ht h1 hderiv hct
    rw [huv t ht h1 h2, huv _ hs le_rfl (hmono i hi), this]
  -- chaining the pieces
  have hchain : ∀ k ≤ N, (X (τ k))⁻¹ * u (τ k) = (X c)⁻¹ * u c := by
    intro k hk
    induction k with
    | zero => rw [h0']
    | succ k ih =>
      rw [hpiece k (by omega) _ (hT (k + 1) hk) (hmono k (by omega)) le_rfl, ih (by omega)]
  intro t ht h1 h2
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hce' : c = e := by rw [← h0', ← hN, hN0]
    have : t = c := le_antisymm (h2.trans hce'.ge) h1
    rw [this]
  · obtain ⟨i, hi, hi1, hi2⟩ := exists_piece hmono hNpos (h0' ▸ h1) (hN ▸ h2)
    rw [hpiece i hi t ht hi1 hi2, hchain i hi.le]

end PiconeIntegral

end TimeScale.Systems
