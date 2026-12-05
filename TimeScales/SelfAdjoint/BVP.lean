/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.Cauchy
public import TimeScales.SelfAdjoint.Disconjugacy
public import TimeScales.SelfAdjoint.Factorization

/-!
# Boundary value problems and Green's functions (Bohner & Peterson, §4.4)

We consider (4.34) `Lx = 0`, `αx(a) - βx^Δ(a) = 0`, `γx(σ²(b)) + δx^Δ(σ(b)) = 0` on
`[a, σ²(b)]`, where `a ≤ b`, `a ∈ T`, `b ∈ T^{κ²}`.

## Main definitions

* `TimeScale.SelfAdjoint.HasOnlyTrivialSolution T p q B₁ B₂`: the homogeneous problem `Lx = 0`,
  `B₁ x = 0`,
  `B₂ x = 0` has only the trivial solution.
* `TimeScale.SelfAdjoint.IsGreenFunction T p q a b B₁ B₂ G`: for every `h ∈ C_rd`,
  `x(t) = ∫_a^{σ(b)} G(t, s) h(s) Δs` agrees on `[a, σ²(b)]` with a solution of `Lx = h`,
  `B₁ x = B₂ x = 0`.
* `TimeScale.SelfAdjoint.endBC T a b c₁ c₂ c₃ c₄`: the boundary operator
  `c₁ x(a) + c₂ x^Δ(a) + c₃ x(σ²(b)) + c₄ x^Δ(σ(b))`.
* `TimeScale.SelfAdjoint.greenFun K U`: `G(t, s) = U(t, s)` for `t ≤ s`, `U(t, s) + K(t, s)` for
  `t ≥ σ(s)`.
* `TimeScale.SelfAdjoint.IsDisfocalOn T p q a b` (Definition 4.85).

## Main statements

* `TimeScale.SelfAdjoint.bvp_existsUnique` (Theorem 4.67),
  `TimeScale.SelfAdjoint.hasOnlyTrivial_q_zero_iff` (Exercise 4.69).
* `TimeScale.SelfAdjoint.isGreenFunction_greenFun` (Theorem 4.70),
  `TimeScale.SelfAdjoint.greenFun_jump` (Exercise 4.71),
  `TimeScale.SelfAdjoint.L_greenFun_isolated` (Exercise 4.72).
* `TimeScale.SelfAdjoint.isGreenFunction_phi_psi`, `TimeScale.SelfAdjoint.green_symm` (Theorem
  4.73).
* `TimeScale.SelfAdjoint.isGreenFunction_conjugate` (Corollary 4.74),
  `TimeScale.SelfAdjoint.isGreenFunction_conjugate_q_zero`
  (Corollary 4.75), `TimeScale.SelfAdjoint.isGreenFunction_conjugate_one` (Corollary 4.76).
* `TimeScale.SelfAdjoint.greenFun_conjugate_neg` (Theorem 4.80),
  `TimeScale.SelfAdjoint.comparison_conjugate` (Theorem 4.81).
* `TimeScale.SelfAdjoint.isGreenFunction_focal` (Corollary 4.82),
  `TimeScale.SelfAdjoint.isGreenFunction_focal_q_zero`
  (Corollary 4.83), `TimeScale.SelfAdjoint.isGreenFunction_focal_one` (Corollary 4.84),
  `TimeScale.SelfAdjoint.comparison_focal` (Corollary 4.86).

## Implementation notes

* Boundary conditions are given as maps `B : (ℝ → ℝ) → ℝ`. All of them are of the form
  `TimeScale.SelfAdjoint.endBC`, and the general results
  (`TimeScale.SelfAdjoint.hasOnlyTrivial_endBC_iff`,
  `TimeScale.SelfAdjoint.exists_endBC`, `TimeScale.SelfAdjoint.eq_of_endBC`,
  `TimeScale.SelfAdjoint.isGreenFunction_endBC`) are proved for
  `endBC`.
* `x(t) = ∫_a^{σ(b)} G(t, s) h(s) Δs` is only meaningful on `[a, σ²(b)]`: on `T = ℝ` it solves
  `Lx = 0` for `t > b`, so `(p x')'` jumps at `b`. Hence `IsGreenFunction` asks for a solution
  on `T` that agrees with it on `[a, σ²(b)]`.
* Theorem 4.73: the symmetry is `G(σ(t), s) = G(σ(s), t)` for `s, t ∈ [a, b]`. The text extract
  reads `G(t, σ(s)) = G(σ(s), t)`, which fails already on `T = ℤ`; the proof's own formula
  (4.39) gives the version stated here.
* Theorem 4.80: strict negativity `G(t, s) < 0` for `t ∈ (a, σ²(b))`, `s ∈ (a, b)` fails when
  `σ(s) = σ²(b)` (e.g. `T = {0, 1} ∪ [2, 3]`, `a = 0`, `b = 2`, `s = 1`, `x^ΔΔ = 0`: then
  `G(1, 1) = 0` by Corollary 4.76). We add the hypothesis `σ(s) < σ²(b)`; `G ≤ 0` holds on the
  whole square. It also needs `a < σ²(b)`: for `a = σ²(b)` the conjugate problem has nontrivial
  solutions.
* Theorem 4.81 and Corollary 4.86 are stated with the inequalities of the text extract of
  Corollary 4.86: `Lu ≤ Lv`, `u ≥ v` at the boundary ⇒ `u ≥ v`.
* Definition 4.85: a generalized zero of `x^Δ` at `t` means `x^Δ(t) = 0` or `t` is
  left-scattered and `x^Δ(ρ(t)) x^Δ(t) < 0`. The disfocality condition is stated for a
  generalized zero `t₁ ∈ [a, σ²(b)]` of `x` followed by (`t₁ ≤ t₂`) a generalized zero
  `t₂ ∈ [a, σ(b)]` of `x^Δ`. The book omits the proof of Corollary 4.86; ours is in
  `FORMALIZATION_NOTES.md`.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

variable (T : TimeScale)

/-- The homogeneous problem `Lx = 0`, `B₁ x = 0`, `B₂ x = 0` has only the trivial solution. -/
def HasOnlyTrivialSolution (p q : ℝ → ℝ) (B₁ B₂ : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ x, IsSolution T p q 0 x → B₁ x = 0 → B₂ x = 0 → ∀ t ∈ T, x t = 0

/-- `G` is a Green's function for `Lx = h`, `B₁ x = B₂ x = 0` on `[a, σ²(b)]`: for every
`h ∈ C_rd` the function `x(t) = ∫_a^{σ(b)} G(t, s) h(s) Δs` on `[a, σ²(b)]` is the restriction of a
solution of `Lx = h` with `B₁ x = B₂ x = 0`. -/
def IsGreenFunction (p q : ℝ → ℝ) (a b : ℝ) (B₁ B₂ : (ℝ → ℝ) → ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ h, T.IsRdContinuous h → ∃ x, IsSolution T p q h x ∧ B₁ x = 0 ∧ B₂ x = 0 ∧
    ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → x t = T.deltaIntegral (fun s ↦ G t s * h s) a (T.σ b)

/-- The boundary operator `c₁ x(a) + c₂ x^Δ(a) + c₃ x(σ²(b)) + c₄ x^Δ(σ(b))`. All boundary
operators of §4.4 are of this form. -/
noncomputable def endBC (a b c₁ c₂ c₃ c₄ : ℝ) (x : ℝ → ℝ) : ℝ :=
  c₁ * x a + c₂ * T.deltaDeriv x a + c₃ * x (T.σ (T.σ b)) + c₄ * T.deltaDeriv x (T.σ b)

/-- The general two point boundary operators of (4.34). -/
noncomputable def bcLeft (α β a : ℝ) (x : ℝ → ℝ) : ℝ :=
  α * x a - β * T.deltaDeriv x a

noncomputable def bcRight (γ δ b : ℝ) (x : ℝ → ℝ) : ℝ :=
  γ * x (T.σ (T.σ b)) + δ * T.deltaDeriv x (T.σ b)

/-- `G(t, s) = U(t, s)` if `t ≤ s` and `G(t, s) = U(t, s) + K(t, s)` if `t > s` (`t ≥ σ(s)`). -/
noncomputable def greenFun (K U : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  if t ≤ s then U t s else U t s + K t s

/-- A generalized zero of `x^Δ` at `t`. -/
def HasGenZeroDerivAt (x : ℝ → ℝ) (t : ℝ) : Prop :=
  T.deltaDeriv x t = 0 ∨
    (T.IsLeftScattered t ∧ T.deltaDeriv x (T.ρ t) * T.deltaDeriv x t < 0)

/-- **Definition 4.85.** (4.1) is *disfocal* on `[a, σ²(b)]` if no nontrivial solution has a
generalized zero in `[a, σ²(b)]` followed by a generalized zero of `x^Δ` in `[a, σ(b)]`. -/
def IsDisfocalOn (p q : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x, IsSolution T p q 0 x →
    (∃ t₁ t₂, t₁ ≤ t₂ ∧ IsGenZeroIn T p x a (T.σ (T.σ b)) t₁ ∧ t₂ ∈ T ∧ a ≤ t₂ ∧
      t₂ ≤ T.σ b ∧ HasGenZeroDerivAt T x t₂) →
      ∀ t ∈ T, x t = 0

variable {T}

/-! ### Boundary operators at the end points -/

theorem bcLeft_eq_endBC (α β a b : ℝ) : bcLeft T α β a = endBC T a b α (-β) 0 0 := by
  funext x
  simp only [bcLeft, endBC]
  ring

theorem bcRight_eq_endBC (γ δ a b : ℝ) : bcRight T γ δ b = endBC T a b 0 0 γ δ := by
  funext x
  simp only [bcRight, endBC]
  ring

theorem evalLeft_eq_endBC (a b : ℝ) : (fun x : ℝ → ℝ ↦ x a) = endBC T a b 1 0 0 0 := by
  funext x
  simp only [endBC]
  ring

theorem evalRight_eq_endBC (a b : ℝ) :
    (fun x : ℝ → ℝ ↦ x (T.σ (T.σ b))) = endBC T a b 0 0 1 0 := by
  funext x
  simp only [endBC]
  ring

theorem derivRight_eq_endBC (a b : ℝ) :
    (fun x : ℝ → ℝ ↦ T.deltaDeriv x (T.σ b)) = endBC T a b 0 0 0 1 := by
  funext x
  simp only [endBC]
  ring

/-- `Δ`-derivative of a function that is a linear combination of functions in `𝔻` on `T`. -/
theorem deltaDeriv_eq_comb {p x y z : ℝ → ℝ} (hx : IsInD T p x) (hy : IsInD T p y)
    {c d t : ℝ} (ht : t ∈ T.kappa) (hz : ∀ s ∈ T, z s = c * x s + d * y s) :
    T.deltaDeriv z t = c * T.deltaDeriv x t + d * T.deltaDeriv y t :=
  ((hasDeltaDerivAt_linear_comb (hx.1 t ht) (hy.1 t ht) c d).congr (T.kappa_subset ht)
    (fun s hs ↦ (hz s hs).symm)).deltaDeriv_eq ht

/-- A function vanishing on `T` has `Δ`-derivative `0` on `T^κ`. -/
theorem deltaDeriv_eq_zero_of_eq_zero {x : ℝ → ℝ} (hx : ∀ s ∈ T, x s = 0) {t : ℝ}
    (ht : t ∈ T.kappa) : T.deltaDeriv x t = 0 :=
  ((hasDeltaDerivAt_const T (0 : ℝ) t).congr (T.kappa_subset ht)
    (fun s hs ↦ (hx s hs).symm)).deltaDeriv_eq ht

/-- End point boundary operators are linear on `𝔻`. -/
theorem endBC_comb {p x y z : ℝ → ℝ} (hx : IsInD T p x) (hy : IsInD T p y) {a b : ℝ}
    (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (c₁ c₂ c₃ c₄ : ℝ) {c d : ℝ}
    (hz : ∀ s ∈ T, z s = c * x s + d * y s) :
    endBC T a b c₁ c₂ c₃ c₄ z =
      c * endBC T a b c₁ c₂ c₃ c₄ x + d * endBC T a b c₁ c₂ c₃ c₄ y := by
  have hσσ : T.σ (T.σ b) ∈ T := T.sigma_mem (T.sigma_mem (T.kappa_subset hb.1))
  simp only [endBC]
  rw [deltaDeriv_eq_comb hx hy ha hz, deltaDeriv_eq_comb hx hy hb.2 hz,
    hz a (T.kappa_subset ha), hz _ hσσ]
  ring

/-- A solution of `Lx = 0` is `x(a) u + x^Δ(a) v` for the fundamental system at `a`. -/
theorem IsSolution.eq_fundamental {p q x u v : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) {a : ℝ}
    (ha : a ∈ T.kappa) (hx : IsSolution T p q 0 x) (hu : IsSolution T p q 0 u)
    (hv : IsSolution T p q 0 v) (hu0 : u a = 1) (hu1 : T.deltaDeriv u a = 0) (hv0 : v a = 0)
    (hv1 : T.deltaDeriv v a = 1) :
    ∀ s ∈ T, x s = x a * u s + T.deltaDeriv x a * v s :=
  hx.eq_of_initial hyp (hu.linear_comb hv _ _) ha (by rw [hu0, hv0]; ring)
    (by
      rw [deltaDeriv_eq_comb (z := fun s ↦ x a * u s + T.deltaDeriv x a * v s)
        (c := x a) (d := T.deltaDeriv x a) hu.1 hv.1 ha (fun s _ ↦ rfl), hu1, hv1]
      ring)

/-- The homogeneous problem with end point boundary operators has only the trivial solution
if and only if the determinant of the boundary values of a fundamental system is nonzero. -/
theorem hasOnlyTrivial_endBC_iff {p q u v : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) {a b : ℝ}
    (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hu : IsSolution T p q 0 u)
    (hv : IsSolution T p q 0 v) (hu0 : u a = 1) (hu1 : T.deltaDeriv u a = 0) (hv0 : v a = 0)
    (hv1 : T.deltaDeriv v a = 1) (c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ : ℝ) :
    HasOnlyTrivialSolution T p q (endBC T a b c₁ c₂ c₃ c₄) (endBC T a b d₁ d₂ d₃ d₄) ↔
      endBC T a b c₁ c₂ c₃ c₄ u * endBC T a b d₁ d₂ d₃ d₄ v -
        endBC T a b c₁ c₂ c₃ c₄ v * endBC T a b d₁ d₂ d₃ d₄ u ≠ 0 := by
  have haT := T.kappa_subset ha
  constructor
  · intro htriv hdet
    obtain ⟨k₁, k₂, hk, h1, h2⟩ : ∃ k₁ k₂ : ℝ, (k₁ ≠ 0 ∨ k₂ ≠ 0) ∧
        k₁ * endBC T a b c₁ c₂ c₃ c₄ u + k₂ * endBC T a b c₁ c₂ c₃ c₄ v = 0 ∧
        k₁ * endBC T a b d₁ d₂ d₃ d₄ u + k₂ * endBC T a b d₁ d₂ d₃ d₄ v = 0 := by
      by_cases h₁ : endBC T a b c₁ c₂ c₃ c₄ u = 0 ∧ endBC T a b c₁ c₂ c₃ c₄ v = 0
      · by_cases h₂ : endBC T a b d₁ d₂ d₃ d₄ u = 0 ∧ endBC T a b d₁ d₂ d₃ d₄ v = 0
        · exact ⟨1, 0, Or.inl one_ne_zero, by rw [h₁.1, h₁.2]; ring, by rw [h₂.1, h₂.2]; ring⟩
        · refine ⟨endBC T a b d₁ d₂ d₃ d₄ v, -endBC T a b d₁ d₂ d₃ d₄ u, ?_,
            by linear_combination hdet, by ring⟩
          by_contra hc
          simp only [not_or, not_not, neg_eq_zero] at hc
          exact h₂ ⟨hc.2, hc.1⟩
      · refine ⟨endBC T a b c₁ c₂ c₃ c₄ v, -endBC T a b c₁ c₂ c₃ c₄ u, ?_, by ring,
          by linear_combination -hdet⟩
        by_contra hc
        simp only [not_or, not_not, neg_eq_zero] at hc
        exact h₁ ⟨hc.2, hc.1⟩
    have hz := htriv _ (hu.linear_comb hv k₁ k₂)
      (by rw [endBC_comb (c := k₁) (d := k₂) hu.1 hv.1 ha hb _ _ _ _ (fun s _ ↦ rfl)]; exact h1)
      (by rw [endBC_comb (c := k₁) (d := k₂) hu.1 hv.1 ha hb _ _ _ _ (fun s _ ↦ rfl)]; exact h2)
    have e0 := hz a haT
    rw [hu0, hv0] at e0
    have e1 := deltaDeriv_eq_zero_of_eq_zero hz ha
    rw [deltaDeriv_eq_comb (z := fun s ↦ k₁ * u s + k₂ * v s) (c := k₁) (d := k₂) hu.1 hv.1 ha
      (fun s _ ↦ rfl), hu1, hv1] at e1
    rcases hk with hk | hk
    · exact hk (by linarith)
    · exact hk (by linarith)
  · intro hdet x hx h1 h2
    have e := hx.eq_fundamental hyp ha hu hv hu0 hu1 hv0 hv1
    rw [endBC_comb hu.1 hv.1 ha hb _ _ _ _ e] at h1 h2
    have hA : x a = 0 := by
      have : x a * (endBC T a b c₁ c₂ c₃ c₄ u * endBC T a b d₁ d₂ d₃ d₄ v -
          endBC T a b c₁ c₂ c₃ c₄ v * endBC T a b d₁ d₂ d₃ d₄ u) = 0 := by
        linear_combination endBC T a b d₁ d₂ d₃ d₄ v * h1 - endBC T a b c₁ c₂ c₃ c₄ v * h2
      exact (mul_eq_zero.mp this).resolve_right hdet
    have hD : T.deltaDeriv x a = 0 := by
      have : T.deltaDeriv x a * (endBC T a b c₁ c₂ c₃ c₄ u * endBC T a b d₁ d₂ d₃ d₄ v -
          endBC T a b c₁ c₂ c₃ c₄ v * endBC T a b d₁ d₂ d₃ d₄ u) = 0 := by
        linear_combination endBC T a b c₁ c₂ c₃ c₄ u * h2 - endBC T a b d₁ d₂ d₃ d₄ u * h1
      exact (mul_eq_zero.mp this).resolve_right hdet
    intro t ht
    rw [e t ht, hA, hD]
    ring

/-- Existence for the nonhomogeneous problem when the determinant is nonzero. -/
theorem exists_endBC {p q h u v y₀ : ℝ → ℝ} {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T)
    (hu : IsSolution T p q 0 u) (hv : IsSolution T p q 0 v) (hy₀ : IsSolution T p q h y₀)
    {c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ : ℝ}
    (hdet : endBC T a b c₁ c₂ c₃ c₄ u * endBC T a b d₁ d₂ d₃ d₄ v -
        endBC T a b c₁ c₂ c₃ c₄ v * endBC T a b d₁ d₂ d₃ d₄ u ≠ 0) (A B : ℝ) :
    ∃ x, IsSolution T p q h x ∧ endBC T a b c₁ c₂ c₃ c₄ x = A ∧
      endBC T a b d₁ d₂ d₃ d₄ x = B := by
  obtain ⟨e₁, he₁⟩ : ∃ r, r = endBC T a b c₁ c₂ c₃ c₄ u := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ r, r = endBC T a b c₁ c₂ c₃ c₄ v := ⟨_, rfl⟩
  obtain ⟨e₃, he₃⟩ : ∃ r, r = endBC T a b d₁ d₂ d₃ d₄ u := ⟨_, rfl⟩
  obtain ⟨e₄, he₄⟩ : ∃ r, r = endBC T a b d₁ d₂ d₃ d₄ v := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r, r = A - endBC T a b c₁ c₂ c₃ c₄ y₀ := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r, r = B - endBC T a b d₁ d₂ d₃ d₄ y₀ := ⟨_, rfl⟩
  rw [← he₁, ← he₂, ← he₃, ← he₄] at hdet
  set k₁ := (r₁ * e₄ - r₂ * e₂) / (e₁ * e₄ - e₂ * e₃) with hk₁
  set k₂ := (e₁ * r₂ - e₃ * r₁) / (e₁ * e₄ - e₂ * e₃) with hk₂
  have hw := hu.1.linear_comb hv.1 k₁ k₂
  refine ⟨fun t ↦ y₀ t + (k₁ * u t + k₂ * v t), hy₀.add_homogeneous (hu.linear_comb hv k₁ k₂),
    ?_, ?_⟩
  · rw [endBC_comb (c := 1) (d := 1) hy₀.1 hw ha hb _ _ _ _ (fun s _ ↦ by ring),
      endBC_comb (z := fun s ↦ k₁ * u s + k₂ * v s) (c := k₁) (d := k₂) hu.1 hv.1 ha hb _ _ _ _
        (fun s _ ↦ rfl), ← he₁, ← he₂]
    have : k₁ * e₁ + k₂ * e₂ = r₁ := by
      rw [hk₁, hk₂, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
      ring
    linear_combination this + hr₁
  · rw [endBC_comb (c := 1) (d := 1) hy₀.1 hw ha hb _ _ _ _ (fun s _ ↦ by ring),
      endBC_comb (z := fun s ↦ k₁ * u s + k₂ * v s) (c := k₁) (d := k₂) hu.1 hv.1 ha hb _ _ _ _
        (fun s _ ↦ rfl), ← he₃, ← he₄]
    have : k₁ * e₃ + k₂ * e₄ = r₂ := by
      rw [hk₁, hk₂, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
      ring
    linear_combination this + hr₂

/-- End point boundary values of solutions on `[a, b]` only depend on the initial values. -/
theorem endBC_eq_of_isSolutionOn {p q h x y : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ kappa2 T) (hab : a ≤ b) (hx : IsSolutionOn T p q h x a b)
    (hy : IsSolutionOn T p q h y a b) (h0 : x a = y a)
    (h1 : T.deltaDeriv x a = T.deltaDeriv y a) (c₁ c₂ c₃ c₄ : ℝ) :
    endBC T a b c₁ c₂ c₃ c₄ x = endBC T a b c₁ c₂ c₃ c₄ y := by
  obtain ⟨he, hd⟩ := IsSolutionOn.eq_of_initial' hyp ha hb hab hx hy h0 h1
  have hσσ : T.σ (T.σ b) ∈ T := T.sigma_mem (T.sigma_mem (T.kappa_subset hb.1))
  simp only [endBC]
  rw [h0, h1, hd, he _ hσσ (hab.trans ((T.le_sigma b).trans (T.le_sigma _))) le_rfl]

/-- Uniqueness for the nonhomogeneous problem on `[a, σ²(b)]`. -/
theorem eq_of_endBC {p q h x y : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hh : T.IsRdContinuous h) {a b c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ : ℝ} (ha : a ∈ T.kappa)
    (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (endBC T a b c₁ c₂ c₃ c₄) (endBC T a b d₁ d₂ d₃ d₄))
    (hx : IsSolution T p q h x) (hy : IsSolutionOn T p q h y a b)
    (h1 : endBC T a b c₁ c₂ c₃ c₄ y = endBC T a b c₁ c₂ c₃ c₄ x)
    (h2 : endBC T a b d₁ d₂ d₃ d₄ y = endBC T a b d₁ d₂ d₃ d₄ x) :
    ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → y t = x t := by
  have haT := T.kappa_subset ha
  obtain ⟨w, hw, hw0, hw1⟩ := exists_isSolution hyp hh ha (y a) (T.deltaDeriv y a)
  have hyw := IsSolutionOn.eq_of_initial hyp haT hb hab hy (hw.isSolutionOn hb) hw0.symm
    hw1.symm
  have hwx : IsSolution T p q 0 (fun t ↦ 1 * w t + -1 * x t) := by
    have h' := hw.linear_comb' hx 1 (-1)
    have e : (fun s ↦ 1 * h s + -1 * h s) = (0 : ℝ → ℝ) := by
      funext s
      simp
    rwa [e] at h'
  have hloc := fun c₁ c₂ c₃ c₄ ↦ endBC_eq_of_isSolutionOn hyp haT hb hab hy
    (hw.isSolutionOn hb) hw0.symm hw1.symm c₁ c₂ c₃ c₄
  have hz := htriv _ hwx
    (by rw [endBC_comb hw.1 hx.1 ha hb _ _ _ _ (fun s _ ↦ rfl), ← hloc, h1]; ring)
    (by rw [endBC_comb hw.1 hx.1 ha hb _ _ _ _ (fun s _ ↦ rfl), ← hloc, h2]; ring)
  intro t ht h1 h2
  rw [hyw t ht h1 h2]
  linarith [hz t ht]

/-- The Cauchy function in terms of the fundamental system at `a`. -/
theorem cauchy_eq_of_fundamental {p q u v : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hyp : SelfAdjointHyp T p q) (hK : IsCauchyFunction T p q K) {a : ℝ} (ha : a ∈ T.kappa)
    (hu : IsSolution T p q 0 u) (hv : IsSolution T p q 0 v)
    (hC : ∀ s ∈ T.kappa, p s * wronskian T u v s = p a) {s t : ℝ} (hs : s ∈ T.kappa)
    (ht : t ∈ T) (hst : s ∈ kappa2 T ∨ T.σ s ≤ t) :
    K t s = v t * (u (T.σ s) * (p a)⁻¹) - u t * (v (T.σ s) * (p a)⁻¹) := by
  have hp := hyp.ne_zero a (T.kappa_subset ha)
  have hW : ∀ t ∈ T.kappa, wronskian T u v t ≠ 0 := fun t ht h0 ↦ by
    have := hC t ht
    rw [h0, mul_zero] at this
    exact hp this.symm
  rw [hK.eq_cauchyFormula hyp hu hv hW hs ht hst, cauchyFormula, hC s hs, div_eq_mul_inv]
  ring

/-- `∫_a^c f` for `f = lφ + kψ`, plus `l'φ + k'ψ` on `[a, m)`. -/
theorem deltaIntegral_split {φ ψ f : ℝ → ℝ} (hφ : T.IsRdContinuous φ)
    (hψ : T.IsRdContinuous ψ) {a c m l k l' k' : ℝ} (ha : a ∈ T) (hc : c ∈ T) (hm : m ∈ T)
    (ham : a ≤ m) (hmc : m ≤ c)
    (hf : ∀ s ∈ T, a ≤ s → s < c → f s =
      if s < m then l * φ s + k * ψ s + (l' * φ s + k' * ψ s) else l * φ s + k * ψ s) :
    T.deltaIntegral f a c = l * T.deltaIntegral φ a c + k * T.deltaIntegral ψ a c +
      (l' * T.deltaIntegral φ a m + k' * T.deltaIntegral ψ a m) := by
  have hF : T.IsRdContinuous (fun s ↦ l * φ s + k * ψ s) :=
    (hφ.const_mul l).add (hψ.const_mul k)
  have hF' : T.IsRdContinuous (fun s ↦ l' * φ s + k' * ψ s) :=
    (hφ.const_mul l').add (hψ.const_mul k')
  obtain ⟨i1, e1⟩ := deltaIntegral_congr_Ico_ae (f := f) ha hm ham (hF.add hF')
    MeasureTheory.measure_empty (fun s hs h1 h2 _ ↦ by
      rw [hf s hs h1 (h2.trans_le hmc), ite_eq_left h2])
  obtain ⟨i2, e2⟩ := deltaIntegral_congr_Ico_ae (f := f) hm hc hmc hF
    MeasureTheory.measure_empty (fun s hs h1 h2 _ ↦ by
      rw [hf s hs (ham.trans h1) h2, ite_eq_right (not_lt.mpr h1)])
  have s1 := T.deltaIntegral_add hF hF' ha hm
  have s2 := T.deltaIntegral_add_adjacent hF ha hm hc
  have s3 : T.deltaIntegral (fun s ↦ l * φ s + k * ψ s) a c =
      l * T.deltaIntegral φ a c + k * T.deltaIntegral ψ a c := by
    rw [T.deltaIntegral_add (hφ.const_mul l) (hψ.const_mul k) ha hc, T.deltaIntegral_const_mul,
      T.deltaIntegral_const_mul]
  have s4 : T.deltaIntegral (fun s ↦ l' * φ s + k' * ψ s) a m =
      l' * T.deltaIntegral φ a m + k' * T.deltaIntegral ψ a m := by
    rw [T.deltaIntegral_add (hφ.const_mul l') (hψ.const_mul k') ha hm, T.deltaIntegral_const_mul,
      T.deltaIntegral_const_mul]
  rw [← (deltaIntegral_add_adjacent_of_integrableOn ham hmc i1 i2).2, e1, e2]
  linear_combination s1 + s2 + s3 + s4

/-- Two kernels agreeing on `[a, σ²(b)] × [a, b]` are Green's functions together. -/
theorem IsGreenFunction.congr {p q : ℝ → ℝ} {a b : ℝ} {B₁ B₂ : (ℝ → ℝ) → ℝ}
    {G G' : ℝ → ℝ → ℝ} (hG : IsGreenFunction T p q a b B₁ B₂ G) (hab : a ≤ b)
    (h : ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → ∀ s ∈ T, a ≤ s → s ≤ b → G t s = G' t s) :
    IsGreenFunction T p q a b B₁ B₂ G' := by
  intro f hf
  obtain ⟨x, hx, h1, h2, h3⟩ := hG f hf
  refine ⟨x, hx, h1, h2, fun t ht h4 h5 ↦ ?_⟩
  rw [h3 t ht h4 h5]
  refine deltaIntegral_congr_Ico (hab.trans (T.le_sigma b)) fun s hs h6 h7 ↦ ?_
  have hsb : s ≤ b := by
    by_contra hlt
    exact (not_lt.mpr (T.sigma_le_of_lt hs (not_le.mp hlt))) h7
  rw [h t ht h4 h5 s hs h6 hsb]

/-- `B(x + y) = B x + B y` for end point boundary operators on `𝔻`. -/
theorem endBC_add {p x y : ℝ → ℝ} (hx : IsInD T p x) (hy : IsInD T p y) {a b : ℝ}
    (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (c₁ c₂ c₃ c₄ : ℝ) :
    endBC T a b c₁ c₂ c₃ c₄ (fun s ↦ x s + y s) =
      endBC T a b c₁ c₂ c₃ c₄ x + endBC T a b c₁ c₂ c₃ c₄ y := by
  rw [endBC_comb (z := fun s ↦ x s + y s) (c := 1) (d := 1) hx hy ha hb _ _ _ _
    (fun s _ ↦ by ring)]
  ring

/-- **Theorem 4.70** for end point boundary operators. If the homogeneous problem has only the
trivial solution and `U(·, s)` solves `Lx = 0` with `B U(·, s) = -B K(·, s)` (where only the
values at the right end point enter `B K(·, s)`), then `greenFun K U` is a Green's function. -/
theorem isGreenFunction_endBC {p q : ℝ → ℝ} {K U : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    {a b c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (endBC T a b c₁ c₂ c₃ c₄) (endBC T a b d₁ d₂ d₃ d₄))
    (hK : IsCauchyFunction T p q K)
    (hU : ∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ U t s) ∧
      endBC T a b c₁ c₂ c₃ c₄ (fun t ↦ U t s) =
        -(c₃ * K (T.σ (T.σ b)) s + c₄ * T.deltaDeriv (fun t ↦ K t s) (T.σ b)) ∧
      endBC T a b d₁ d₂ d₃ d₄ (fun t ↦ U t s) =
        -(d₃ * K (T.σ (T.σ b)) s + d₄ * T.deltaDeriv (fun t ↦ K t s) (T.σ b))) :
    IsGreenFunction T p q a b (endBC T a b c₁ c₂ c₃ c₄) (endBC T a b d₁ d₂ d₃ d₄)
      (greenFun K U) := by
  intro h hh
  have haT := T.kappa_subset ha
  have hbT := T.kappa_subset hb.1
  have hσbT : T.σ b ∈ T := T.sigma_mem hbT
  have hσσT : T.σ (T.σ b) ∈ T := T.sigma_mem hσbT
  have haσb : a ≤ T.σ b := hab.trans (T.le_sigma b)
  obtain ⟨u, v, hu, hv, hu0, hu1, hv0, hv1, hC⟩ := exists_fundamental hyp ha
  have hdet := (hasOnlyTrivial_endBC_iff hyp ha hb hu hv hu0 hu1 hv0 hv1 _ _ _ _ _ _ _ _).mp htriv
  obtain ⟨e₁, he₁⟩ : ∃ r, r = endBC T a b c₁ c₂ c₃ c₄ u := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ r, r = endBC T a b c₁ c₂ c₃ c₄ v := ⟨_, rfl⟩
  obtain ⟨e₃, he₃⟩ : ∃ r, r = endBC T a b d₁ d₂ d₃ d₄ u := ⟨_, rfl⟩
  obtain ⟨e₄, he₄⟩ : ∃ r, r = endBC T a b d₁ d₂ d₃ d₄ v := ⟨_, rfl⟩
  rw [← he₁, ← he₂, ← he₃, ← he₄] at hdet
  -- the right-hand sides `-B K(·, s)` in terms of `u(σ(s))`, `v(σ(s))`
  obtain ⟨rc₁, hrc₁⟩ : ∃ r, r = -(c₃ * v (T.σ (T.σ b)) + c₄ * T.deltaDeriv v (T.σ b)) :=
    ⟨_, rfl⟩
  obtain ⟨rc₂, hrc₂⟩ : ∃ r, r = c₃ * u (T.σ (T.σ b)) + c₄ * T.deltaDeriv u (T.σ b) := ⟨_, rfl⟩
  obtain ⟨rd₁, hrd₁⟩ : ∃ r, r = -(d₃ * v (T.σ (T.σ b)) + d₄ * T.deltaDeriv v (T.σ b)) :=
    ⟨_, rfl⟩
  obtain ⟨rd₂, hrd₂⟩ : ∃ r, r = d₃ * u (T.σ (T.σ b)) + d₄ * T.deltaDeriv u (T.σ b) := ⟨_, rfl⟩
  have hKf : ∀ s ∈ T, s ≤ b → ∀ t ∈ T,
      K t s = v t * (u (T.σ s) * (p a)⁻¹) - u t * (v (T.σ s) * (p a)⁻¹) :=
    fun s hs hsb t ht ↦ cauchy_eq_of_fundamental hyp hK ha hu hv hC
      (mem_kappa_of_le hs hb.1 hsb) ht (Or.inl (mem_kappa2_of_le hs hb hsb))
  have hKd : ∀ s ∈ T, s ≤ b → T.deltaDeriv (fun t ↦ K t s) (T.σ b) =
      u (T.σ s) * (p a)⁻¹ * T.deltaDeriv v (T.σ b) +
        -(v (T.σ s) * (p a)⁻¹) * T.deltaDeriv u (T.σ b) :=
    fun s hs hsb ↦ deltaDeriv_eq_comb hv.1 hu.1 hb.2 (fun t ht ↦ by rw [hKf s hs hsb t ht]; ring)
  -- `U(a, s)` and `U^Δ(a, s)` by Cramer's rule
  have hUa : ∀ s ∈ T, a ≤ s → s ≤ b →
      U a s * (e₁ * e₄ - e₂ * e₃) = (rc₁ * e₄ - rd₁ * e₂) * (u (T.σ s) * (p a)⁻¹) +
          (rc₂ * e₄ - rd₂ * e₂) * (v (T.σ s) * (p a)⁻¹) ∧
        T.deltaDeriv (fun t ↦ U t s) a * (e₁ * e₄ - e₂ * e₃) =
          (e₁ * rd₁ - e₃ * rc₁) * (u (T.σ s) * (p a)⁻¹) +
            (e₁ * rd₂ - e₃ * rc₂) * (v (T.σ s) * (p a)⁻¹) := by
    intro s hs has hsb
    obtain ⟨hUs, h1, h2⟩ := hU s hs has hsb
    have e := hUs.eq_fundamental hyp ha hu hv hu0 hu1 hv0 hv1
    rw [endBC_comb hu.1 hv.1 ha hb _ _ _ _ e, hKf s hs hsb _ hσσT, hKd s hs hsb, ← he₁, ← he₂]
      at h1
    rw [endBC_comb hu.1 hv.1 ha hb _ _ _ _ e, hKf s hs hsb _ hσσT, hKd s hs hsb, ← he₃, ← he₄]
      at h2
    constructor
    · linear_combination e₄ * h1 - e₂ * h2 - e₄ * (u (T.σ s) * (p a)⁻¹) * hrc₁ -
        e₄ * (v (T.σ s) * (p a)⁻¹) * hrc₂ + e₂ * (u (T.σ s) * (p a)⁻¹) * hrd₁ +
        e₂ * (v (T.σ s) * (p a)⁻¹) * hrd₂
    · linear_combination e₁ * h2 - e₃ * h1 - e₁ * (u (T.σ s) * (p a)⁻¹) * hrd₁ -
        e₁ * (v (T.σ s) * (p a)⁻¹) * hrd₂ + e₃ * (u (T.σ s) * (p a)⁻¹) * hrc₁ +
        e₃ * (v (T.σ s) * (p a)⁻¹) * hrc₂
  obtain ⟨Δ, hΔ⟩ : ∃ r, r = e₁ * e₄ - e₂ * e₃ := ⟨_, rfl⟩
  rw [← hΔ] at hdet hUa
  -- the variation of constants solution
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun s ↦ u (T.σ s) * h s * (p a)⁻¹ := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun s ↦ v (T.σ s) * h s * (p a)⁻¹ := ⟨_, rfl⟩
  have hφr : T.IsRdContinuous φ := by
    rw [hφ]
    exact ((IsRdContinuous.of_continuousOn hu.1.continuousOn).sigmaComp.mul hh).mul
      (isRdContinuous_const T _)
  have hψr : T.IsRdContinuous ψ := by
    rw [hψ]
    exact ((IsRdContinuous.of_continuousOn hv.1.continuousOn).sigmaComp.mul hh).mul
      (isRdContinuous_const T _)
  obtain ⟨hXsol, hX1⟩ := isSolution_voc hyp hh ha hu hv hC
  rw [← hφ, ← hψ] at hXsol hX1
  obtain ⟨Φ, hΦ⟩ : ∃ r, r = T.deltaIntegral φ a (T.σ b) := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ r, r = T.deltaIntegral ψ a (T.σ b) := ⟨_, rfl⟩
  have hφψ : v (T.σ (T.σ b)) * φ (T.σ b) - u (T.σ (T.σ b)) * ψ (T.σ b) = 0 := by
    simp only [hφ, hψ]
    ring
  have hΦσ : T.deltaIntegral φ a (T.σ (T.σ b)) = Φ + T.μ (T.σ b) * φ (T.σ b) := by
    rw [← T.deltaIntegral_add_adjacent hφr haT hσbT hσσT, T.deltaIntegral_sigma φ hσbT, ← hΦ,
      smul_eq_mul]
  have hΨσ : T.deltaIntegral ψ a (T.σ (T.σ b)) = Ψ + T.μ (T.σ b) * ψ (T.σ b) := by
    rw [← T.deltaIntegral_add_adjacent hψr haT hσbT hσσT, T.deltaIntegral_sigma ψ hσbT, ← hΨ,
      smul_eq_mul]
  obtain ⟨C₁, hC₁⟩ : ∃ r, r = ((rc₁ * e₄ - rd₁ * e₂) * Φ + (rc₂ * e₄ - rd₂ * e₂) * Ψ) / Δ :=
    ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ r, r = ((e₁ * rd₁ - e₃ * rc₁) * Φ + (e₁ * rd₂ - e₃ * rc₂) * Ψ) / Δ :=
    ⟨_, rfl⟩
  have hCc : C₁ * e₁ + C₂ * e₂ = rc₁ * Φ + rc₂ * Ψ := by
    rw [hC₁, hC₂, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet, hΔ]
    ring
  have hCd : C₁ * e₃ + C₂ * e₄ = rd₁ * Φ + rd₂ * Ψ := by
    rw [hC₁, hC₂, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet, hΔ]
    ring
  have hw := hu.1.linear_comb hv.1 C₁ C₂
  have hy := hXsol.add_homogeneous (hu.linear_comb hv C₁ C₂)
  have hXa' := (hX1 a ha).deltaDeriv_eq ha
  have hXb' := (hX1 _ hb.2).deltaDeriv_eq hb.2
  simp only [T.deltaIntegral_self, mul_zero, sub_zero] at hXa'
  rw [← hΦ, ← hΨ] at hXb'
  refine ⟨_, hy, ?_, ?_, fun t ht hat htb ↦ ?_⟩
  · rw [endBC_add hXsol.1 hw ha hb, endBC_comb (z := fun s ↦ C₁ * u s + C₂ * v s) (c := C₁)
      (d := C₂) hu.1 hv.1 ha hb _ _ _ _ (fun s _ ↦ rfl), ← he₁, ← he₂]
    simp only [endBC, T.deltaIntegral_self, mul_zero, sub_zero]
    rw [hXa', hXb', hΦσ, hΨσ]
    linear_combination c₃ * T.μ (T.σ b) * hφψ + hCc + Φ * hrc₁ + Ψ * hrc₂
  · rw [endBC_add hXsol.1 hw ha hb, endBC_comb (z := fun s ↦ C₁ * u s + C₂ * v s) (c := C₁)
      (d := C₂) hu.1 hv.1 ha hb _ _ _ _ (fun s _ ↦ rfl), ← he₃, ← he₄]
    simp only [endBC, T.deltaIntegral_self, mul_zero, sub_zero]
    rw [hXa', hXb', hΦσ, hΨσ]
    linear_combination d₃ * T.μ (T.σ b) * hφψ + hCd + Φ * hrd₁ + Ψ * hrd₂
  · -- the representation on `[a, σ²(b)]`
    have hm : min t (T.σ b) ∈ T := by
      rcases le_total t (T.σ b) with h' | h'
      · rw [min_eq_left h']; exact ht
      · rw [min_eq_right h']; exact hσbT
    have hI := deltaIntegral_split (f := fun s ↦ greenFun K U t s * h s)
      (l := (u t * (rc₁ * e₄ - rd₁ * e₂) + v t * (e₁ * rd₁ - e₃ * rc₁)) / Δ)
      (k := (u t * (rc₂ * e₄ - rd₂ * e₂) + v t * (e₁ * rd₂ - e₃ * rc₂)) / Δ)
      (l' := v t) (k' := -u t) hφr hψr haT hσbT hm (le_min hat haσb) (min_le_right _ _)
      (fun s hs has hsσ ↦ by
        have hsb : s ≤ b := le_of_not_gt fun hlt ↦
          (not_lt.mpr (T.sigma_le_of_lt hs hlt)) hsσ
        obtain ⟨hUs, -, -⟩ := hU s hs has hsb
        have e := hUs.eq_fundamental hyp ha hu hv hu0 hu1 hv0 hv1 t ht
        have hA := (eq_div_iff hdet).mpr (hUa s hs has hsb).1
        have hD := (eq_div_iff hdet).mpr (hUa s hs has hsb).2
        have hk := hKf s hs hsb t ht
        simp only [greenFun, hφ, hψ]
        by_cases hts : t ≤ s
        · have hsm : ¬ s < min t (T.σ b) := fun h' ↦ (not_lt.mpr hts) (lt_min_iff.mp h').1
          rw [ite_eq_left hts, ite_eq_right hsm, e, hA, hD]
          ring
        · have hsm : s < min t (T.σ b) := lt_min (not_le.mp hts) hsσ
          rw [ite_eq_right hts, ite_eq_left hsm, e, hA, hD, hk]
          ring)
    rw [hI, ← hΦ, ← hΨ]
    rcases le_or_gt t (T.σ b) with htσ | htσ
    · rw [min_eq_left htσ, hC₁, hC₂]
      ring
    · have htσσ : t = T.σ (T.σ b) := le_antisymm htb (T.sigma_le_of_lt ht htσ)
      rw [min_eq_right htσ.le, ← hΦ, ← hΨ, htσσ, hΦσ, hΨσ, hC₁, hC₂]
      linear_combination T.μ (T.σ b) * hφψ

/-- `t ↦ ∫_a^t Δτ / p(τ)` has `Δ`-derivative `1 / p`. -/
theorem hasDeltaDerivAt_integral_inv {p q : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) {a t : ℝ}
    (ha : a ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun t ↦ T.deltaIntegral (fun τ ↦ 1 / p τ) a t) (1 / p t) t :=
  T.hasDeltaDerivAt_deltaIntegral (by simpa only [one_div] using hyp.rdContinuous_inv_p) ha ht

/-- `p = 1`, `q = 0` satisfies the standing hypotheses. -/
theorem selfAdjointHyp_one_zero : SelfAdjointHyp T 1 0 :=
  ⟨isRdContinuous_const T (1 : ℝ), isRdContinuous_const T (0 : ℝ), fun _ _ ↦ one_ne_zero,
    by simpa using isRdContinuous_const T (1 : ℝ)⟩

/-- `∫_x^y Δτ / 1 = y - x`. -/
theorem deltaIntegral_inv_one {x y : ℝ} (hx : x ∈ T) (hy : y ∈ T) :
    T.deltaIntegral (fun τ ↦ 1 / (1 : ℝ → ℝ) τ) x y = y - x := by
  simp only [Pi.one_apply, div_one]
  rw [T.deltaIntegral_const hx hy, smul_eq_mul, mul_one]

/-- A `Δ`-derivative at an isolated point is a difference quotient. -/
theorem deltaDeriv_of_isolated {f : ℝ → ℝ} {t : ℝ} (h : T.IsIsolated t) :
    T.deltaDeriv f t = (f (T.σ t) - f t) / T.μ t := by
  have hcont : ContinuousWithinAt f (T : Set ℝ) t := by
    have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, s = t := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds h.1.2 h.2.2), self_mem_nhdsWithin]
        with s hs1 hs2
      by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact T.not_mem_of_rho_lt_of_lt hs1.1 h' hs2
      · exact T.not_mem_of_lt_of_lt_sigma h' hs1.2 hs2
    exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by rw [hs])
  rw [((T.hasDeltaDerivAt_iff_of_isRightScattered h.2).mpr ⟨hcont, rfl⟩).deltaDeriv_eq
    (T.mem_kappa_of_isRightScattered h.2), smul_eq_mul, div_eq_inv_mul]

/-- `Lx(t)` when `t` and `σ(t)` are isolated. -/
theorem L_eq_of_isolated {p q f : ℝ → ℝ} (hiso : ∀ t ∈ T, T.IsIsolated t) {t : ℝ}
    (ht : t ∈ T) :
    L T p q f t = (p (T.σ t) * ((f (T.σ (T.σ t)) - f (T.σ t)) / T.μ (T.σ t)) -
      p t * ((f (T.σ t) - f t) / T.μ t)) / T.μ t + q t * f (T.σ t) := by
  simp only [L, deltaDeriv_of_isolated (hiso t ht), quasiDeriv,
    deltaDeriv_of_isolated (hiso _ (T.sigma_mem ht))]

/-- The Cauchy function in terms of two solutions with nonzero Lagrange bracket (4.15). -/
theorem cauchy_eq_of_pair {p q φ ψ : ℝ → ℝ} {K : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hK : IsCauchyFunction T p q K) (hφ : IsSolution T p q 0 φ) (hψ : IsSolution T p q 0 ψ)
    {a : ℝ} (ha : a ∈ T.kappa) (hc : lagrangeBracket T p φ ψ a ≠ 0) {s t : ℝ}
    (hs : s ∈ T.kappa) (ht : t ∈ T) (hst : s ∈ kappa2 T ∨ T.σ s ≤ t) :
    K t s = (φ (T.σ s) * ψ t - ψ (T.σ s) * φ t) / lagrangeBracket T p φ ψ a := by
  have hWne : ∀ t ∈ T.kappa, wronskian T φ ψ t ≠ 0 := fun t ht h0 ↦ by
    have := lagrangeBracket_const hyp hφ hψ ha ht
    simp only [lagrangeBracket] at this
    rw [h0, mul_zero] at this
    exact hc this.symm
  rw [hK.eq_cauchyFormula hyp hφ hψ hWne hs ht hst, cauchyFormula]
  congr 1
  exact lagrangeBracket_const hyp hφ hψ ha hs

/-- `∫_a^b f ≥ 0` if `f ≥ 0` on `T ∩ [a, b)`. -/
theorem deltaIntegral_nonneg_of_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ T, a ≤ t → t < b → 0 ≤ f t) : 0 ≤ T.deltaIntegral f a b := by
  rw [T.deltaIntegral_of_le f hab]
  refine MeasureTheory.setIntegral_nonneg_of_ae_restrict ?_
  filter_upwards [MeasureTheory.ae_restrict_of_ae T.ae_mem_deltaMeasure,
    MeasureTheory.ae_restrict_mem measurableSet_Ico] with t ht htI
  exact h t ht htI.1 htI.2

/-- The sign of the kernel (4.39) when `p W(φ, ψ) < 0` and `φ, ψ ≥ 0`. -/
theorem phi_psi_kernel_nonpos {φ ψ : ℝ → ℝ} {c t s : ℝ} (hc : c < 0) (hφ : 0 ≤ φ t)
    (hψ : 0 ≤ ψ t) (hφσ : 0 ≤ φ (T.σ s)) (hψσ : 0 ≤ ψ (T.σ s)) :
    (if t ≤ s then φ t * ψ (T.σ s) / c else ψ t * φ (T.σ s) / c) ≤ 0 := by
  split_ifs
  · exact div_nonpos_iff.mpr (Or.inl ⟨mul_nonneg hφ hψσ, hc.le⟩)
  · exact div_nonpos_iff.mpr (Or.inl ⟨mul_nonneg hψ hφσ, hc.le⟩)

/-- Comparison via a Green's function: if `G ≤ 0`, `Lw = h ≤ 0` on `[a, b]` and the boundary
values of `w` are those of `k₁ ψ + k₂ φ` with `k₁, k₂ ≥ 0` and `φ, ψ ≥ 0`, then `w ≥ 0` on
`[a, σ²(b)]`. -/
theorem nonneg_of_isGreenFunction {p q h w φ ψ : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hyp : SelfAdjointHyp T p q) (hh : T.IsRdContinuous h)
    {a b c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (endBC T a b c₁ c₂ c₃ c₄) (endBC T a b d₁ d₂ d₃ d₄))
    (hG : IsGreenFunction T p q a b (endBC T a b c₁ c₂ c₃ c₄) (endBC T a b d₁ d₂ d₃ d₄) G)
    (hGn : ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → ∀ s ∈ T, a ≤ s → s ≤ b → G t s ≤ 0)
    (hhn : ∀ s ∈ T, a ≤ s → s ≤ b → h s ≤ 0) (hw : IsSolution T p q h w)
    (hφ : IsSolution T p q 0 φ) (hψ : IsSolution T p q 0 ψ)
    (hφn : ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 ≤ φ t)
    (hψn : ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 ≤ ψ t) {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁)
    (hk₂ : 0 ≤ k₂)
    (h1 : endBC T a b c₁ c₂ c₃ c₄ w =
      k₁ * endBC T a b c₁ c₂ c₃ c₄ ψ + k₂ * endBC T a b c₁ c₂ c₃ c₄ φ)
    (h2 : endBC T a b d₁ d₂ d₃ d₄ w =
      k₁ * endBC T a b d₁ d₂ d₃ d₄ ψ + k₂ * endBC T a b d₁ d₂ d₃ d₄ φ) :
    ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 ≤ w t := by
  obtain ⟨y, hy, hy1, hy2, hyG⟩ := hG h hh
  have hz := hy.add_homogeneous (hψ.linear_comb hφ k₁ k₂)
  have hcomb := hψ.1.linear_comb hφ.1 k₁ k₂
  have e := eq_of_endBC hyp hh ha hb hab htriv hz (hw.isSolutionOn hb)
    (by
      rw [endBC_add hy.1 hcomb ha hb, endBC_comb (z := fun s ↦ k₁ * ψ s + k₂ * φ s) (c := k₁)
        (d := k₂) hψ.1 hφ.1 ha hb _ _ _ _ (fun s _ ↦ rfl), hy1, h1]
      ring)
    (by
      rw [endBC_add hy.1 hcomb ha hb, endBC_comb (z := fun s ↦ k₁ * ψ s + k₂ * φ s) (c := k₁)
        (d := k₂) hψ.1 hφ.1 ha hb _ _ _ _ (fun s _ ↦ rfl), hy2, h2]
      ring)
  intro t ht hat htb
  rw [e t ht hat htb, hyG t ht hat htb]
  have hI : 0 ≤ T.deltaIntegral (fun s ↦ G t s * h s) a (T.σ b) :=
    deltaIntegral_nonneg_of_nonneg (hab.trans (T.le_sigma b)) fun s hs h3 h4 ↦ by
      have hsb : s ≤ b := le_of_not_gt fun hlt ↦ (not_lt.mpr (T.sigma_le_of_lt hs hlt)) h4
      exact mul_nonneg_of_nonpos_of_nonpos (hGn t ht hat htb s hs h3 hsb) (hhn s hs h3 hsb)
  have := mul_nonneg hk₁ (hψn t ht hat htb)
  have := mul_nonneg hk₂ (hφn t ht hat htb)
  linarith

/-- `Lw = Lu - Lv` with `w = u - v` as a solution with rd-continuous right-hand side. -/
theorem exists_isSolution_sub {p q u v : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hu : IsInD T p u)
    (hv : IsInD T p v) :
    ∃ h, T.IsRdContinuous h ∧ IsSolution T p q h (fun t ↦ 1 * u t + -1 * v t) ∧
      ∀ t ∈ kappa2 T, h t = L T p q u t - L T p q v t := by
  have hw := hu.linear_comb hv 1 (-1)
  obtain ⟨g, hg, hgL⟩ := hw.4
  refine ⟨fun t ↦ g t + q t * (1 * u (T.σ t) + -1 * v (T.σ t)),
    hg.add (hyp.rdContinuous_q.mul (IsRdContinuous.of_continuousOn hw.continuousOn).sigmaComp),
    ⟨hw, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · simp only [L]
    rw [hgL t ht]
  · beta_reduce
    rw [← hgL t ht]
    have := L_linear_comb (q := q) hu hv 1 (-1) ht
    simp only [L] at this ⊢
    linarith

/-- A continuous function without generalized zeros in `[a, B]` that is positive at `B` is
positive on `[a, B]` (`p > 0`). -/
theorem pos_of_no_genZero {p x : ℝ → ℝ} (hp : ∀ t ∈ T, 0 < p t)
    (hx : ContinuousOn x (T : Set ℝ)) {a B : ℝ} (hB : B ∈ T) (hxB : 0 < x B)
    (hz : ∀ t, ¬IsGenZeroIn T p x a B t) : ∀ t ∈ T, a ≤ t → t ≤ B → 0 < x t := by
  have key : ∀ t ∈ T, t ≤ B → a ≤ t → 0 < x t := by
    refine T.induction_left hB (fun _ ↦ hxB) ?_ ?_ ?_
    · intro t ht htB hls hS hρa
      have hρT := T.rho_mem ht
      have hat : a ≤ t := hρa.trans (T.rho_le t)
      have hxt := hS hat
      by_contra hle
      rw [not_lt] at hle
      rcases hle.lt_or_eq with hneg | hzero
      · refine hz t ⟨ht, hat, htB, Or.inr ⟨hρa.trans_lt hls.2, hls, ?_⟩⟩
        have := mul_pos (hp _ hρT) hxt
        nlinarith
      · exact hz _ ⟨hρT, hρa, (T.rho_le t).trans htB, Or.inl hzero⟩
    · intro t ht _ _ hS
      by_cases hat : a ≤ t
      · have hev : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, 0 < x s :=
          (hx t ht).eventually (lt_mem_nhds (hS hat))
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        exact ⟨δ, hδ, fun s hs hts hst _ ↦
          hball (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith) hs⟩
      · exact ⟨1, one_pos, fun s _ _ hst has ↦ absurd (has.trans hst.le) hat⟩
    · intro t ht htB hrd hnext hat
      have := (T.isRightDense_iff_nhdsWithin_Ioi_neBot ht).mp hrd
      have hge : 0 ≤ x t := by
        refine ge_of_tendsto ((hx t ht).tendsto.mono_left
          (nhdsWithin_mono t (inter_subset_left : (T : Set ℝ) ∩ Ioi t ⊆ T))) ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htB), self_mem_nhdsWithin]
          with s hs1 hs2
        exact (hnext s hs2.1 hs2.2 hs1.le (hat.trans (le_of_lt hs2.2))).le
      exact lt_of_le_of_ne hge fun h ↦ hz t ⟨ht, hat, htB.le, Or.inl h.symm⟩
  exact fun t ht h1 h2 ↦ key t ht h2 h1

/-- **Theorem 4.67.** If the homogeneous problem (4.34) has only the trivial solution, then for
`h ∈ C_rd` and constants `A, B` the problem (4.35) `Lx = h`, `αx(a) - βx^Δ(a) = A`,
`γx(σ²(b)) + δx^Δ(σ(b)) = B` has a solution, unique on `[a, σ²(b)]`. -/
theorem bvp_existsUnique {p q h : ℝ → ℝ} (hyp : SelfAdjointHyp T p q) (hh : T.IsRdContinuous h)
    {a b α β γ δ : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (bcLeft T α β a) (bcRight T γ δ b)) (A B : ℝ) :
    ∃ x, IsSolution T p q h x ∧ bcLeft T α β a x = A ∧ bcRight T γ δ b x = B ∧
      ∀ y, IsSolutionOn T p q h y a b → bcLeft T α β a y = A → bcRight T γ δ b y = B →
        ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → y t = x t := by
  rw [bcLeft_eq_endBC α β a b, bcRight_eq_endBC γ δ a b] at htriv ⊢
  obtain ⟨u, v, hu, hv, hu0, hu1, hv0, hv1, -⟩ := exists_fundamental hyp ha
  have hdet := (hasOnlyTrivial_endBC_iff hyp ha hb hu hv hu0 hu1 hv0 hv1 _ _ _ _ _ _ _ _).mp htriv
  obtain ⟨y₀, hy₀, -, -⟩ := exists_isSolution hyp hh ha 0 0
  obtain ⟨x, hx, h1, h2⟩ := exists_endBC ha hb hu hv hy₀ hdet A B
  exact ⟨x, hx, h1, h2, fun y hy hy1 hy2 ↦ eq_of_endBC hyp hh ha hb hab htriv hx hy
    (hy1.trans h1.symm) (hy2.trans h2.symm)⟩

/-- **Exercise 4.69.** For `q = 0`, (4.34) has only the trivial solution if and only if
`D = αγ ∫_a^{σ²(b)} Δs / p(s) + βγ / p(a) + αδ / p(σ(b)) ≠ 0`. -/
theorem hasOnlyTrivial_q_zero_iff {p : ℝ → ℝ} (hyp : SelfAdjointHyp T p 0) {a b α β γ δ : ℝ}
    (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (_hab : a ≤ b) :
    HasOnlyTrivialSolution T p 0 (bcLeft T α β a) (bcRight T γ δ b) ↔
      α * γ * T.deltaIntegral (fun s ↦ 1 / p s) a (T.σ (T.σ b)) + β * γ / p a +
        α * δ / p (T.σ b) ≠ 0 := by
  have haT := T.kappa_subset ha
  have hbT := T.kappa_subset hb.1
  have hσbT := T.sigma_mem hbT
  have hpa := hyp.ne_zero a haT
  have hpσ := hyp.ne_zero _ hσbT
  obtain ⟨h1, hP, -⟩ := fundamental_integral_inv hyp haT
  have hud : ∀ t, T.HasDeltaDerivAt (fun _ ↦ (1 : ℝ)) 0 t := fun t ↦ hasDeltaDerivAt_const T 1 t
  have hvd : ∀ t ∈ T, T.HasDeltaDerivAt
      (fun s ↦ p a * T.deltaIntegral (fun τ ↦ 1 / p τ) a s +
        0 * T.deltaIntegral (fun τ ↦ 1 / p τ) a s) (p a * (1 / p t) + 0 * (1 / p t)) t :=
    fun t ht ↦ ((hasDeltaDerivAt_integral_inv hyp haT ht).const_mul (p a)).add
      ((hasDeltaDerivAt_integral_inv hyp haT ht).const_mul 0)
  have key : ∀ X : ℝ, X = p a * (α * γ * T.deltaIntegral (fun s ↦ 1 / p s) a (T.σ (T.σ b)) +
      β * γ / p a + α * δ / p (T.σ b)) → (X ≠ 0 ↔ α * γ * T.deltaIntegral (fun s ↦ 1 / p s) a
        (T.σ (T.σ b)) + β * γ / p a + α * δ / p (T.σ b) ≠ 0) := fun X hX ↦ by
    rw [hX]
    exact ⟨fun h hD ↦ h (by rw [hD, mul_zero]), fun h ↦ mul_ne_zero hpa h⟩
  rw [bcLeft_eq_endBC α β a b, bcRight_eq_endBC γ δ a b,
    hasOnlyTrivial_endBC_iff hyp ha hb h1 (hP.linear_comb hP (p a) 0) rfl
      ((hud a).deltaDeriv_eq ha) (by simp)
      (by rw [(hvd a haT).deltaDeriv_eq ha]; field_simp; ring)]
  refine key _ ?_
  simp only [endBC]
  rw [(hud a).deltaDeriv_eq ha, (hud _).deltaDeriv_eq hb.2, (hvd a haT).deltaDeriv_eq ha,
    (hvd _ hσbT).deltaDeriv_eq hb.2, T.deltaIntegral_self]
  field_simp
  ring

/-- **Theorem 4.70** (Green's function for general two point BVPs). Assume (4.34) has only the
trivial solution, let `K` be the Cauchy function, and for `s ∈ [a, b]` let `U(·, s)` solve
(4.38): `L U(·, s) = 0`, `αU(a, s) - βU^Δ(a, s) = 0`,
`γU(σ²(b), s) + δU^Δ(σ(b), s) = -γK(σ²(b), s) - δK^Δ(σ(b), s)`. Then `V = U + K` solves (4.1)
and satisfies the second boundary condition, and `G = greenFun K U` is a Green's function. -/
theorem isGreenFunction_greenFun {p q : ℝ → ℝ} {K U : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    {a b α β γ δ : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (bcLeft T α β a) (bcRight T γ δ b))
    (hK : IsCauchyFunction T p q K)
    (hU : ∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ U t s) ∧
      bcLeft T α β a (fun t ↦ U t s) = 0 ∧
      bcRight T γ δ b (fun t ↦ U t s) = -bcRight T γ δ b (fun t ↦ K t s)) :
    (∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ U t s + K t s) ∧
      bcRight T γ δ b (fun t ↦ U t s + K t s) = 0) ∧
    IsGreenFunction T p q a b (bcLeft T α β a) (bcRight T γ δ b) (greenFun K U) := by
  have hKs : ∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ K t s) :=
    fun s hs _ hsb ↦ (hK s (mem_kappa_of_le hs hb.1 hsb)).1
  rw [bcLeft_eq_endBC α β a b, bcRight_eq_endBC γ δ a b] at htriv hU ⊢
  refine ⟨fun s hs has hsb ↦ ?_,
    isGreenFunction_endBC hyp ha hb hab htriv hK fun s hs has hsb ↦ ?_⟩
  · obtain ⟨hUs, -, h2⟩ := hU s hs has hsb
    refine ⟨hUs.add_homogeneous (hKs s hs has hsb), ?_⟩
    rw [endBC_add hUs.1 (hKs s hs has hsb).1 ha hb, h2]
    ring
  · obtain ⟨hUs, h1, h2⟩ := hU s hs has hsb
    refine ⟨hUs, by rw [h1]; ring, ?_⟩
    rw [h2]
    simp only [endBC]
    ring

/-- **Exercise 4.71** (jump condition). At a right-dense `s ∈ (a, σ²(b))`,
`G^Δ(s⁺, s) - G^Δ(s⁻, s) = 1 / p(s)`, i.e. `V^Δ(s, s) - U^Δ(s, s) = 1 / p(s)`. -/
theorem greenFun_jump {p q : ℝ → ℝ} {K U : ℝ → ℝ → ℝ} (_hyp : SelfAdjointHyp T p q)
    (hK : IsCauchyFunction T p q K) {s : ℝ} (hs : s ∈ T.kappa) (hσ : T.σ s = s)
    (hU : IsSolution T p q 0 (fun t ↦ U t s)) :
    T.deltaDeriv (fun t ↦ U t s + K t s) s - T.deltaDeriv (fun t ↦ U t s) s = 1 / p s := by
  have hKs := hK s hs
  have hσκ : T.σ s ∈ T.kappa := by rw [hσ]; exact hs
  have h3 := hKs.2.2 hσκ
  rw [hσ] at h3
  rw [deltaDeriv_eq_comb (z := fun t ↦ U t s + K t s) (c := 1) (d := 1) hU.1 hKs.1.1 hs
    (fun r _ ↦ by ring), h3]
  ring

/-- **Exercise 4.72.** If every point of `T` is isolated, then Green's function of
Theorem 4.70 satisfies `L G(·, s)(t) = δ_{ts} / μ(t)` for `s, t ∈ [a, b]`. -/
theorem L_greenFun_isolated {p q : ℝ → ℝ} {K U : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hiso : ∀ t ∈ T, T.IsIsolated t) {a b : ℝ} (_ha : a ∈ T.kappa) (hb : b ∈ kappa2 T)
    (_hab : a ≤ b) (hK : IsCauchyFunction T p q K)
    (hU : ∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ U t s)) {s t : ℝ} (hs : s ∈ T)
    (has : a ≤ s) (hsb : s ≤ b) (ht : t ∈ T) (_hat : a ≤ t) (htb : t ≤ b) :
    L T p q (fun r ↦ greenFun K U r s) t = if t = s then 1 / T.μ t else 0 := by
  have hsκ : s ∈ T.kappa := mem_kappa_of_le hs hb.1 hsb
  have htκ2 : t ∈ kappa2 T := mem_kappa2_of_le ht hb htb
  have hKs := hK s hsκ
  have hUs := hU s hs has hsb
  have hVs := hUs.add_homogeneous hKs.1
  have hLU := hUs.2 t htκ2
  have hLV := hVs.2 t htκ2
  have hσt := T.sigma_mem ht
  rw [L_eq_of_isolated hiso ht] at hLU hLV ⊢
  simp only [greenFun, Pi.zero_apply] at hLU hLV ⊢
  have hlt : ∀ r ∈ T, r < T.σ r := fun r hr ↦ (hiso r hr).2.2
  rcases lt_trichotomy t s with hts | rfl | hst
  · have h1 : T.σ t ≤ s := T.sigma_le_of_lt hs hts
    rw [ite_eq_left hts.le, ite_eq_left h1, ite_eq_right hts.ne]
    by_cases h3 : T.σ (T.σ t) ≤ s
    · rw [ite_eq_left h3]
      exact hLU
    · have hseq : T.σ t = s := by
        by_contra hne
        exact T.not_mem_of_lt_of_lt_sigma (lt_of_le_of_ne h1 hne) (not_le.mp h3) hs
      have hK0 : K (T.σ (T.σ t)) s = 0 := by rw [hseq]; exact hKs.2.1
      rw [ite_eq_right h3, hK0, add_zero]
      exact hLU
  · have h1 : ¬T.σ t ≤ t := not_le.mpr (hlt t ht)
    have h2 : ¬T.σ (T.σ t) ≤ t := not_le.mpr ((hlt t ht).trans (hlt _ hσt))
    have hσκ : T.σ t ∈ T.kappa := T.mem_kappa_of_isRightScattered (hiso _ hσt).2
    have hKd := hKs.2.2 hσκ
    rw [deltaDeriv_of_isolated (hiso _ hσt), hKs.2.1] at hKd
    rw [ite_eq_left le_rfl, ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl, hKs.2.1]
    have hpp : p (T.σ t) * (p (T.σ t))⁻¹ = 1 := mul_inv_cancel₀ (hyp.ne_zero _ hσt)
    linear_combination hLU + p (T.σ t) / T.μ t * hKd + 1 / T.μ t * hpp
  · have h1 : ¬t ≤ s := not_le.mpr hst
    have h2 : ¬T.σ t ≤ s := not_le.mpr (hst.trans (hlt t ht))
    have h3 : ¬T.σ (T.σ t) ≤ s := not_le.mpr ((hst.trans (hlt t ht)).trans (hlt _ hσt))
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right hst.ne']
    exact hLV

/-- **Theorem 4.73.** Assume (4.34) has only the trivial solution. Let `φ` solve (4.1) with
`φ(a) = β`, `φ^Δ(a) = α`, and `ψ` solve (4.1) with `ψ(σ²(b)) = δ`, `ψ^Δ(σ(b)) = -γ`, and let
`c = p W(φ, ψ)` (a nonzero constant). Then (4.39)
`G(t, s) = φ(t) ψ(σ(s)) / c` for `t ≤ s`, `G(t, s) = ψ(t) φ(σ(s)) / c` for `t ≥ σ(s)` is a
Green's function for (4.34). -/
theorem isGreenFunction_phi_psi {p q φ ψ : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    {a b α β γ δ : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (bcLeft T α β a) (bcRight T γ δ b))
    (hφ : IsSolution T p q 0 φ) (hφa : φ a = β) (hφa' : T.deltaDeriv φ a = α)
    (hψ : IsSolution T p q 0 ψ) (hψb : ψ (T.σ (T.σ b)) = δ) (hψb' : T.deltaDeriv ψ (T.σ b) = -γ) :
    lagrangeBracket T p φ ψ a ≠ 0 ∧
    IsGreenFunction T p q a b (bcLeft T α β a) (bcRight T γ δ b)
      (fun t s ↦ if t ≤ s then φ t * ψ (T.σ s) / lagrangeBracket T p φ ψ a
        else ψ t * φ (T.σ s) / lagrangeBracket T p φ ψ a) := by
  have haT := T.kappa_subset ha
  have hbT := T.kappa_subset hb.1
  have hσbT := T.sigma_mem hbT
  have hσσT := T.sigma_mem hσbT
  have hpσ := hyp.ne_zero _ hσbT
  -- `B₂ φ = -W(φ, ψ)(σ(b))`
  have hW : bcRight T γ δ b φ = -wronskian T φ ψ (T.σ b) := by
    have eφ := (hφ.1.1 _ hb.2).hasDeltaDerivAt.apply_sigma hσbT
    have eψ := (hψ.1.1 _ hb.2).hasDeltaDerivAt.apply_sigma hσbT
    rw [smul_eq_mul] at eφ eψ
    rw [hψb, hψb'] at eψ
    simp only [bcRight, wronskian]
    rw [hψb']
    linear_combination γ * eφ + T.deltaDeriv φ (T.σ b) * eψ
  have hc : lagrangeBracket T p φ ψ a = p (T.σ b) * wronskian T φ ψ (T.σ b) :=
    lagrangeBracket_const hyp hφ hψ hb.2 ha
  have h0 : T.IsRdContinuous (0 : ℝ → ℝ) := isRdContinuous_const T (0 : ℝ)
  have hcne : lagrangeBracket T p φ ψ a ≠ 0 := by
    intro hc0
    rw [hc] at hc0
    have hW0 : wronskian T φ ψ (T.σ b) = 0 := (mul_eq_zero.mp hc0).resolve_left hpσ
    have hφ0 := htriv φ hφ (by simp only [bcLeft]; rw [hφa, hφa']; ring)
      (by rw [hW, hW0, neg_zero])
    have hβ : β = 0 := by rw [← hφa]; exact hφ0 a haT
    have hα : α = 0 := by rw [← hφa']; exact deltaDeriv_eq_zero_of_eq_zero hφ0 ha
    have hψ0 := htriv ψ hψ (by simp only [bcLeft]; rw [hα, hβ]; ring)
      (by simp only [bcRight]; rw [hψb, hψb']; ring)
    have hδ : δ = 0 := by rw [← hψb]; exact hψ0 _ hσσT
    have hγ : γ = 0 := by
      have := deltaDeriv_eq_zero_of_eq_zero hψ0 hb.2
      rw [hψb'] at this
      linarith
    obtain ⟨w, hw, hw0, -⟩ := exists_isSolution hyp h0 ha 1 0
    have hw' := htriv w hw (by simp only [bcLeft]; rw [hα, hβ]; ring)
      (by simp only [bcRight]; rw [hγ, hδ]; ring)
    have := hw' a haT
    rw [hw0] at this
    exact one_ne_zero this
  refine ⟨hcne, ?_⟩
  set c := lagrangeBracket T p φ ψ a with hcdef
  obtain ⟨K, hK⟩ := exists_isCauchyFunction hyp
  have hWne : ∀ t ∈ T.kappa, wronskian T φ ψ t ≠ 0 := fun t ht h0 ↦ by
    have := lagrangeBracket_const hyp hφ hψ ha ht
    simp only [lagrangeBracket] at this
    rw [h0, mul_zero] at this
    exact hcne this.symm
  have hKf : ∀ s ∈ T, s ≤ b → ∀ t ∈ T, K t s = (φ (T.σ s) * ψ t - ψ (T.σ s) * φ t) / c := by
    intro s hs hsb t ht
    have hsκ := mem_kappa_of_le hs hb.1 hsb
    rw [hK.eq_cauchyFormula hyp hφ hψ hWne hsκ ht (Or.inl (mem_kappa2_of_le hs hb hsb)),
      cauchyFormula]
    congr 1
    exact lagrangeBracket_const hyp hφ hψ ha hsκ
  have hG := (isGreenFunction_greenFun (U := fun t s ↦ φ t * ψ (T.σ s) / c) hyp ha hb hab htriv
    hK (fun s hs has hsb ↦ ?_)).2
  · refine hG.congr hab fun t ht _ _ s hs _ hsb ↦ ?_
    simp only [greenFun]
    split_ifs
    · rfl
    · rw [hKf s hs hsb t ht]
      ring
  · have e : (fun t ↦ φ t * ψ (T.σ s) / c) = fun t ↦ ψ (T.σ s) / c * φ t + 0 * φ t := by
      funext t
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [e]
      exact hφ.linear_comb hφ _ _
    · rw [bcLeft_eq_endBC α β a b, endBC_comb (z := fun t ↦ φ t * ψ (T.σ s) / c)
        (c := ψ (T.σ s) / c) (d := 0) hφ.1 hφ.1 ha hb _ _ _ _ (fun r _ ↦ by ring)]
      simp only [endBC]
      rw [hφa, hφa']
      ring
    · rw [bcRight_eq_endBC γ δ a b, endBC_comb (z := fun t ↦ φ t * ψ (T.σ s) / c)
        (c := ψ (T.σ s) / c) (d := 0) hφ.1 hφ.1 ha hb _ _ _ _ (fun r _ ↦ by ring),
        endBC_comb (z := fun t ↦ K t s) (c := φ (T.σ s) / c) (d := -(ψ (T.σ s) / c)) hψ.1 hφ.1
          ha hb _ _ _ _ (fun r hr ↦ by rw [hKf s hs hsb r hr]; ring)]
      simp only [endBC]
      rw [hψb, hψb']
      ring

/-- **Theorem 4.73** (symmetry). The Green's function (4.39) satisfies
`G(σ(t), s) = G(σ(s), t)` for `s, t ∈ [a, b]`. -/
theorem green_symm {φ ψ : ℝ → ℝ} (c : ℝ) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    let G : ℝ → ℝ → ℝ := fun t s ↦ if t ≤ s then φ t * ψ (T.σ s) / c else ψ t * φ (T.σ s) / c
    G (T.σ t) s = G (T.σ s) t := by
  intro G
  simp only [G]
  rcases lt_trichotomy t s with hts | rfl | hst
  · have h1 : T.σ t ≤ s := T.sigma_le_of_lt hs hts
    have h2 : ¬T.σ s ≤ t := fun h ↦ absurd (hts.trans_le (T.le_sigma s)) (not_lt.mpr h)
    rw [ite_eq_left h1, ite_eq_right h2]
    ring
  · rfl
  · have h1 : ¬T.σ t ≤ s := fun h ↦ absurd (hst.trans_le (T.le_sigma t)) (not_lt.mpr h)
    have h2 : T.σ s ≤ t := T.sigma_le_of_lt ht hst
    rw [ite_eq_right h1, ite_eq_left h2]
    ring

/-- **Corollary 4.74** (Green's function for the conjugate problem). Assume
(4.40) `Lx = 0`, `x(a) = x(σ²(b)) = 0` has only the trivial solution, and for `s ∈ [a, b]` let
`U(·, s)` solve `L U(·, s) = 0`, `U(a, s) = 0`, `U(σ²(b), s) = -K(σ²(b), s)`. Then
`G = greenFun K U` is a Green's function for (4.40), and `V(σ²(b), s) = 0`. -/
theorem isGreenFunction_conjugate {p q : ℝ → ℝ} {K U : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (fun x ↦ x a) (fun x ↦ x (T.σ (T.σ b))))
    (hK : IsCauchyFunction T p q K)
    (hU : ∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ U t s) ∧ U a s = 0 ∧
      U (T.σ (T.σ b)) s = -K (T.σ (T.σ b)) s) :
    (∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ U t s + K t s) ∧
      U (T.σ (T.σ b)) s + K (T.σ (T.σ b)) s = 0) ∧
    IsGreenFunction T p q a b (fun x ↦ x a) (fun x ↦ x (T.σ (T.σ b))) (greenFun K U) := by
  have hKs : ∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ K t s) :=
    fun s hs _ hsb ↦ (hK s (mem_kappa_of_le hs hb.1 hsb)).1
  rw [evalLeft_eq_endBC a b, evalRight_eq_endBC a b] at htriv ⊢
  refine ⟨fun s hs has hsb ↦ ⟨(hU s hs has hsb).1.add_homogeneous (hKs s hs has hsb), ?_⟩,
    isGreenFunction_endBC hyp ha hb hab htriv hK fun s hs has hsb ↦ ?_⟩
  · rw [(hU s hs has hsb).2.2]
    ring
  · obtain ⟨hUs, h1, h2⟩ := hU s hs has hsb
    refine ⟨hUs, ?_, ?_⟩
    · simp only [endBC]
      rw [h1]
      ring
    · simp only [endBC]
      rw [h2]
      ring

/-- **Corollary 4.75.** For `q = 0` (and `∫_a^{σ²(b)} Δτ / p(τ) ≠ 0`, Exercise 4.69), Green's
function of the conjugate problem (4.40) is
`G(t, s) = -(∫_a^t Δτ/p)(∫_{σ(s)}^{σ²(b)} Δτ/p) / ∫_a^{σ²(b)} Δτ/p` for `t ≤ s` and
`G(t, s) = -(∫_a^{σ(s)} Δτ/p)(∫_t^{σ²(b)} Δτ/p) / ∫_a^{σ²(b)} Δτ/p` for `t ≥ σ(s)`. -/
theorem isGreenFunction_conjugate_q_zero {p : ℝ → ℝ} (hyp : SelfAdjointHyp T p 0) {a b : ℝ}
    (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (hD : T.deltaIntegral (fun τ ↦ 1 / p τ) a (T.σ (T.σ b)) ≠ 0) :
    IsGreenFunction T p 0 a b (fun x ↦ x a) (fun x ↦ x (T.σ (T.σ b))) (fun t s ↦
      if t ≤ s then
        -(T.deltaIntegral (fun τ ↦ 1 / p τ) a t *
          T.deltaIntegral (fun τ ↦ 1 / p τ) (T.σ s) (T.σ (T.σ b))) /
          T.deltaIntegral (fun τ ↦ 1 / p τ) a (T.σ (T.σ b))
      else
        -(T.deltaIntegral (fun τ ↦ 1 / p τ) a (T.σ s) *
          T.deltaIntegral (fun τ ↦ 1 / p τ) t (T.σ (T.σ b))) /
          T.deltaIntegral (fun τ ↦ 1 / p τ) a (T.σ (T.σ b))) := by
  have haT := T.kappa_subset ha
  have hbT := T.kappa_subset hb.1
  have hσbT := T.sigma_mem hbT
  have hσσT := T.sigma_mem hσbT
  have hpa := hyp.ne_zero a haT
  have hpσ := hyp.ne_zero _ hσbT
  have hrd : T.IsRdContinuous (fun τ ↦ 1 / p τ) := by
    simpa only [one_div] using hyp.rdContinuous_inv_p
  obtain ⟨h1, hP, -⟩ := fundamental_integral_inv hyp haT
  set D := T.deltaIntegral (fun τ ↦ 1 / p τ) a (T.σ (T.σ b)) with hDdef
  have hsplit : ∀ x ∈ T, T.deltaIntegral (fun τ ↦ 1 / p τ) x (T.σ (T.σ b)) =
      D - T.deltaIntegral (fun τ ↦ 1 / p τ) a x := fun x hx ↦ by
    rw [hDdef, ← T.deltaIntegral_add_adjacent hrd haT hx hσσT]
    ring
  have hPd := fun t (ht : t ∈ T) ↦ hasDeltaDerivAt_integral_inv hyp haT ht
  have hφd : ∀ t ∈ T, T.HasDeltaDerivAt
      (fun s ↦ p a * T.deltaIntegral (fun τ ↦ 1 / p τ) a s +
        0 * T.deltaIntegral (fun τ ↦ 1 / p τ) a s) (p a * (1 / p t) + 0 * (1 / p t)) t :=
    fun t ht ↦ ((hPd t ht).const_mul (p a)).add ((hPd t ht).const_mul 0)
  have hψd : ∀ t ∈ T, T.HasDeltaDerivAt
      (fun s ↦ p (T.σ b) * D * 1 + -p (T.σ b) * T.deltaIntegral (fun τ ↦ 1 / p τ) a s)
      (p (T.σ b) * D * 0 + -p (T.σ b) * (1 / p t)) t :=
    fun t ht ↦ ((hasDeltaDerivAt_const T (1 : ℝ) t).const_mul _).add ((hPd t ht).const_mul _)
  have htriv : HasOnlyTrivialSolution T p 0 (bcLeft T 1 0 a) (bcRight T 1 0 b) := by
    rw [hasOnlyTrivial_q_zero_iff hyp ha hb hab]
    convert hD using 1
    ring
  obtain ⟨-, hG⟩ := isGreenFunction_phi_psi hyp ha hb hab htriv (hP.linear_comb hP (p a) 0)
    (by simp) (by rw [(hφd a haT).deltaDeriv_eq ha]; field_simp; ring)
    (h1.linear_comb hP (p (T.σ b) * D) (-p (T.σ b))) (by rw [← hDdef]; ring)
    (by rw [(hψd _ hσbT).deltaDeriv_eq hb.2]; field_simp; ring)
  have e1 : bcLeft T 1 0 a = fun x ↦ x a := by
    funext x
    simp [bcLeft]
  have e2 : bcRight T 1 0 b = fun x ↦ x (T.σ (T.σ b)) := by
    funext x
    simp [bcRight]
  rw [e1, e2] at hG
  have hc : lagrangeBracket T p
      (fun s ↦ p a * T.deltaIntegral (fun τ ↦ 1 / p τ) a s +
        0 * T.deltaIntegral (fun τ ↦ 1 / p τ) a s)
      (fun s ↦ p (T.σ b) * D * 1 + -p (T.σ b) * T.deltaIntegral (fun τ ↦ 1 / p τ) a s) a =
      -(p a * p (T.σ b) * D) := by
    simp only [lagrangeBracket, wronskian]
    rw [(hφd a haT).deltaDeriv_eq ha, T.deltaIntegral_self]
    field_simp
    ring
  refine hG.congr hab fun t ht _ _ s hs _ _ ↦ ?_
  rw [hc, hsplit _ (T.sigma_mem hs), hsplit t ht]
  split_ifs
  · field_simp
    ring
  · field_simp
    ring

/-- **Corollary 4.76.** Green's function of `x^ΔΔ = 0`, `x(a) = x(σ²(b)) = 0` is
`G(t, s) = -(t - a)(σ²(b) - σ(s)) / (σ²(b) - a)` for `t ≤ s` and
`G(t, s) = -(σ(s) - a)(σ²(b) - t) / (σ²(b) - a)` for `t ≥ σ(s)`. -/
theorem isGreenFunction_conjugate_one {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T)
    (hab : a ≤ b) :
    IsGreenFunction T 1 0 a b (fun x ↦ x a) (fun x ↦ x (T.σ (T.σ b))) (fun t s ↦
      if t ≤ s then -((t - a) * (T.σ (T.σ b) - T.σ s)) / (T.σ (T.σ b) - a)
      else -((T.σ s - a) * (T.σ (T.σ b) - t)) / (T.σ (T.σ b) - a)) := by
  have haT := T.kappa_subset ha
  have hbT := T.kappa_subset hb.1
  have hσbT := T.sigma_mem hbT
  have hσσT := T.sigma_mem hσbT
  rcases (hab.trans ((T.le_sigma b).trans (T.le_sigma _))).lt_or_eq with hlt | heq
  · refine (isGreenFunction_conjugate_q_zero selfAdjointHyp_one_zero ha hb hab
      (by rw [deltaIntegral_inv_one haT hσσT]; exact sub_ne_zero.mpr hlt.ne')).congr hab
      fun t ht _ _ s hs _ _ ↦ ?_
    have hσs := T.sigma_mem hs
    rw [deltaIntegral_inv_one haT ht, deltaIntegral_inv_one hσs hσσT,
      deltaIntegral_inv_one haT hσσT, deltaIntegral_inv_one haT hσs,
      deltaIntegral_inv_one ht hσσT]
  · -- degenerate case `a = σ²(b)`
    have hσb : T.σ b = a := le_antisymm (heq ▸ T.le_sigma _) (hab.trans (T.le_sigma b))
    intro h hh
    obtain ⟨x, hx, hx0, -⟩ := exists_isSolution selfAdjointHyp_one_zero hh ha 0 0
    refine ⟨x, hx, hx0, by rw [← heq]; exact hx0, fun t _ hat htb ↦ ?_⟩
    rw [le_antisymm (htb.trans heq.symm.le) hat, hx0, hσb, T.deltaIntegral_self]

/-- **Theorem 4.80.** Let `p > 0`, `a < σ²(b)`, and let (4.1) be disconjugate on `[a, σ²(b)]`. Then the
conjugate problem (4.40) has only the trivial solution, and its Green's function (Corollary 4.74)
satisfies `G ≤ 0` on `[a, σ²(b)] × [a, b]`, and `G(t, s) < 0` for `t ∈ (a, σ²(b))`,
`s ∈ (a, b)` with `σ(s) < σ²(b)`. -/
theorem greenFun_conjugate_neg {p q : ℝ → ℝ} {K U : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (haσ : a < T.σ (T.σ b)) (hdis : IsDisconjugateOn T p q a (T.σ (T.σ b)))
    (hK : IsCauchyFunction T p q K)
    (hU : ∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ U t s) ∧ U a s = 0 ∧
      U (T.σ (T.σ b)) s = -K (T.σ (T.σ b)) s) :
    HasOnlyTrivialSolution T p q (fun x ↦ x a) (fun x ↦ x (T.σ (T.σ b))) ∧
    (∀ t ∈ T, ∀ s ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → a ≤ s → s ≤ b → greenFun K U t s ≤ 0) ∧
    ∀ t ∈ T, ∀ s ∈ T, a < t → t < T.σ (T.σ b) → a < s → s < b → T.σ s < T.σ (T.σ b) →
      greenFun K U t s < 0 := by
  have haT := T.kappa_subset ha
  have hbT := T.kappa_subset hb.1
  have hσbT := T.sigma_mem hbT
  have hσσT := T.sigma_mem hσbT
  obtain ⟨φ, ψ, hφ, hψ, hφ0, hφ1, hψB, -, hφpos, hψpos⟩ :=
    exists_pos_pair_of_disconjugate hyp hp haT hb hab hdis
  have htriv : HasOnlyTrivialSolution T p q (fun x ↦ x a) (fun x ↦ x (T.σ (T.σ b))) :=
    fun x hx h1 h2 ↦ hdis x hx ⟨a, _, haσ, ⟨haT, le_rfl, haσ.le, Or.inl h1⟩,
      ⟨hσσT, haσ.le, le_rfl, Or.inl h2⟩⟩
  have hc : lagrangeBracket T p φ ψ a = -(p a * ψ a) := by
    simp only [lagrangeBracket, wronskian]
    rw [hφ0, hφ1]
    ring
  have hcneg : lagrangeBracket T p φ ψ a < 0 := by
    rw [hc]
    have := mul_pos (hp a haT) (hψpos a haT le_rfl haσ)
    linarith
  set c := lagrangeBracket T p φ ψ a with hcdef
  have hφn : ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 ≤ φ t := fun t ht h1 h2 ↦ by
    rcases h1.lt_or_eq with h | rfl
    · exact (hφpos t ht h h2).le
    · rw [hφ0]
  have hψn : ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 ≤ ψ t := fun t ht h1 h2 ↦ by
    rcases h2.lt_or_eq with h | rfl
    · exact (hψpos t ht h1 h).le
    · rw [hψB]
  have hKf : ∀ s ∈ T, s ≤ b → ∀ t ∈ T, K t s = (φ (T.σ s) * ψ t - ψ (T.σ s) * φ t) / c :=
    fun s hs hsb t ht ↦ cauchy_eq_of_pair hyp hK hφ hψ ha hcneg.ne
      (mem_kappa_of_le hs hb.1 hsb) ht (Or.inl (mem_kappa2_of_le hs hb hsb))
  have hUf : ∀ s ∈ T, a ≤ s → s ≤ b → ∀ t ∈ T, U t s = φ t * ψ (T.σ s) / c := by
    intro s hs has hsb
    obtain ⟨hUs, hU0, hUB⟩ := hU s hs has hsb
    have hz := htriv _ (hUs.linear_comb hφ 1 (-(ψ (T.σ s) / c)))
      (by beta_reduce; rw [hU0, hφ0]; ring)
      (by beta_reduce; rw [hUB, hKf s hs hsb _ hσσT, hψB]; ring)
    intro t ht
    linear_combination hz t ht
  have hGf : ∀ t ∈ T, ∀ s ∈ T, a ≤ s → s ≤ b →
      greenFun K U t s = if t ≤ s then φ t * ψ (T.σ s) / c else ψ t * φ (T.σ s) / c := by
    intro t ht s hs has hsb
    simp only [greenFun]
    rw [hUf s hs has hsb t ht]
    split_ifs
    · rfl
    · rw [hKf s hs hsb t ht]
      ring
  have hσs : ∀ s ∈ T, a ≤ s → s ≤ b → a ≤ T.σ s ∧ T.σ s ≤ T.σ (T.σ b) := fun s hs has hsb ↦
    ⟨has.trans (T.le_sigma s), (T.sigma_mono hbT hsb).trans (T.le_sigma _)⟩
  refine ⟨htriv, fun t ht s hs hat htb has hsb ↦ ?_, fun t ht s hs hat htb has hsb hσ ↦ ?_⟩
  · rw [hGf t ht s hs has hsb]
    exact phi_psi_kernel_nonpos hcneg (hφn t ht hat htb) (hψn t ht hat htb)
      (hφn _ (T.sigma_mem hs) (hσs s hs has hsb).1 (hσs s hs has hsb).2)
      (hψn _ (T.sigma_mem hs) (hσs s hs has hsb).1 (hσs s hs has hsb).2)
  · rw [hGf t ht s hs has.le hsb.le]
    split_ifs
    · exact div_neg_of_pos_of_neg (mul_pos (hφpos t ht hat htb.le)
        (hψpos _ (T.sigma_mem hs) (hσs s hs has.le hsb.le).1 hσ)) hcneg
    · exact div_neg_of_pos_of_neg (mul_pos (hψpos t ht hat.le htb)
        (hφpos _ (T.sigma_mem hs) (has.trans_le (T.le_sigma s)) (hσs s hs has.le hsb.le).2))
        hcneg

/-- **Theorem 4.81** (comparison theorem for conjugate BVPs). Let `p > 0` and let (4.1) be
disconjugate on `[a, σ²(b)]`. If `u, v ∈ 𝔻` satisfy `Lu ≤ Lv` on `[a, b]`, `u(a) ≥ v(a)` and
`u(σ²(b)) ≥ v(σ²(b))`, then `u ≥ v` on `[a, σ²(b)]`. -/
theorem comparison_conjugate {p q u v : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (hdis : IsDisconjugateOn T p q a (T.σ (T.σ b))) (hu : IsInD T p u) (hv : IsInD T p v)
    (hL : ∀ t ∈ T, a ≤ t → t ≤ b → L T p q u t ≤ L T p q v t) (ha' : v a ≤ u a)
    (hb' : v (T.σ (T.σ b)) ≤ u (T.σ (T.σ b))) :
    ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → v t ≤ u t := by
  have haT := T.kappa_subset ha
  have hbT := T.kappa_subset hb.1
  have hσbT := T.sigma_mem hbT
  have hσσT := T.sigma_mem hσbT
  rcases (hab.trans ((T.le_sigma b).trans (T.le_sigma _))).lt_or_eq with haσ | heq
  swap
  · intro t _ h1 h2
    rw [le_antisymm (h2.trans heq.symm.le) h1]
    exact ha'
  obtain ⟨φ, ψ, hφ, hψ, hφ0, hφ1, hψB, hψ1, hφpos, hψpos⟩ :=
    exists_pos_pair_of_disconjugate hyp hp haT hb hab hdis
  have htriv : HasOnlyTrivialSolution T p q (bcLeft T 1 0 a) (bcRight T 1 0 b) := by
    intro x hx h1 h2
    simp only [bcLeft, bcRight] at h1 h2
    exact hdis x hx ⟨a, _, haσ, ⟨haT, le_rfl, haσ.le, Or.inl (by linarith)⟩,
      ⟨hσσT, haσ.le, le_rfl, Or.inl (by linarith)⟩⟩
  obtain ⟨-, hG⟩ := isGreenFunction_phi_psi hyp ha hb hab htriv hφ hφ0 hφ1 hψ hψB hψ1
  rw [bcLeft_eq_endBC 1 0 a b, bcRight_eq_endBC 1 0 a b, neg_zero] at hG htriv
  have hψa := hψpos a haT le_rfl haσ
  have hφB := hφpos _ hσσT haσ le_rfl
  have hcneg : lagrangeBracket T p φ ψ a < 0 := by
    simp only [lagrangeBracket, wronskian]
    rw [hφ0, hφ1]
    have := mul_pos (hp a haT) hψa
    linarith
  have hφn : ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 ≤ φ t := fun t ht h1 h2 ↦ by
    rcases h1.lt_or_eq with h | rfl
    · exact (hφpos t ht h h2).le
    · rw [hφ0]
  have hψn : ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 ≤ ψ t := fun t ht h1 h2 ↦ by
    rcases h2.lt_or_eq with h | rfl
    · exact (hψpos t ht h1 h).le
    · rw [hψB]
  obtain ⟨h, hh, hw, hhL⟩ := exists_isSolution_sub hyp hu hv
  have key := nonneg_of_isGreenFunction hyp hh ha hb hab htriv hG
    (fun t ht hat htb s hs has hsb ↦ phi_psi_kernel_nonpos hcneg (hφn t ht hat htb)
      (hψn t ht hat htb)
      (hφn _ (T.sigma_mem hs) (has.trans (T.le_sigma s))
        ((T.sigma_mono hbT hsb).trans (T.le_sigma _)))
      (hψn _ (T.sigma_mem hs) (has.trans (T.le_sigma s))
        ((T.sigma_mono hbT hsb).trans (T.le_sigma _))))
    (fun s hs has hsb ↦ by
      rw [hhL s (mem_kappa2_of_le hs hb hsb)]
      linarith [hL s hs has hsb])
    hw hφ hψ hφn hψn (k₁ := (1 * u a + -1 * v a) / ψ a)
    (k₂ := (1 * u (T.σ (T.σ b)) + -1 * v (T.σ (T.σ b))) / φ (T.σ (T.σ b)))
    (div_nonneg (by linarith) hψa.le) (div_nonneg (by linarith) hφB.le)
    (by
      simp only [endBC]
      rw [hφ0, hψB]
      field_simp
      ring)
    (by
      simp only [endBC]
      rw [hφ0, hψB]
      field_simp
      ring)
  intro t ht h1 h2
  linarith [key t ht h1 h2]

/-- **Corollary 4.82** (Green's function for focal BVPs). Assume (4.43) `Lx = 0`,
`x(a) = x^Δ(σ(b)) = 0` has only the trivial solution, and for `s ∈ [a, b]` let `U(·, s)` solve
`L U(·, s) = 0`, `U(a, s) = 0`, `U^Δ(σ(b), s) = -K^Δ(σ(b), s)`. Then `G = greenFun K U` is a
Green's function for (4.43). -/
theorem isGreenFunction_focal {p q : ℝ → ℝ} {K U : ℝ → ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (htriv : HasOnlyTrivialSolution T p q (fun x ↦ x a) (fun x ↦ T.deltaDeriv x (T.σ b)))
    (hK : IsCauchyFunction T p q K)
    (hU : ∀ s ∈ T, a ≤ s → s ≤ b → IsSolution T p q 0 (fun t ↦ U t s) ∧ U a s = 0 ∧
      T.deltaDeriv (fun t ↦ U t s) (T.σ b) = -T.deltaDeriv (fun t ↦ K t s) (T.σ b)) :
    IsGreenFunction T p q a b (fun x ↦ x a) (fun x ↦ T.deltaDeriv x (T.σ b)) (greenFun K U) := by
  rw [evalLeft_eq_endBC a b, derivRight_eq_endBC a b] at htriv ⊢
  refine isGreenFunction_endBC hyp ha hb hab htriv hK fun s hs has hsb ↦ ?_
  obtain ⟨hUs, h1, h2⟩ := hU s hs has hsb
  refine ⟨hUs, ?_, ?_⟩
  · simp only [endBC]
    rw [h1]
    ring
  · simp only [endBC]
    rw [h2]
    ring

/-- **Corollary 4.83.** Green's function of the focal problem (4.43) with `q = 0` is
`G(t, s) = -∫_a^t Δτ / p(τ)` for `t ≤ s` and `G(t, s) = -∫_a^{σ(s)} Δτ / p(τ)` for `t ≥ σ(s)`. -/
theorem isGreenFunction_focal_q_zero {p : ℝ → ℝ} (hyp : SelfAdjointHyp T p 0) {a b : ℝ}
    (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b) :
    IsGreenFunction T p 0 a b (fun x ↦ x a) (fun x ↦ T.deltaDeriv x (T.σ b)) (fun t s ↦
      if t ≤ s then -T.deltaIntegral (fun τ ↦ 1 / p τ) a t
      else -T.deltaIntegral (fun τ ↦ 1 / p τ) a (T.σ s)) := by
  have haT := T.kappa_subset ha
  have hbT := T.kappa_subset hb.1
  have hσbT := T.sigma_mem hbT
  have hpa := hyp.ne_zero a haT
  have hpσ := hyp.ne_zero _ hσbT
  obtain ⟨h1, hP, -⟩ := fundamental_integral_inv hyp haT
  have hPd := fun t (ht : t ∈ T) ↦ hasDeltaDerivAt_integral_inv hyp haT ht
  have hφd : ∀ t ∈ T, T.HasDeltaDerivAt
      (fun s ↦ p a * T.deltaIntegral (fun τ ↦ 1 / p τ) a s +
        0 * T.deltaIntegral (fun τ ↦ 1 / p τ) a s) (p a * (1 / p t) + 0 * (1 / p t)) t :=
    fun t ht ↦ ((hPd t ht).const_mul (p a)).add ((hPd t ht).const_mul 0)
  have htriv : HasOnlyTrivialSolution T p 0 (bcLeft T 1 0 a) (bcRight T 0 1 b) := by
    rw [hasOnlyTrivial_q_zero_iff hyp ha hb hab,
      show (1 : ℝ) * 0 * T.deltaIntegral (fun s ↦ 1 / p s) a (T.σ (T.σ b)) + 0 * 0 / p a +
        1 * 1 / p (T.σ b) = 1 / p (T.σ b) by ring]
    exact one_div_ne_zero hpσ
  obtain ⟨-, hG⟩ := isGreenFunction_phi_psi hyp ha hb hab htriv (hP.linear_comb hP (p a) 0)
    (by simp) (by rw [(hφd a haT).deltaDeriv_eq ha]; field_simp; ring) h1 rfl
    (by rw [(hasDeltaDerivAt_const T (1 : ℝ) _).deltaDeriv_eq hb.2, neg_zero])
  have e1 : bcLeft T 1 0 a = fun x ↦ x a := by
    funext x
    simp [bcLeft]
  have e2 : bcRight T 0 1 b = fun x ↦ T.deltaDeriv x (T.σ b) := by
    funext x
    simp [bcRight]
  rw [e1, e2] at hG
  have hc : lagrangeBracket T p
      (fun s ↦ p a * T.deltaIntegral (fun τ ↦ 1 / p τ) a s +
        0 * T.deltaIntegral (fun τ ↦ 1 / p τ) a s) (fun _ ↦ 1) a = -p a := by
    simp only [lagrangeBracket, wronskian]
    rw [(hφd a haT).deltaDeriv_eq ha, (hasDeltaDerivAt_const T (1 : ℝ) _).deltaDeriv_eq ha]
    field_simp
    ring
  refine hG.congr hab fun t _ _ _ s _ _ _ ↦ ?_
  rw [hc]
  split_ifs
  · field_simp
    ring
  · field_simp
    ring

/-- **Corollary 4.84.** Green's function of `x^ΔΔ = 0`, `x(a) = x^Δ(σ(b)) = 0` is
`G(t, s) = a - t` for `t ≤ s` and `G(t, s) = a - σ(s)` for `t ≥ σ(s)`. -/
theorem isGreenFunction_focal_one {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T)
    (hab : a ≤ b) :
    IsGreenFunction T 1 0 a b (fun x ↦ x a) (fun x ↦ T.deltaDeriv x (T.σ b))
      (fun t s ↦ if t ≤ s then a - t else a - T.σ s) := by
  have haT := T.kappa_subset ha
  refine (isGreenFunction_focal_q_zero selfAdjointHyp_one_zero ha hb hab).congr hab
    fun t ht _ _ s hs _ _ ↦ ?_
  rw [deltaIntegral_inv_one haT ht, deltaIntegral_inv_one haT (T.sigma_mem hs)]
  split_ifs <;> ring

/-- **Corollary 4.86** (comparison theorem for focal BVPs). Let `p > 0` and let (4.1) be
disfocal on `[a, σ²(b)]`. If `u, v ∈ 𝔻` satisfy `Lu ≤ Lv` on `[a, b]`, `u(a) ≥ v(a)` and
`u^Δ(σ(b)) ≥ v^Δ(σ(b))`, then `u ≥ v` on `[a, σ²(b)]`. -/
theorem comparison_focal {p q u v : ℝ → ℝ} (hyp : SelfAdjointHyp T p q)
    (hp : ∀ t ∈ T, 0 < p t) {a b : ℝ} (ha : a ∈ T.kappa) (hb : b ∈ kappa2 T) (hab : a ≤ b)
    (hdis : IsDisfocalOn T p q a b) (hu : IsInD T p u) (hv : IsInD T p v)
    (hL : ∀ t ∈ T, a ≤ t → t ≤ b → L T p q u t ≤ L T p q v t) (ha' : v a ≤ u a)
    (hb' : T.deltaDeriv v (T.σ b) ≤ T.deltaDeriv u (T.σ b)) :
    ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → v t ≤ u t := by
  have haT := T.kappa_subset ha
  have hbT := T.kappa_subset hb.1
  have hσbT := T.sigma_mem hbT
  have hσσT := T.sigma_mem hσbT
  have haσb : a ≤ T.σ b := hab.trans (T.le_sigma b)
  have haσσ : a ≤ T.σ (T.σ b) := haσb.trans (T.le_sigma _)
  have h0 : T.IsRdContinuous (0 : ℝ → ℝ) := isRdContinuous_const T (0 : ℝ)
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_isSolution hyp h0 ha 0 1
  obtain ⟨ψ, hψ, hψσ, hψ1⟩ := exists_isSolution hyp h0 hb.2 1 0
  have hψB : ψ (T.σ (T.σ b)) = 1 := by
    have e := (hψ.1.1 _ hb.2).hasDeltaDerivAt.apply_sigma hσbT
    rw [smul_eq_mul, hψσ, hψ1] at e
    rw [e]
    ring
  -- `ψ` has no generalized zeros in `[a, σ²(b)]`
  have hψz : ∀ t, ¬IsGenZeroIn T p ψ a (T.σ (T.σ b)) t := by
    intro t₁ g
    by_cases h₁ : t₁ ≤ T.σ b
    · have hz := hdis ψ hψ ⟨t₁, T.σ b, h₁, g, hσbT, haσb, le_rfl, Or.inl hψ1⟩ _ hσσT
      rw [hψB] at hz
      exact one_ne_zero hz
    · have hlt : T.σ b < t₁ := not_le.mp h₁
      have ht₁ : t₁ = T.σ (T.σ b) := le_antisymm g.2.2.1 (T.sigma_le_of_lt g.1 hlt)
      have hrs : T.IsRightScattered (T.σ b) := ⟨hσbT, hlt.trans_le ht₁.le⟩
      obtain ⟨-, -, -, g4 | ⟨-, -, hneg⟩⟩ := g
      · rw [ht₁, hψB] at g4
        exact one_ne_zero g4
      · rw [ht₁, T.rho_sigma_of_isRightScattered hrs, hψσ, hψB] at hneg
        linarith [hp _ hσbT]
  have hψpos := pos_of_no_genZero hp hψ.1.continuousOn hσσT (by rw [hψB]; exact one_pos) hψz
  have hψa := hψpos a haT le_rfl haσσ
  -- `φ > 0` on `(a, σ²(b)]` by reduction of order
  have hφpos : ∀ t ∈ T, a < t → t ≤ T.σ (T.σ b) → 0 < φ t := by
    intro t ht hat htB
    have hpos : ∀ s ∈ T, a ≤ s → s ≤ t → 0 < ψ s := fun s hs h1 h2 ↦
      hψpos s hs h1 (h2.trans htB)
    have e := div_eq_add_mul_integral hyp hp hψ hφ haT ht hat.le hpos
    have hI := integral_inv_puu_lt hp hyp.rdContinuous_inv_p hψ.1.continuousOn haT haT ht le_rfl
      hat hpos
    rw [T.deltaIntegral_self] at hI
    have hbr : lagrangeBracket T p ψ φ a = p a * ψ a := by
      simp only [lagrangeBracket, wronskian]
      rw [hφ0, hφ1]
      ring
    rw [hφ0, zero_div, zero_add, hbr] at e
    have : 0 < φ t / ψ t := by
      rw [e]
      exact mul_pos (mul_pos (hp a haT) hψa) hI
    exact (div_pos_iff_of_pos_right (hpos t ht hat.le le_rfl)).mp this
  have htriv : HasOnlyTrivialSolution T p q (bcLeft T 1 0 a) (bcRight T 0 1 b) := by
    intro x hx h1 h2
    simp only [bcLeft, bcRight] at h1 h2
    exact hdis x hx ⟨a, T.σ b, haσb, ⟨haT, le_rfl, haσσ, Or.inl (by linarith)⟩, hσbT, haσb,
      le_rfl, Or.inl (by linarith)⟩
  obtain ⟨-, hG⟩ := isGreenFunction_phi_psi hyp ha hb hab htriv hφ hφ0 hφ1 hψ hψB
    (by rw [hψ1, neg_zero])
  rw [bcLeft_eq_endBC 1 0 a b, bcRight_eq_endBC 0 1 a b, neg_zero] at hG htriv
  have hcneg : lagrangeBracket T p φ ψ a < 0 := by
    simp only [lagrangeBracket, wronskian]
    rw [hφ0, hφ1]
    have := mul_pos (hp a haT) hψa
    linarith
  have hφd : 0 < T.deltaDeriv φ (T.σ b) := by
    have hbr := lagrangeBracket_const hyp hφ hψ ha hb.2
    simp only [lagrangeBracket, wronskian] at hbr
    rw [hφ0, hφ1, hψ1] at hbr
    have hX := mul_pos (hp _ hσbT) (hψpos _ hσbT haσb (T.le_sigma _))
    by_contra hle
    rw [not_lt] at hle
    nlinarith [mul_pos (hp a haT) hψa, mul_le_mul_of_nonneg_left hle hX.le]
  have hφn : ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 ≤ φ t := fun t ht h1 h2 ↦ by
    rcases h1.lt_or_eq with h | rfl
    · exact (hφpos t ht h h2).le
    · rw [hφ0]
  have hψn : ∀ t ∈ T, a ≤ t → t ≤ T.σ (T.σ b) → 0 ≤ ψ t := fun t ht h1 h2 ↦
    (hψpos t ht h1 h2).le
  obtain ⟨h, hh, hw, hhL⟩ := exists_isSolution_sub hyp hu hv
  have hwd : T.deltaDeriv (fun t ↦ 1 * u t + -1 * v t) (T.σ b) =
      1 * T.deltaDeriv u (T.σ b) + -1 * T.deltaDeriv v (T.σ b) :=
    deltaDeriv_eq_comb hu hv hb.2 (fun _ _ ↦ rfl)
  have hψa' := hψa.ne'
  have hφd' := hφd.ne'
  have key := nonneg_of_isGreenFunction hyp hh ha hb hab htriv hG
    (fun t ht hat htb s hs has hsb ↦ phi_psi_kernel_nonpos hcneg (hφn t ht hat htb)
      (hψn t ht hat htb)
      (hφn _ (T.sigma_mem hs) (has.trans (T.le_sigma s))
        ((T.sigma_mono hbT hsb).trans (T.le_sigma _)))
      (hψn _ (T.sigma_mem hs) (has.trans (T.le_sigma s))
        ((T.sigma_mono hbT hsb).trans (T.le_sigma _))))
    (fun s hs has hsb ↦ by
      rw [hhL s (mem_kappa2_of_le hs hb hsb)]
      linarith [hL s hs has hsb])
    hw hφ hψ hφn hψn (k₁ := (1 * u a + -1 * v a) / ψ a)
    (k₂ := T.deltaDeriv (fun t ↦ 1 * u t + -1 * v t) (T.σ b) / T.deltaDeriv φ (T.σ b))
    (div_nonneg (by linarith) hψa.le) (div_nonneg (by rw [hwd]; linarith) hφd.le)
    (by
      simp only [endBC]
      rw [hφ0]
      field_simp
      ring)
    (by
      simp only [endBC]
      rw [hψ1]
      field_simp
      ring)
  intro t ht h1 h2
  linarith [key t ht h1 h2]

end TimeScale.SelfAdjoint
