/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SelfAdjoint.BVP
public import TimeScales.SelfAdjoint.Prufer

/-!
# Sturm–Liouville eigenvalue problems: basic theory (Bohner & Peterson, §4.5, first part)

We consider the eigenvalue problem (4.51)
`L(x) + λx^σ = 0`, `R_a(x) = R_b(x) = 0`, where `L(x) = x^ΔΔ + q x^σ` (that is, `p = 1`),
`R_a(x) = αx(ρ(a)) + βx^Δ(ρ(a))`, `R_b(x) = γx(b) + δx^Δ(b)`, with
`(α² + β²)(γ² + δ²) ≠ 0`, the normalization (4.53) and the assumption (4.54).

## Main definitions

* `TimeScale.SelfAdjoint.SLProblem T`: the data `q, α, β, γ, δ, a, b` with the standing assumptions.
* `TimeScale.SelfAdjoint.SLProblem.IsEigenvalue`, `TimeScale.SelfAdjoint.SLProblem.IsEigenfunction`
  (Definition 4.92).
* `TimeScale.SelfAdjoint.SLProblem.inner`, `TimeScale.SelfAdjoint.SLProblem.norm` (Definition 4.93).
* `TimeScale.SelfAdjoint.SLProblem.sol P λ`: the solution `x(·, λ)` of `L(x) + λx^σ = 0`,
  `x(ρ(a)) = β`, `x^Δ(ρ(a)) = -α`;
  `TimeScale.SelfAdjoint.SLProblem.charFun P λ = A(λ) = R_b(x(·, λ))`.
* `TimeScale.SelfAdjoint.SLProblem.zeroCount P λ = n(λ)`: the number of generalized zeros of
  `x(·, λ)` in the
  open interval `(a, b)`.
* `TimeScale.SelfAdjoint.SLProblem.dirichlet P`: the problem (4.52) (`R_b(x) = x(b)`).

## Main statements

* `TimeScale.SelfAdjoint.SLProblem.isEigenvalue_iff` (Theorem 4.95),
  `TimeScale.SelfAdjoint.SLProblem.IsEigenfunction.eq_smul`
  (eigenvalues are simple), `TimeScale.SelfAdjoint.SLProblem.inner_sigma_eq_zero` (orthogonality).
* `TimeScale.SelfAdjoint.SLProblem.hasDerivAt_sol` (Theorem 4.96),
  `TimeScale.SelfAdjoint.SLProblem.isolated` (eigenvalues are
  isolated).
* `TimeScale.SelfAdjoint.SLProblem.zeroCount_limsup` (Lemma 4.97).
* `TimeScale.SelfAdjoint.SLProblem.lemma_4_99_i` … `TimeScale.SelfAdjoint.SLProblem.lemma_4_99_vi`
  (Lemma 4.99).
* `TimeScale.SelfAdjoint.SLProblem.zeroCount_atBot`,
  `TimeScale.SelfAdjoint.SLProblem.charFun_atBot` (Theorem 4.100), with the
  exceptional case `TimeScale.SelfAdjoint.SLProblem.charFun_eq_mu`.

## Implementation notes

* Several displays are lost in the text extract and were rebuilt: (4.51) and `R_b` from the
  characteristic function `A(λ) = x(b, λ){γ + δ x^Δ(b, λ)/x(b, λ)}` and the eigenvalue count of
  Theorem 4.105; (4.53) as `β - αμ(ρ(a)) > 0` if `β ≠ αμ(ρ(a))`, `α = -1` if
  `β = αμ(ρ(a))`, `δ > 0` if `δ ≠ 0`, `γ = 1` if `δ = 0`.
* Assumption (4.55) is lost. From its use in Theorem 4.96 it makes `x(t, λ)` and `x^Δ(t, λ)`
  differentiable in `λ`. Here this is a theorem (`hasDerivAt_sol`), not an assumption.
* `n(λ)` counts the generalized zeros in the open interval `(a, b)`, as the book says: zeros `t`
  with `a < t < b`, and sign changes between `ρ(t)` and `t` with `a < t ≤ b`. (A sign change
  between `ρ(a)` and `a` does not depend on `λ`, since `x(a, λ) = β - αμ(ρ(a))`.)
* Theorem 4.100 fails as printed when `β = αμ(ρ(a))`, `δ = 0` and `σ(a) = b`: then
  `A(λ) = μ(a) > 0` for all `λ` (`TimeScale.SelfAdjoint.SLProblem.charFun_eq_mu`); `charFun_atBot`
  excludes this
  case. Lemma 4.99 (vi) is derived from Theorem 4.100, whose proof here does not use it.
* Counts are in `ℕ∞` (`Set.encard`).
* The equation is required on all of `T` (solutions of the initial value problem are global by
  Theorem 4.5); only its restriction to `[ρ(a), ρ(b)]` enters the problem.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SelfAdjoint

open TimeScale

variable (T : TimeScale)

/-- The data of the Sturm–Liouville problem (4.51) with the standing assumptions. -/
structure SLProblem where
  q : ℝ → ℝ
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ
  a : ℝ
  b : ℝ
  rdContinuous_q : T.IsRdContinuous q
  a_mem : a ∈ T
  b_mem : b ∈ T.kappa
  a_lt_b : a < b
  nondeg : (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2) ≠ 0
  /-- (4.53) at `a`. -/
  norm_a : (β ≠ α * T.μ (T.ρ a) → 0 < β - α * T.μ (T.ρ a)) ∧ (β = α * T.μ (T.ρ a) → α = -1)
  /-- (4.53) at `b`. -/
  norm_b : (δ ≠ 0 → 0 < δ) ∧ (δ = 0 → γ = 1)
  /-- (4.54) at `a`. -/
  scattered_a : T.IsRightScattered a → T.IsLeftScattered a
  /-- (4.54) at `b`. -/
  scattered_b : T.IsLeftScattered b → T.IsRightScattered b

namespace SLProblem

variable {T} (P : SLProblem T)

/-- `R_a(x) = αx(ρ(a)) + βx^Δ(ρ(a))`. -/
noncomputable def Ra (x : ℝ → ℝ) : ℝ :=
  P.α * x (T.ρ P.a) + P.β * T.deltaDeriv x (T.ρ P.a)

/-- `R_b(x) = γx(b) + δx^Δ(b)`. -/
noncomputable def Rb (x : ℝ → ℝ) : ℝ :=
  P.γ * x P.b + P.δ * T.deltaDeriv x P.b

/-- `x` is an eigenfunction of (4.51) for `λ`: a nontrivial solution of `L(x) + λx^σ = 0`
with `R_a(x) = R_b(x) = 0`. -/
def IsEigenfunction (lam : ℝ) (x : ℝ → ℝ) : Prop :=
  IsSolution T 1 (fun t ↦ P.q t + lam) 0 x ∧ P.Ra x = 0 ∧ P.Rb x = 0 ∧ ∃ t ∈ T, x t ≠ 0

/-- **Definition 4.92.** `λ ∈ ℝ` is an *eigenvalue* of (4.51) if it has an eigenfunction. -/
def IsEigenvalue (lam : ℝ) : Prop :=
  ∃ x, P.IsEigenfunction lam x

/-- **Definition 4.93.** The inner product `⟨x, y⟩ = ∫_{ρ(a)}^b x(t) y(t) Δt`. -/
noncomputable def inner (x y : ℝ → ℝ) : ℝ :=
  T.deltaIntegral (fun t ↦ x t * y t) (T.ρ P.a) P.b

/-- **Definition 4.93.** The norm `‖x‖ = √⟨x, x⟩`. -/
noncomputable def norm (x : ℝ → ℝ) : ℝ :=
  Real.sqrt (P.inner x x)

theorem rho_a_mem_kappa : T.ρ P.a ∈ T.kappa :=
  T.mem_kappa_of_lt (T.rho_mem P.a_mem) (T.kappa_subset P.b_mem)
    ((T.rho_le P.a).trans_lt P.a_lt_b)

theorem selfAdjointHyp (lam : ℝ) : SelfAdjointHyp T 1 (fun t ↦ P.q t + lam) where
  rdContinuous_p := isRdContinuous_const T 1
  rdContinuous_q := P.rdContinuous_q.add (isRdContinuous_const T lam)
  ne_zero _ _ := one_ne_zero
  rdContinuous_inv_p := by simpa using isRdContinuous_const T (1 : ℝ)

/-- The solution `x(·, λ)` of `L(x) + λx^σ = 0`, `x(ρ(a)) = β`, `x^Δ(ρ(a)) = -α`. -/
noncomputable def sol (lam : ℝ) : ℝ → ℝ :=
  (exists_isSolution (P.selfAdjointHyp lam) (isRdContinuous_const T 0) P.rho_a_mem_kappa
    P.β (-P.α)).choose

theorem sol_spec (lam : ℝ) :
    IsSolution T 1 (fun t ↦ P.q t + lam) 0 (P.sol lam) ∧ P.sol lam (T.ρ P.a) = P.β ∧
      T.deltaDeriv (P.sol lam) (T.ρ P.a) = -P.α :=
  (exists_isSolution (P.selfAdjointHyp lam) (isRdContinuous_const T 0) P.rho_a_mem_kappa
    P.β (-P.α)).choose_spec

/-- The characteristic function `A(λ) = R_b(x(·, λ))`. -/
noncomputable def charFun (lam : ℝ) : ℝ :=
  P.Rb (P.sol lam)

/-- The set of generalized zeros of `x` in the open interval `(a, b)`: zeros `t` with
`a < t < b`, and sign changes between `ρ(t)` and `t` with `a < t ≤ b`. -/
def genZeros (x : ℝ → ℝ) : Set ℝ :=
  {t | t ∈ T ∧ ((P.a < t ∧ t < P.b ∧ x t = 0) ∨
    (P.a < t ∧ t ≤ P.b ∧ T.IsLeftScattered t ∧ x (T.ρ t) * x t < 0))}

/-- `n(λ)`: the number of generalized zeros of `x(·, λ)` in `(a, b)`. -/
noncomputable def zeroCount (lam : ℝ) : ℕ∞ :=
  (P.genZeros (P.sol lam)).encard

/-- The comparison problem (4.52): `L(x) + λx^σ = 0`, `R_a(x) = x(b) = 0`. -/
def dirichlet : SLProblem T :=
  { P with
    γ := 1
    δ := 0
    nondeg := by
      have h := P.nondeg
      have hab : P.α ^ 2 + P.β ^ 2 ≠ 0 := fun h0 ↦ h (by rw [h0, zero_mul])
      simpa using hab
    norm_b := ⟨fun h ↦ absurd rfl h, fun _ ↦ rfl⟩ }

/-- `λ* = -(1 + sup_{t ∈ [ρ(a), b]} q(t))` of Lemma 4.99. -/
noncomputable def lambdaStar : ℝ :=
  -(1 + sSup (P.q '' {t | t ∈ T ∧ T.ρ P.a ≤ t ∧ t ≤ P.b}))

theorem ab_ne_zero : P.α ^ 2 + P.β ^ 2 ≠ 0 := fun h ↦ P.nondeg (by rw [h, zero_mul])

theorem cd_ne_zero : P.γ ^ 2 + P.δ ^ 2 ≠ 0 := fun h ↦ P.nondeg (by rw [h, mul_zero])

theorem b_mem_T : P.b ∈ T := T.kappa_subset P.b_mem

theorem rho_a_mem : T.ρ P.a ∈ T := T.rho_mem P.a_mem

theorem rho_a_le_a : T.ρ P.a ≤ P.a := T.rho_le P.a

theorem rho_a_lt_b : T.ρ P.a < P.b := P.rho_a_le_a.trans_lt P.a_lt_b

theorem mem_kappa_of_le_b {t : ℝ} (ht : t ∈ T) (htb : t ≤ P.b) : t ∈ T.kappa :=
  mem_kappa_of_le ht P.b_mem htb

theorem mem_kappa2_of_lt_b {t : ℝ} (ht : t ∈ T) (htb : t < P.b) : t ∈ kappa2 T :=
  mem_kappa2_of_lt ht P.b_mem htb

theorem sol_isSolution (lam : ℝ) : IsSolution T 1 (fun t ↦ P.q t + lam) 0 (P.sol lam) :=
  (P.sol_spec lam).1

theorem sol_rho_a (lam : ℝ) : P.sol lam (T.ρ P.a) = P.β := (P.sol_spec lam).2.1

theorem deltaDeriv_sol_rho_a (lam : ℝ) : T.deltaDeriv (P.sol lam) (T.ρ P.a) = -P.α :=
  (P.sol_spec lam).2.2

/-- `x(·, λ)` is nontrivial. -/
theorem sol_ne_zero (lam : ℝ) : ∃ t ∈ T, P.sol lam t ≠ 0 := by
  by_contra h
  push Not at h
  have h0 := h _ P.rho_a_mem
  have h1 := deltaDeriv_eq_zero_of_eq_zero h P.rho_a_mem_kappa
  rw [P.sol_rho_a] at h0
  rw [P.deltaDeriv_sol_rho_a, neg_eq_zero] at h1
  exact P.ab_ne_zero (by rw [h0, h1]; ring)

/-- Two vectors orthogonal to a nonzero `(α, β)` are parallel. -/
theorem wronskian_eq_zero_of_bc {α β x x' y y' : ℝ} (hab : α ^ 2 + β ^ 2 ≠ 0)
    (hx : α * x + β * x' = 0) (hy : α * y + β * y' = 0) : x * y' - x' * y = 0 := by
  have h : (α ^ 2 + β ^ 2) * (x * y' - x' * y) = 0 := by
    linear_combination (α * y' - β * y) * hx - (α * x' - β * x) * hy
  exact (mul_eq_zero.mp h).resolve_left hab

/-- Eigenvalues are simple: every eigenfunction for `λ` is a multiple of `x(·, λ)`. -/
theorem IsEigenfunction.eq_smul {lam : ℝ} {x : ℝ → ℝ} (hx : P.IsEigenfunction lam x) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ t ∈ T, x t = c * P.sol lam t := by
  obtain ⟨hxs, hRa, -, hne⟩ := hx
  have hab := P.ab_ne_zero
  obtain ⟨c, hc⟩ : ∃ c, c = (P.β * x (T.ρ P.a) - P.α * T.deltaDeriv x (T.ρ P.a)) /
      (P.α ^ 2 + P.β ^ 2) := ⟨_, rfl⟩
  have hRa' : P.α * x (T.ρ P.a) + P.β * T.deltaDeriv x (T.ρ P.a) = 0 := hRa
  have hsc := (P.sol_isSolution lam).linear_comb (P.sol_isSolution lam) c 0
  have heq := hxs.eq_of_initial (P.selfAdjointHyp lam) hsc P.rho_a_mem_kappa
    (by
      simp only [P.sol_rho_a]
      rw [hc]
      field_simp
      linear_combination P.α * hRa')
    (by
      rw [deltaDeriv_eq_comb (P.sol_isSolution lam).1 (P.sol_isSolution lam).1
        P.rho_a_mem_kappa (fun s _ ↦ rfl), P.deltaDeriv_sol_rho_a]
      rw [hc]
      field_simp
      linear_combination P.β * hRa')
  refine ⟨c, fun hc0 ↦ ?_, fun t ht ↦ by rw [heq t ht]; ring⟩
  obtain ⟨t, ht, hxt⟩ := hne
  exact hxt (by rw [heq t ht, hc0]; ring)

/-- **Theorem 4.95.** `λ` is an eigenvalue of (4.51) if and only if `A(λ) = 0`. -/
theorem isEigenvalue_iff (lam : ℝ) : P.IsEigenvalue lam ↔ P.charFun lam = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨c, hc, hxc⟩ := IsEigenfunction.eq_smul P hx
    have hRb : P.Rb x = c * P.charFun lam := by
      have hd := deltaDeriv_eq_comb (z := x) (P.sol_isSolution lam).1 (P.sol_isSolution lam).1
        P.b_mem (c := c) (d := 0) (fun s hs ↦ by rw [hxc s hs]; ring)
      simp only [Rb, charFun, hd, hxc _ P.b_mem_T]
      ring
    rw [hx.2.2.1] at hRb
    exact ((mul_eq_zero.mp hRb.symm).resolve_left hc)
  · intro h
    refine ⟨P.sol lam, P.sol_isSolution lam, ?_, h, P.sol_ne_zero lam⟩
    simp only [Ra, P.sol_rho_a, P.deltaDeriv_sol_rho_a]
    ring

/-- `L(x) = -λ x^σ` for a solution of `L(x) + λx^σ = 0`. -/
theorem L_eq_of_isSolution {lam : ℝ} {x : ℝ → ℝ} (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x)
    {t : ℝ} (ht : t ∈ kappa2 T) : L T 1 P.q x t = -(lam * x (T.σ t)) := by
  have h := hx.2 t ht
  simp only [L, Pi.zero_apply] at h ⊢
  linear_combination h

/-- Eigenfunctions for different eigenvalues are orthogonal: `⟨x^σ, y^σ⟩ = 0`. -/
theorem inner_sigma_eq_zero {lam ν : ℝ} (hlamν : lam ≠ ν) {x y : ℝ → ℝ}
    (hx : P.IsEigenfunction lam x)
    (hy : P.IsEigenfunction ν y) : P.inner (fun t ↦ x (T.σ t)) (fun t ↦ y (T.σ t)) = 0 := by
  have hyp0 : SelfAdjointHyp T 1 P.q :=
    { rdContinuous_p := isRdContinuous_const T 1
      rdContinuous_q := P.rdContinuous_q
      ne_zero := fun _ _ ↦ one_ne_zero
      rdContinuous_inv_p := by simpa using isRdContinuous_const T (1 : ℝ) }
  have hG := green_identity hyp0 hx.1.1 hy.1.1 P.rho_a_mem P.b_mem P.rho_a_lt_b.le
    (fun t ht _ htb ↦ P.mem_kappa2_of_lt_b ht htb)
  have hWa : lagrangeBracket T 1 x y (T.ρ P.a) = 0 := by
    simp only [lagrangeBracket, wronskian, Pi.one_apply, one_mul]
    exact wronskian_eq_zero_of_bc P.ab_ne_zero hx.2.1 hy.2.1
  have hWb : lagrangeBracket T 1 x y P.b = 0 := by
    simp only [lagrangeBracket, wronskian, Pi.one_apply, one_mul]
    exact wronskian_eq_zero_of_bc P.cd_ne_zero hx.2.2.1 hy.2.2.1
  rw [hWa, hWb, sub_zero,
    deltaIntegral_congr_Ico P.rho_a_lt_b.le (g := fun t ↦ (lam - ν) * (x (T.σ t) * y (T.σ t)))
      (fun t ht _ htb ↦ by
        have ht2 := P.mem_kappa2_of_lt_b ht htb
        simp only [P.L_eq_of_isSolution hx.1 ht2, P.L_eq_of_isSolution hy.1 ht2]
        ring),
    deltaIntegral_const_mul] at hG
  exact (mul_eq_zero.mp hG).resolve_left (sub_ne_zero.mpr hlamν)

/-! ### Dependence on `λ` -/

theorem isRdContinuous_sigma {x : ℝ → ℝ} (hx : ContinuousOn x (T : Set ℝ)) :
    T.IsRdContinuous (fun t ↦ x (T.σ t)) :=
  (IsRdContinuous.of_continuousOn hx).sigmaComp

theorem sol_continuousOn (lam : ℝ) : ContinuousOn (P.sol lam) (T : Set ℝ) :=
  (P.sol_isSolution lam).1.continuousOn

/-- `x(·, ν)` solves `L(x) + λx^σ = (λ - ν)x^σ`. -/
theorem sol_isSolution_shift (lam ν : ℝ) :
    IsSolution T 1 (fun t ↦ P.q t + lam) (fun s ↦ (lam - ν) * P.sol ν (T.σ s)) (P.sol ν) := by
  refine ⟨(P.sol_isSolution ν).1, fun t ht ↦ ?_⟩
  have h := (P.sol_isSolution ν).2 t ht
  simp only [L, Pi.zero_apply] at h ⊢
  linear_combination h

/-- Variation of constants for `x(·, ν) - x(·, λ)`, in terms of solutions `u`, `v` of
`L(x) + λx^σ = 0` with `W(u, v) = 1`. -/
theorem sol_sub_eq (lam ν : ℝ) {u v : ℝ → ℝ} (hu : IsSolution T 1 (fun t ↦ P.q t + lam) 0 u)
    (hv : IsSolution T 1 (fun t ↦ P.q t + lam) 0 v)
    (hC : ∀ s ∈ T.kappa, (1 : ℝ → ℝ) s * wronskian T u v s = (1 : ℝ → ℝ) (T.ρ P.a)) :
    (∀ t ∈ T, P.sol ν t - P.sol lam t = (lam - ν) *
      (v t * T.deltaIntegral (fun s ↦ u (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t -
        u t * T.deltaIntegral (fun s ↦ v (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t)) ∧
    ∀ t ∈ T.kappa, T.deltaDeriv (P.sol ν) t - T.deltaDeriv (P.sol lam) t = (lam - ν) *
      (T.deltaDeriv v t * T.deltaIntegral (fun s ↦ u (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t -
        T.deltaDeriv u t * T.deltaIntegral (fun s ↦ v (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t) := by
  have hr := P.rho_a_mem_kappa
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun s ↦ (lam - ν) * P.sol ν (T.σ s) := ⟨_, rfl⟩
  have hfr : T.IsRdContinuous f := by
    rw [hf]
    exact (isRdContinuous_const T _).mul (isRdContinuous_sigma (P.sol_continuousOn ν))
  have hz : IsSolution T 1 (fun t ↦ P.q t + lam) f (fun s ↦ P.sol ν s - P.sol lam s) := by
    have h := (P.sol_isSolution_shift lam ν).sub (P.sol_isSolution lam)
    rw [sub_zero] at h
    rwa [hf]
  obtain ⟨hX, hXd⟩ := isSolution_voc (P.selfAdjointHyp lam) hfr hr hu hv hC
  have hI : ∀ w : ℝ → ℝ, ∀ t, T.deltaIntegral (fun s ↦ w (T.σ s) * f s *
      ((1 : ℝ → ℝ) (T.ρ P.a))⁻¹) (T.ρ P.a) t =
      (lam - ν) * T.deltaIntegral (fun s ↦ w (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t := by
    intro w t
    rw [← deltaIntegral_const_mul]
    congr 1
    funext s
    simp only [hf, Pi.one_apply, inv_one, mul_one]
    ring
  simp only [hI] at hX hXd
  have hd0 : T.deltaDeriv (fun s ↦ P.sol ν s - P.sol lam s) (T.ρ P.a) =
      T.deltaDeriv (P.sol ν) (T.ρ P.a) - T.deltaDeriv (P.sol lam) (T.ρ P.a) := by
    rw [deltaDeriv_eq_comb (P.sol_isSolution ν).1 (P.sol_isSolution lam).1 hr
      (c := 1) (d := -1) (fun s _ ↦ by ring)]
    ring
  have heq := hz.eq_of_initial (P.selfAdjointHyp lam) hX hr
    (by simp only [P.sol_rho_a, T.deltaIntegral_self]; ring)
    (by
      rw [hd0, P.deltaDeriv_sol_rho_a, P.deltaDeriv_sol_rho_a, (hXd _ hr).deltaDeriv_eq hr]
      simp only [T.deltaIntegral_self]
      ring)
  refine ⟨fun t ht ↦ by rw [heq t ht]; ring, fun t ht ↦ ?_⟩
  have h1 := ((hXd t ht).congr (T.kappa_subset ht) (fun s hs ↦ (heq s hs).symm)).deltaDeriv_eq ht
  rw [deltaDeriv_eq_comb (P.sol_isSolution ν).1 (P.sol_isSolution lam).1 ht
    (c := 1) (d := -1) (fun s _ ↦ by ring)] at h1
  linear_combination h1

theorem isCompact_Icc_T (c d : ℝ) : IsCompact ((T : Set ℝ) ∩ Icc c d) :=
  isCompact_Icc.inter_left T.isClosed

/-- A bound for a function continuous on `T` over `T ∩ [c, d]`. -/
theorem exists_bound {x : ℝ → ℝ} {c d : ℝ} (hx : ContinuousOn x ((T : Set ℝ) ∩ Icc c d)) :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ T, c ≤ t → t ≤ d → |x t| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc_T c d).exists_bound_of_continuousOn hx
  exact ⟨|K|, abs_nonneg _, fun t ht hct htd ↦ (Real.norm_eq_abs _ ▸ hK t ⟨ht, hct, htd⟩).trans
    (le_abs_self K)⟩

theorem continuousOn_deltaDeriv_Icc {x : ℝ → ℝ} (hx : IsInD T 1 x) :
    ContinuousOn (T.deltaDeriv x) ((T : Set ℝ) ∩ Icc (T.ρ P.a) P.b) := by
  refine (hx.continuousOn_quasiDeriv.mono fun t (ht : t ∈ (T : Set ℝ) ∩ Icc (T.ρ P.a) P.b) ↦
    P.mem_kappa_of_le_b ht.1 ht.2.2).congr ?_
  intro t _
  simp [quasiDeriv]

/-- `x(·, ν)` and `x^Δ(·, ν)` depend Lipschitz continuously on `ν`, uniformly on
`[ρ(a), b]`. -/
theorem sol_lipschitz (lam : ℝ) : ∃ C δ : ℝ, 0 < δ ∧ ∀ ν, |ν - lam| ≤ δ →
    ∀ t ∈ T, T.ρ P.a ≤ t → t ≤ P.b →
      |P.sol ν t - P.sol lam t| ≤ C * |ν - lam| ∧
        |T.deltaDeriv (P.sol ν) t - T.deltaDeriv (P.sol lam) t| ≤ C * |ν - lam| := by
  set r := T.ρ P.a with hr
  have hrb := P.rho_a_lt_b
  obtain ⟨u, v, hu, hv, -, -, -, -, hC⟩ :=
    exists_fundamental (P.selfAdjointHyp lam) P.rho_a_mem_kappa
  have hS : ∀ {x : ℝ → ℝ}, ContinuousOn x (T : Set ℝ) →
      ContinuousOn x ((T : Set ℝ) ∩ Icc r P.b) := fun h ↦ h.mono inter_subset_left
  obtain ⟨K₁, hK₁, hu'⟩ := exists_bound (hS hu.1.continuousOn)
  obtain ⟨K₂, hK₂, hv'⟩ := exists_bound (hS hv.1.continuousOn)
  obtain ⟨K₃, hK₃, hud⟩ := exists_bound (P.continuousOn_deltaDeriv_Icc hu.1)
  obtain ⟨K₄, hK₄, hvd⟩ := exists_bound (P.continuousOn_deltaDeriv_Icc hv.1)
  obtain ⟨A, hA, hxA⟩ := exists_bound (hS (P.sol_continuousOn lam))
  set K := K₁ + K₂ + K₃ + K₄ with hK
  set M := 2 * K ^ 2 * (P.b - r) with hM
  have hM0 : 0 ≤ M := by
    have : 0 ≤ P.b - r := by linarith
    positivity
  refine ⟨2 * M * A, 1 / (2 * (M + 1)), by positivity, fun ν hν t ht hrt htb ↦ ?_⟩
  obtain ⟨hz, hzd⟩ := P.sol_sub_eq lam ν hu hv hC
  -- the maximum `D` of `|x(·, ν) - x(·, λ)|` on `[ρ(a), b]`
  obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc_T r P.b).exists_isMaxOn
    ⟨r, P.rho_a_mem, le_rfl, hrb.le⟩
    (((hS (P.sol_continuousOn ν)).sub (hS (P.sol_continuousOn lam))).abs)
  set D := |P.sol ν s₀ - P.sol lam s₀| with hD
  have hDle : ∀ s ∈ T, r ≤ s → s ≤ P.b → |P.sol ν s - P.sol lam s| ≤ D :=
    fun s hs hrs hsb ↦ hmax ⟨hs, hrs, hsb⟩
  have hD0 : 0 ≤ D := abs_nonneg _
  -- bounds for the integrals
  have hIb : ∀ w : ℝ → ℝ, (∀ s ∈ T, r ≤ s → s ≤ P.b → |w s| ≤ K) → ∀ t ∈ T, r ≤ t → t ≤ P.b →
      |T.deltaIntegral (fun s ↦ w (T.σ s) * P.sol ν (T.σ s)) r t| ≤ K * (A + D) * (P.b - r) := by
    intro w hw t ht hrt htb
    have h := T.norm_deltaIntegral_le_of_norm_le (f := fun s ↦ w (T.σ s) * P.sol ν (T.σ s))
      (M := K * (A + D)) P.rho_a_mem ht hrt (fun s hs ↦ by
        have hσ := T.sigma_mem hs.1
        have hrσ : r ≤ T.σ s := hs.2.1.trans (T.le_sigma s)
        have hσb : T.σ s ≤ P.b := (T.sigma_le_of_lt ht hs.2.2).trans htb
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := hw _ hσ hrσ hσb
        have h2 : |P.sol ν (T.σ s)| ≤ A + D := by
          have := hDle _ hσ hrσ hσb
          have := hxA _ hσ hrσ hσb
          calc |P.sol ν (T.σ s)| = |P.sol lam (T.σ s) + (P.sol ν (T.σ s) - P.sol lam (T.σ s))| := by
                ring_nf
            _ ≤ _ := (abs_add_le _ _).trans (by linarith)
        exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith))
    rw [Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hKu : ∀ s ∈ T, r ≤ s → s ≤ P.b → |u s| ≤ K := fun s hs h1 h2 ↦ (hu' s hs h1 h2).trans
    (by linarith)
  have hKv : ∀ s ∈ T, r ≤ s → s ≤ P.b → |v s| ≤ K := fun s hs h1 h2 ↦ (hv' s hs h1 h2).trans
    (by linarith)
  have key : ∀ (p₁ p₂ : ℝ), |p₁| ≤ K → |p₂| ≤ K → ∀ t ∈ T, r ≤ t → t ≤ P.b →
      |(lam - ν) * (p₁ * T.deltaIntegral (fun s ↦ u (T.σ s) * P.sol ν (T.σ s)) r t -
        p₂ * T.deltaIntegral (fun s ↦ v (T.σ s) * P.sol ν (T.σ s)) r t)| ≤
        |ν - lam| * (M * (A + D)) := by
    intro p₁ p₂ h₁ h₂ t ht hrt htb
    have i₁ := hIb u hKu t ht hrt htb
    have i₂ := hIb v hKv t ht hrt htb
    rw [abs_mul, abs_sub_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e1 := mul_le_mul h₁ i₁ (abs_nonneg _) (by positivity)
    have e2 := mul_le_mul h₂ i₂ (abs_nonneg _) (by positivity)
    have : K * (K * (A + D) * (P.b - r)) + K * (K * (A + D) * (P.b - r)) = M * (A + D) := by
      rw [hM]; ring
    linarith
  have hzb : ∀ s ∈ T, r ≤ s → s ≤ P.b → |P.sol ν s - P.sol lam s| ≤ |ν - lam| * (M * (A + D)) :=
    fun s hs h1 h2 ↦ by
      rw [hz s hs]
      exact key _ _ (hv' s hs h1 h2 |>.trans (by linarith)) (hu' s hs h1 h2 |>.trans (by linarith))
        s hs h1 h2
  -- `D ≤ 2 |ν - λ| M A`
  have hνM : |ν - lam| * M ≤ 1 / 2 := by
    have h1 : |ν - lam| * (M + 1) ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M + 1))] at hν
      linarith
    nlinarith [abs_nonneg (ν - lam)]
  have hDb : D ≤ 2 * |ν - lam| * M * A := by
    have := hzb s₀ hs₀.1 hs₀.2.1 hs₀.2.2
    rw [← hD] at this
    nlinarith [abs_nonneg (ν - lam)]
  have hAD : |ν - lam| * (M * (A + D)) ≤ 2 * M * A * |ν - lam| := by
    have : |ν - lam| * M * D ≤ |ν - lam| * M * A := by
      calc |ν - lam| * M * D ≤ |ν - lam| * M * (2 * |ν - lam| * M * A) :=
            mul_le_mul_of_nonneg_left hDb (by positivity)
        _ = 2 * (|ν - lam| * M) * (|ν - lam| * M) * A := by ring
        _ ≤ 2 * (|ν - lam| * M) * (1 / 2) * A := by gcongr
        _ = |ν - lam| * M * A := by ring
    nlinarith
  refine ⟨(hzb t ht hrt htb).trans hAD, ?_⟩
  have htk := P.mem_kappa_of_le_b ht htb
  rw [hzd t htk]
  exact (key _ _ ((hvd t ht hrt htb).trans (by linarith)) ((hud t ht hrt htb).trans (by linarith))
    t ht hrt htb).trans hAD

/-- `∫_{ρ(a)}^t w^σ x^σ(·, ν) Δs` is continuous in `ν`. -/
theorem integral_sol_continuousAt (lam : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (T : Set ℝ))
    {t : ℝ} (ht : t ∈ T) (hrt : T.ρ P.a ≤ t) (htb : t ≤ P.b) :
    ContinuousAt (fun ν ↦ T.deltaIntegral (fun s ↦ w (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t)
      lam := by
  obtain ⟨C, δ, hδ, hC⟩ := P.sol_lipschitz lam
  obtain ⟨K, hK0, hK⟩ := exists_bound (hw.mono inter_subset_left :
    ContinuousOn w ((T : Set ℝ) ∩ Icc (T.ρ P.a) P.b))
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hrb := P.rho_a_lt_b
  obtain ⟨B, hB⟩ : ∃ B, B = K * |C| * (P.b - T.ρ P.a) + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by
    rw [hB]
    have : 0 ≤ P.b - T.ρ P.a := by linarith
    positivity
  refine ⟨min δ (ε / B), lt_min hδ (div_pos hε hB0), fun {ν} hν ↦ ?_⟩
  rw [Real.dist_eq] at hν ⊢
  have hν1 : |ν - lam| ≤ δ := (hν.trans_le (min_le_left _ _)).le
  have hν2 : |ν - lam| < ε / B := hν.trans_le (min_le_right _ _)
  rw [← T.deltaIntegral_sub ((isRdContinuous_sigma hw).mul
    (isRdContinuous_sigma (P.sol_continuousOn ν))) ((isRdContinuous_sigma hw).mul
    (isRdContinuous_sigma (P.sol_continuousOn lam))) P.rho_a_mem ht]
  have h := T.norm_deltaIntegral_le_of_norm_le
    (f := fun s ↦ w (T.σ s) * P.sol ν (T.σ s) - w (T.σ s) * P.sol lam (T.σ s))
    (M := K * (|C| * |ν - lam|)) P.rho_a_mem ht hrt (fun s hs ↦ by
      have hσ := T.sigma_mem hs.1
      have hrσ : T.ρ P.a ≤ T.σ s := hs.2.1.trans (T.le_sigma s)
      have hσb : T.σ s ≤ P.b := (T.sigma_le_of_lt ht hs.2.2).trans htb
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      refine mul_le_mul (hK _ hσ hrσ hσb) (((hC ν hν1 _ hσ hrσ hσb).1).trans ?_)
        (abs_nonneg _) hK0
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))
  rw [Real.norm_eq_abs] at h
  refine h.trans_lt ?_
  have h1 : K * (|C| * |ν - lam|) * (t - T.ρ P.a) ≤ (B - 1) * |ν - lam| := by
    rw [hB]
    have : t - T.ρ P.a ≤ P.b - T.ρ P.a := by linarith
    have : 0 ≤ t - T.ρ P.a := by linarith
    have : 0 ≤ K * |C| * |ν - lam| := by positivity
    nlinarith
  have h2 : B * |ν - lam| < ε := by
    rw [lt_div_iff₀ hB0] at hν2
    linarith
  nlinarith [abs_nonneg (ν - lam)]

/-- **Theorem 4.96.** `x(t, λ)` and `x^Δ(t, λ)` are differentiable in `λ`, and for
`t ∈ [ρ(a), b]`,
`x(t, λ) ∂_λ x^Δ(t, λ) - x^Δ(t, λ) ∂_λ x(t, λ) = -∫_{ρ(a)}^t (x^σ(τ, λ))² Δτ`. -/
theorem hasDerivAt_sol (lam : ℝ) {t : ℝ} (ht : t ∈ T) (hat : T.ρ P.a ≤ t) (htb : t ≤ P.b) :
    ∃ d₀ d₁ : ℝ, HasDerivAt (fun ν ↦ P.sol ν t) d₀ lam ∧
      HasDerivAt (fun ν ↦ T.deltaDeriv (P.sol ν) t) d₁ lam ∧
      P.sol lam t * d₁ - T.deltaDeriv (P.sol lam) t * d₀ =
        -T.deltaIntegral (fun τ ↦ P.sol lam (T.σ τ) ^ 2) (T.ρ P.a) t := by
  obtain ⟨u, v, hu, hv, hu0, hu1, hv0, hv1, hC⟩ :=
    exists_fundamental (P.selfAdjointHyp lam) P.rho_a_mem_kappa
  have htk := P.mem_kappa_of_le_b ht htb
  obtain ⟨Iu, hIu⟩ : ∃ Iu : ℝ → ℝ,
      Iu = fun ν ↦ T.deltaIntegral (fun s ↦ u (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t :=
    ⟨_, rfl⟩
  obtain ⟨Iv, hIv⟩ : ∃ Iv : ℝ → ℝ,
      Iv = fun ν ↦ T.deltaIntegral (fun s ↦ v (T.σ s) * P.sol ν (T.σ s)) (T.ρ P.a) t :=
    ⟨_, rfl⟩
  have cu : ContinuousAt Iu lam :=
    hIu ▸ P.integral_sol_continuousAt lam hu.1.continuousOn ht hat htb
  have cv : ContinuousAt Iv lam :=
    hIv ▸ P.integral_sol_continuousAt lam hv.1.continuousOn ht hat htb
  have hslope : ∀ (F : ℝ → ℝ) (p₁ p₂ : ℝ),
      (∀ ν, F ν - F lam = (lam - ν) * (p₁ * Iu ν - p₂ * Iv ν)) →
      HasDerivAt F (-(p₁ * Iu lam - p₂ * Iv lam)) lam := by
    intro F p₁ p₂ hF
    rw [hasDerivAt_iff_tendsto_slope]
    have hg : Tendsto (fun ν ↦ -(p₁ * Iu ν - p₂ * Iv ν)) (𝓝[≠] lam)
        (𝓝 (-(p₁ * Iu lam - p₂ * Iv lam))) :=
      (((continuousAt_const.mul cu).sub (continuousAt_const.mul cv)).neg).tendsto.mono_left
        nhdsWithin_le_nhds
    refine hg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ν hν
    rw [slope_def_field, hF ν, eq_div_iff (sub_ne_zero.mpr hν)]
    ring
  refine ⟨_, _, hslope (fun ν ↦ P.sol ν t) (v t) (u t) (fun ν ↦ by
      rw [(P.sol_sub_eq lam ν hu hv hC).1 t ht, hIu, hIv]),
    hslope (fun ν ↦ T.deltaDeriv (P.sol ν) t) (T.deltaDeriv v t) (T.deltaDeriv u t) (fun ν ↦ by
      rw [(P.sol_sub_eq lam ν hu hv hC).2 t htk, hIu, hIv]), ?_⟩
  have hx := IsSolution.eq_fundamental (P.selfAdjointHyp lam) P.rho_a_mem_kappa
    (P.sol_isSolution lam) hu hv hu0 hu1 hv0 hv1
  simp only [P.sol_rho_a, P.deltaDeriv_sol_rho_a] at hx
  have hxd := deltaDeriv_eq_comb hu.1 hv.1 htk hx
  have hW := hC t htk
  simp only [wronskian, Pi.one_apply, one_mul] at hW
  have hJ : P.β * Iu lam - P.α * Iv lam =
      T.deltaIntegral (fun τ ↦ P.sol lam (T.σ τ) ^ 2) (T.ρ P.a) t := by
    rw [hIu, hIv, deltaIntegral_congr_Ico hat (f := fun τ ↦ P.sol lam (T.σ τ) ^ 2)
      (g := fun s ↦ P.β * (u (T.σ s) * P.sol lam (T.σ s)) - P.α * (v (T.σ s) * P.sol lam (T.σ s)))
      (fun s hs _ _ ↦ by
        rw [hx _ (T.sigma_mem hs)]
        ring),
      T.deltaIntegral_sub ((isRdContinuous_const T _).mul
        ((isRdContinuous_sigma hu.1.continuousOn).mul
        (isRdContinuous_sigma (P.sol_continuousOn lam))))
        ((isRdContinuous_const T _).mul ((isRdContinuous_sigma hv.1.continuousOn).mul
        (isRdContinuous_sigma (P.sol_continuousOn lam)))) P.rho_a_mem ht,
      deltaIntegral_const_mul, deltaIntegral_const_mul]
  rw [hx t ht, hxd]
  linear_combination (-(P.β * Iu lam - P.α * Iv lam)) * hW - hJ

/-- A function continuous on `T` with `x^σ = 0` on `T ∩ [c, d)` vanishes on `T ∩ (c, d]`. -/
theorem eq_zero_of_sigma_eq_zero {x : ℝ → ℝ} (hx : ContinuousOn x (T : Set ℝ)) {c d : ℝ}
    (hc : c ∈ T) (h0 : ∀ s ∈ T, c ≤ s → s < d → x (T.σ s) = 0) :
    ∀ s ∈ T, c < s → s ≤ d → x s = 0 := by
  intro s hs hcs hsd
  rcases T.isLeftScattered_or_isLeftDense_or_isLeast hs with hls | hld | hleast
  · rw [← T.sigma_rho_of_isLeftScattered hls]
    exact h0 _ (T.rho_mem hs) (T.le_rho_of_lt hc hcs) (hls.rho_lt.trans_le hsd)
  · by_contra hne
    have hev : ∀ᶠ y in 𝓝[(T : Set ℝ)] s, x y ≠ 0 := (hx s hs).eventually_ne hne
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    obtain ⟨s', hs'T, hs'1, hs'2⟩ := (T.isLeftDense_iff hs).mp hld (min ε (s - c))
      (lt_min hε (by linarith))
    have hcs' : c ≤ s' := by linarith [min_le_right ε (s - c)]
    have hσ1 : s' < T.σ s' ∨ s' = T.σ s' := (T.le_sigma s').lt_or_eq
    have hσ2 : T.σ s' ≤ s := T.sigma_le_of_lt hs hs'2
    refine hball ⟨?_, T.sigma_mem hs'T⟩ (h0 s' hs'T hcs' (hs'2.trans_le hsd))
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> rcases hσ1 with h | h <;> linarith [min_le_left ε (s - c), T.le_sigma s']
  · exact absurd (hleast.2 hc) (not_le.mpr hcs)

/-- `∫_{ρ(a)}^b (x^σ)² Δt > 0` for a nontrivial solution of `L(x) + λx^σ = 0`. -/
theorem integral_sq_pos {lam : ℝ} {x : ℝ → ℝ} (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x)
    (hne : ∃ t ∈ T, x t ≠ 0) : 0 < T.deltaIntegral (fun τ ↦ x (T.σ τ) ^ 2) (T.ρ P.a) P.b := by
  have hrb := P.rho_a_lt_b
  have hg : T.IsRdContinuous (fun τ ↦ x (T.σ τ) ^ 2) := by
    have := (isRdContinuous_sigma hx.1.continuousOn).mul (isRdContinuous_sigma hx.1.continuousOn)
    simpa only [sq] using this
  rcases (deltaIntegral_nonneg_of_nonneg hrb.le (f := fun τ ↦ x (T.σ τ) ^ 2)
    (fun t _ _ _ ↦ sq_nonneg _)).lt_or_eq with h | h
  · exact h
  exfalso
  rw [T.deltaIntegral_of_le _ hrb.le] at h
  have hae := (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun τ ↦ sq_nonneg _) (hg.integrableOn_Ico P.rho_a_mem
      P.b_mem_T)).mp h.symm
  have h0 : ∀ s ∈ T, T.ρ P.a ≤ s → s < P.b → x (T.σ s) = 0 := fun s hs h1 h2 ↦
    (pow_eq_zero_iff (n := 2) two_ne_zero).mp (eq_zero_of_ae_eq_zero hg P.b_mem_T hae hs h1 h2)
  have hz := eq_zero_of_sigma_eq_zero hx.1.continuousOn P.rho_a_mem h0
  -- a point `c ∈ [ρ(a), b)` with `x = 0` on `[c, b]`
  obtain ⟨c, hcT, hrc, hcb, hzc⟩ : ∃ c ∈ T, T.ρ P.a ≤ c ∧ c < P.b ∧
      ∀ s ∈ T, c ≤ s → s ≤ P.b → x s = 0 := by
    rcases T.sigma_eq_self_or_isRightScattered P.rho_a_mem with hσ | hrs
    · refine ⟨_, P.rho_a_mem, le_rfl, hrb, fun s hs hrs hsb ↦ ?_⟩
      rcases hrs.lt_or_eq with h' | h'
      · exact hz s hs h' hsb
      · rw [← h', ← hσ]
        exact h0 _ P.rho_a_mem le_rfl hrb
    · have hσb : T.σ (T.ρ P.a) < P.b := by
        refine (T.sigma_le_of_lt P.b_mem_T hrb).lt_of_ne fun heq ↦ ?_
        have ha : P.a = T.ρ P.a := by
          by_contra hne'
          have hlt : T.ρ P.a < P.a := P.rho_a_le_a.lt_of_ne (Ne.symm hne')
          exact T.not_mem_of_lt_of_lt_sigma hlt (heq ▸ P.a_lt_b) P.a_mem
        have hars : T.IsRightScattered P.a := ha ▸ hrs
        exact (P.scattered_a hars).rho_lt.ne' ha
      exact ⟨_, T.sigma_mem P.rho_a_mem, T.le_sigma _, hσb,
        fun s hs h1 h2 ↦ hz s hs (hrs.lt_sigma.trans_le h1) h2⟩
  have hck : c ∈ T.kappa := P.mem_kappa_of_le_b hcT hcb.le
  have hd : T.deltaDeriv x c = 0 := by
    have hD := (hx.1.1 c hck).hasDeltaDerivAt
    rcases T.sigma_eq_self_or_isRightScattered hcT with hσ | hrs
    · exact eq_zero_of_hasDeltaDerivAt_of_eq_zero hcT P.b_mem_T hcb hσ hD hzc
    · have h1 := hD.apply_sigma hcT
      rw [hzc _ (T.sigma_mem hcT) (T.le_sigma c) (T.sigma_le_of_lt P.b_mem_T hcb),
        hzc c hcT le_rfl hcb.le, smul_eq_mul, zero_add] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hrs.mu_pos.ne'
  have hpos := sq_add_quasiDeriv_sq_pos (P.selfAdjointHyp lam) hx hne hck
  simp only [quasiDeriv, Pi.one_apply, one_mul, hd, hzc c hcT le_rfl hcb.le] at hpos
  norm_num at hpos

/-- `A(λ) = R_b(x(·, λ))` is differentiable. -/
theorem hasDerivAt_charFun (lam : ℝ) : ∃ d₀ d₁ : ℝ,
    HasDerivAt P.charFun (P.γ * d₀ + P.δ * d₁) lam ∧
      P.sol lam P.b * d₁ - T.deltaDeriv (P.sol lam) P.b * d₀ =
        -T.deltaIntegral (fun τ ↦ P.sol lam (T.σ τ) ^ 2) (T.ρ P.a) P.b := by
  obtain ⟨d₀, d₁, h₀, h₁, h⟩ := P.hasDerivAt_sol lam P.b_mem_T P.rho_a_lt_b.le le_rfl
  exact ⟨d₀, d₁, (h₀.const_mul P.γ).add (h₁.const_mul P.δ), h⟩

/-- The eigenvalues of (4.51) are isolated. -/
theorem isolated (lam : ℝ) : ∀ᶠ ν in 𝓝[≠] lam, ¬P.IsEigenvalue ν := by
  simp only [isEigenvalue_iff]
  obtain ⟨d₀, d₁, hA, hid⟩ := P.hasDerivAt_charFun lam
  by_cases h0 : P.charFun lam = 0
  · have hd : P.γ * d₀ + P.δ * d₁ ≠ 0 := by
      intro hd
      have hw := wronskian_eq_zero_of_bc P.cd_ne_zero h0 hd
      have hpos := P.integral_sq_pos (P.sol_isSolution lam) (P.sol_ne_zero lam)
      rw [hid] at hw
      linarith
    have he : ∀ᶠ ν in 𝓝[≠] lam, P.charFun ν ≠ P.charFun lam := hA.eventually_ne hd
    filter_upwards [he] with ν hν
    rwa [h0] at hν
  · exact (hA.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds

/-! ### Lemma 4.99 -/

section Sol

variable {lam : ℝ} {x : ℝ → ℝ}

theorem deltaDeriv_quasiDeriv_eq (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) {t : ℝ}
    (ht : t ∈ kappa2 T) : T.deltaDeriv (T.deltaDeriv x) t = -((P.q t + lam) * x (T.σ t)) := by
  have h := hx.2 t ht
  have e : quasiDeriv T 1 x = T.deltaDeriv x := by funext s; simp [quasiDeriv]
  simp only [L, Pi.zero_apply, e] at h
  linear_combination h

theorem hasDeltaDerivAt_deltaDeriv (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) {t : ℝ}
    (ht : t ∈ kappa2 T) :
    T.HasDeltaDerivAt (T.deltaDeriv x) (-((P.q t + lam) * x (T.σ t))) t := by
  have e : quasiDeriv T 1 x = T.deltaDeriv x := by funext s; simp [quasiDeriv]
  have h := (hx.1.3 t ht).hasDeltaDerivAt
  rw [e] at h
  rwa [← P.deltaDeriv_quasiDeriv_eq hx ht]

theorem sol_sigma (hx : IsInD T 1 x) {t : ℝ} (ht : t ∈ T.kappa) :
    x (T.σ t) = x t + T.μ t * T.deltaDeriv x t := by
  simpa using (hx.1 t ht).hasDeltaDerivAt.apply_sigma (T.kappa_subset ht)

theorem deltaDeriv_sigma (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) {t : ℝ}
    (ht : t ∈ kappa2 T) : T.deltaDeriv x (T.σ t) =
      T.deltaDeriv x t - T.μ t * ((P.q t + lam) * x (T.σ t)) := by
  have h := (P.hasDeltaDerivAt_deltaDeriv hx ht).apply_sigma (T.kappa_subset ht.1)
  rw [h, smul_eq_mul]
  ring

theorem continuousWithinAt_deltaDeriv (hx : IsInD T 1 x) {t : ℝ} (ht : t ∈ T.kappa) :
    ContinuousWithinAt (T.deltaDeriv x) (T : Set ℝ) t := by
  have h := continuousWithinAt_quasiDeriv hx ht
  have e : quasiDeriv T 1 x = T.deltaDeriv x := by funext s; simp [quasiDeriv]
  rwa [e] at h

/-- `x(t)² + (x^Δ(t))² > 0` for a nontrivial solution. -/
theorem sq_add_sq_pos (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) (hne : ∃ t ∈ T, x t ≠ 0)
    {t : ℝ} (ht : t ∈ T.kappa) : 0 < x t ^ 2 + T.deltaDeriv x t ^ 2 := by
  have h := sq_add_quasiDeriv_sq_pos (P.selfAdjointHyp lam) hx hne ht
  simpa [quasiDeriv] using h

/-- `x^Δ(t)² + x(σ(t))² > 0` for a nontrivial solution. -/
theorem sq_add_sq_sigma_pos (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x)
    (hne : ∃ t ∈ T, x t ≠ 0) {t : ℝ} (ht : t ∈ T.kappa) :
    0 < T.deltaDeriv x t ^ 2 + x (T.σ t) ^ 2 := by
  have h := P.sq_add_sq_pos hx hne ht
  rw [sol_sigma hx.1 ht]
  by_contra hle
  push Not at hle
  have h1 : T.deltaDeriv x t = 0 := by
    nlinarith [sq_nonneg (T.deltaDeriv x t), sq_nonneg (x t + T.μ t * T.deltaDeriv x t)]
  have h2 : x t + T.μ t * T.deltaDeriv x t = 0 := by
    nlinarith [sq_nonneg (T.deltaDeriv x t), sq_nonneg (x t + T.μ t * T.deltaDeriv x t)]
  rw [h1, mul_zero, add_zero] at h2
  rw [h1, h2] at h
  norm_num at h

/-- `q + λ ≤ -1` on `[ρ(a), b]` for `λ ≤ λ*`. -/
theorem q_add_le (hlam : lam ≤ P.lambdaStar) {t : ℝ} (ht : t ∈ T) (hrt : T.ρ P.a ≤ t)
    (htb : t ≤ P.b) : P.q t + lam ≤ -1 := by
  obtain ⟨M, -, hM⟩ := P.rdContinuous_q.exists_norm_le_on_Icc (T.ρ P.a) P.b
  have hbdd : BddAbove (P.q '' {t | t ∈ T ∧ T.ρ P.a ≤ t ∧ t ≤ P.b}) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM s ⟨hs.1, hs.2.1, hs.2.2⟩)
  have h := le_csSup hbdd ⟨t, ⟨ht, hrt, htb⟩, rfl⟩
  simp only [lambdaStar] at hlam
  linarith

end Sol

/-- **Lemma 4.99 (i).** Let `λ ≤ λ*` and let `x` be a nontrivial solution of
`L(x) + λx^σ = 0`. If `x` has a generalized zero in `{t₁} ∪ (t₁, σ(t₁))`, i.e.
`x(t₁) x(σ(t₁)) ≤ 0`, then `x^Δ` has none there: `x^Δ(t₁) x^Δ(σ(t₁)) > 0`. -/
theorem lemma_4_99_i {lam : ℝ} (hlam : lam ≤ P.lambdaStar) {x : ℝ → ℝ}
    (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) (hne : ∃ t ∈ T, x t ≠ 0) {t₁ : ℝ}
    (ht₁ : t₁ ∈ T) (hat : T.ρ P.a ≤ t₁) (htb : t₁ ≤ P.b) (hσ : T.σ t₁ ∈ T.kappa)
    (hz : x t₁ * x (T.σ t₁) ≤ 0) :
    0 < T.deltaDeriv x t₁ * T.deltaDeriv x (T.σ t₁) := by
  have htk : t₁ ∈ T.kappa := P.mem_kappa_of_le_b ht₁ htb
  have ht2 : t₁ ∈ kappa2 T := ⟨htk, hσ⟩
  have hm := P.q_add_le hlam ht₁ hat htb
  have hpos := P.sq_add_sq_sigma_pos hx hne htk
  rw [P.deltaDeriv_sigma hx ht2]
  have hs := sol_sigma hx.1 htk
  set X := x t₁
  set Y := x (T.σ t₁)
  set D := T.deltaDeriv x t₁
  set m := P.q t₁ + lam
  have e : D * (D - T.μ t₁ * (m * Y)) = D ^ 2 - m * Y ^ 2 + m * X * Y := by
    have : T.μ t₁ * D = Y - X := by rw [hs]; ring
    linear_combination (-(m * Y)) * this
  rw [e]
  nlinarith [sq_nonneg D, sq_nonneg Y]

/-- **Lemma 4.99 (ii).** Under the hypotheses of (i), `x x^Δ` has a generalized zero in
`{t₁} ∪ (t₁, σ(t₁))`. -/
theorem lemma_4_99_ii {lam : ℝ} (hlam : lam ≤ P.lambdaStar) {x : ℝ → ℝ}
    (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) (hne : ∃ t ∈ T, x t ≠ 0) {t₁ : ℝ}
    (ht₁ : t₁ ∈ T) (hat : T.ρ P.a ≤ t₁) (htb : t₁ ≤ P.b) (hσ : T.σ t₁ ∈ T.kappa)
    (hz : x t₁ * x (T.σ t₁) ≤ 0) :
    x t₁ * T.deltaDeriv x t₁ * (x (T.σ t₁) * T.deltaDeriv x (T.σ t₁)) ≤ 0 := by
  have h := P.lemma_4_99_i hlam hx hne ht₁ hat htb hσ hz
  have e : x t₁ * T.deltaDeriv x t₁ * (x (T.σ t₁) * T.deltaDeriv x (T.σ t₁)) =
      (x t₁ * x (T.σ t₁)) * (T.deltaDeriv x t₁ * T.deltaDeriv x (T.σ t₁)) := by ring
  rw [e]
  exact mul_nonpos_of_nonpos_of_nonneg hz h.le

/-- **Lemma 4.99 (iii).** For `λ ≤ λ*` and a nontrivial solution `x`, `x x^Δ` is strictly
increasing on `[ρ(a), b]`. -/
theorem lemma_4_99_iii {lam : ℝ} (hlam : lam ≤ P.lambdaStar) {x : ℝ → ℝ}
    (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) (hne : ∃ t ∈ T, x t ≠ 0) :
    StrictMonoOn (fun t ↦ x t * T.deltaDeriv x t) {t | t ∈ T ∧ T.ρ P.a ≤ t ∧ t ≤ P.b} := by
  rintro s ⟨hs, hrs, hsb⟩ t ⟨ht, hrt, htb⟩ hst
  refine lt_of_hasDeltaDerivAt_pos (f := fun t ↦ x t * T.deltaDeriv x t)
    (f' := fun u ↦ T.deltaDeriv x u * T.deltaDeriv x u +
      x (T.σ u) * -((P.q u + lam) * x (T.σ u))) hs ht hst (fun u hu hsu hut ↦ ?_)
    (((hx.1.continuousOn t ht).mul
      (continuousWithinAt_deltaDeriv hx.1 (P.mem_kappa_of_le_b ht htb))))
  have hub : u < P.b := hut.trans_le htb
  have hu2 := P.mem_kappa2_of_lt_b hu hub
  refine ⟨((hx.1.1 u hu2.1).hasDeltaDerivAt.mul (P.hasDeltaDerivAt_deltaDeriv hx hu2) hu), ?_⟩
  have hm := P.q_add_le hlam hu (hrs.trans hsu) hub.le
  have hpos := P.sq_add_sq_sigma_pos hx hne hu2.1
  nlinarith [sq_nonneg (T.deltaDeriv x u), sq_nonneg (x (T.σ u))]

/-- **Lemma 4.99 (iv).** If `(x x^Δ)(t₂) ≥ 0`, then `x` has no generalized zeros in `(t₂, b]`. -/
theorem lemma_4_99_iv {lam : ℝ} (hlam : lam ≤ P.lambdaStar) {x : ℝ → ℝ}
    (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) (hne : ∃ t ∈ T, x t ≠ 0) {t₂ : ℝ}
    (ht₂ : t₂ ∈ T) (hat : T.ρ P.a ≤ t₂) (htb : t₂ ≤ P.b) (h : 0 ≤ x t₂ * T.deltaDeriv x t₂) :
    ∀ t ∈ T, t₂ < t → t ≤ P.b → ¬HasGenZeroAt T 1 x t := by
  have hmono := P.lemma_4_99_iii hlam hx hne
  have hge : ∀ s ∈ T, t₂ ≤ s → s ≤ P.b → 0 ≤ x s * T.deltaDeriv x s := by
    intro s hs h1 h2
    rcases h1.lt_or_eq with h1 | h1
    · exact h.trans (hmono ⟨ht₂, hat, htb⟩ ⟨hs, hat.trans h1.le, h2⟩ h1).le
    · rw [← h1]; exact h
  intro t ht htt htb'
  have hpos : 0 < x t * T.deltaDeriv x t :=
    h.trans_lt (hmono ⟨ht₂, hat, htb⟩ ⟨ht, hat.trans htt.le, htb'⟩ htt)
  rintro (h0 | ⟨hls, hneg⟩)
  · rw [h0, zero_mul] at hpos
    exact lt_irrefl _ hpos
  · have hρ : t₂ ≤ T.ρ t := T.le_rho_of_lt ht₂ htt
    have hρT := T.rho_mem ht
    have hρb : T.ρ t ≤ P.b := (T.rho_le t).trans htb'
    have hρk := P.mem_kappa_of_le_b hρT hρb
    have hs := sol_sigma hx.1 hρk
    rw [T.sigma_rho_of_isLeftScattered hls] at hs
    have h1 := hge _ hρT hρ hρb
    have : 0 ≤ x (T.ρ t) * x t := by
      rw [hs]
      nlinarith [sq_nonneg (x (T.ρ t)), T.mu_nonneg (T.ρ t)]
    simp only [Pi.one_apply, one_mul] at hneg
    linarith

/-- **Lemma 4.99 (v).** `[ρ(a), b]` contains at most one generalized zero of `x`. -/
theorem lemma_4_99_v {lam : ℝ} (hlam : lam ≤ P.lambdaStar) {x : ℝ → ℝ}
    (hx : IsSolution T 1 (fun t ↦ P.q t + lam) 0 x) (hne : ∃ t ∈ T, x t ≠ 0) {t₁ t₂ : ℝ}
    (h₁ : IsGenZeroIn T 1 x (T.ρ P.a) P.b t₁) (h₂ : IsGenZeroIn T 1 x (T.ρ P.a) P.b t₂) :
    t₁ = t₂ := by
  have key : ∀ s t, IsGenZeroIn T 1 x (T.ρ P.a) P.b s → IsGenZeroIn T 1 x (T.ρ P.a) P.b t →
      s < t → False := by
    intro s t hs ht hst
    obtain ⟨hsT, hrs, hsb, hs0⟩ := hs
    obtain ⟨htT, -, htb, ht0⟩ := ht
    have hge : 0 ≤ x s * T.deltaDeriv x s := by
      rcases hs0 with h0 | ⟨hrs', hls, hneg⟩
      · rw [h0, zero_mul]
      · simp only [Pi.one_apply, one_mul] at hneg
        have hρT := T.rho_mem hsT
        have hrρ : T.ρ P.a ≤ T.ρ s := T.le_rho_of_lt P.rho_a_mem hrs'
        have hσ := T.sigma_rho_of_isLeftScattered hls
        have hρb : T.ρ s ≤ P.b := (T.rho_le s).trans hsb
        have hii := P.lemma_4_99_ii hlam hx hne hρT hrρ hρb
          (by rw [hσ]; exact P.mem_kappa_of_le_b hsT hsb) (by rw [hσ]; exact hneg.le)
        rw [hσ] at hii
        have hlt := P.lemma_4_99_iii hlam hx hne ⟨hρT, hrρ, hρb⟩ ⟨hsT, hrs, hsb⟩ hls.rho_lt
        simp only at hlt
        by_contra hneg'
        push Not at hneg'
        nlinarith
    refine P.lemma_4_99_iv hlam hx hne hsT hrs hsb hge t htT hst htb ?_
    rcases ht0 with h0 | ⟨-, hls, hneg⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hls, hneg⟩
  rcases lt_trichotomy t₁ t₂ with h | h | h
  · exact (key _ _ h₁ h₂ h).elim
  · exact h
  · exact (key _ _ h₂ h₁ h).elim

/-! ### Theorem 4.100 -/

/-- At a point with `σ(t) = t`, a function with `f(t) > 0`, or with `f(t) ≥ 0` and `f^Δ(t) > 0`,
is positive just to the right of `t`. -/
theorem pos_right_of_hasDeltaDerivAt {f : ℝ → ℝ} {f' t : ℝ} (ht : t ∈ T) (hσ : T.σ t = t)
    (hf : T.HasDeltaDerivAt f f' t) (h0 : 0 ≤ f t) (h : 0 < f t ∨ 0 < f') :
    ∃ δ > 0, ∀ s ∈ T, t < s → s < t + δ → 0 < f s := by
  rcases h with h | h
  · have hev : ∀ᶠ y in 𝓝[(T : Set ℝ)] t, 0 < f y :=
      (hf.continuousWithinAt ht).eventually (lt_mem_nhds h)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨ε, hε, fun s hs hts hsε ↦ hball ⟨?_, hs⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [T.hasDeltaDerivAt_iff_hasDerivWithinAt hσ, hasDerivWithinAt_iff_tendsto_slope] at hf
    have hev : ∀ᶠ y in 𝓝[(T : Set ℝ) \ {t}] t, 0 < slope f t y :=
      hf.eventually (lt_mem_nhds h)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨ε, hε, fun s hs hts hsε ↦ ?_⟩
    have h1 : 0 < slope f t s := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith, hs, hts.ne'⟩
    rw [slope_def_field] at h1
    have h2 : 0 < f s - f t := (div_pos_iff_of_pos_right (sub_pos.mpr hts)).mp h1
    linarith

/-- A function continuous at a left-dense `t` and nonnegative on `[c, t)` is nonnegative at
`t`. -/
theorem nonneg_of_left {f : ℝ → ℝ} {c t : ℝ} (ht : t ∈ T) (hld : T.IsLeftDense t) (hct : c < t)
    (hf : ContinuousWithinAt f (T : Set ℝ) t) (h : ∀ s ∈ T, c ≤ s → s < t → 0 ≤ f s) :
    0 ≤ f t := by
  by_contra hneg
  push Not at hneg
  have hev : ∀ᶠ y in 𝓝[(T : Set ℝ)] t, f y < 0 := hf.eventually (gt_mem_nhds hneg)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨s, hsT, hs1, hs2⟩ := (T.isLeftDense_iff ht).mp hld (min ε (t - c))
    (lt_min hε (by linarith))
  have h1 : f s < 0 := hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left ε (t - c)], hsT⟩
  have h2 := h s hsT (by linarith [min_le_right ε (t - c)]) hs2
  linarith

theorem q_le {t : ℝ} (ht : t ∈ T) (hrt : T.ρ P.a ≤ t) (htb : t ≤ P.b) :
    P.q t ≤ -1 - P.lambdaStar := by
  have h := P.q_add_le (lam := P.lambdaStar) le_rfl ht hrt htb
  linarith

section Growth

variable {ν : ℝ} {x : ℝ → ℝ} (hν : ν ≤ P.lambdaStar)
  (hx : IsSolution T 1 (fun t ↦ P.q t + ν) 0 x) (hne : ∃ t ∈ T, x t ≠ 0)
  {t₂ : ℝ} (ht₂ : t₂ ∈ T) (hrt₂ : T.ρ P.a ≤ t₂)
  (h0 : 0 ≤ x t₂) (h1 : 0 ≤ T.deltaDeriv x t₂)
include hν hx hne ht₂ hrt₂ h0 h1

/-- If `x(t₂) ≥ 0` and `x^Δ(t₂) ≥ 0`, then `x ≥ 0` and `x^Δ ≥ 0` on `[t₂, b]`. -/
theorem nonneg_of_start : ∀ t ∈ T, t₂ ≤ t → t ≤ P.b → 0 ≤ x t ∧ 0 ≤ T.deltaDeriv x t := by
  refine T.induction_Icc ht₂ ⟨h0, h1⟩ ?_ ?_ ?_
  · intro t ht h2t htb _ ⟨hxt, hdt⟩
    have ht2 := P.mem_kappa2_of_lt_b ht htb
    have hm := P.q_add_le hν ht (hrt₂.trans h2t) htb.le
    have hσ : 0 ≤ x (T.σ t) := by
      rw [sol_sigma hx.1 ht2.1]
      exact add_nonneg hxt (mul_nonneg (T.mu_nonneg t) hdt)
    refine ⟨hσ, ?_⟩
    rw [P.deltaDeriv_sigma hx ht2]
    have : 0 ≤ T.μ t * (-(P.q t + ν) * x (T.σ t)) :=
      mul_nonneg (T.mu_nonneg t) (mul_nonneg (by linarith) hσ)
    nlinarith
  · intro t ht h2t htb hrd ⟨hxt, hdt⟩
    have ht2 := P.mem_kappa2_of_lt_b ht htb
    have hσ := hrd.sigma_eq
    have hpos := P.sq_add_sq_pos hx hne ht2.1
    have hm := P.q_add_le hν ht (hrt₂.trans h2t) htb.le
    obtain ⟨δ₁, hδ₁, hS₁⟩ := pos_right_of_hasDeltaDerivAt ht hσ
      (hx.1.1 t ht2.1).hasDeltaDerivAt hxt (by
        by_contra hc
        push Not at hc
        have : x t = 0 := le_antisymm hc.1 hxt
        have : T.deltaDeriv x t = 0 := le_antisymm hc.2 hdt
        nlinarith)
    obtain ⟨δ₂, hδ₂, hS₂⟩ := pos_right_of_hasDeltaDerivAt ht hσ
      (P.hasDeltaDerivAt_deltaDeriv hx ht2) hdt (by
        by_contra hc
        push Not at hc
        have hd0 : T.deltaDeriv x t = 0 := le_antisymm hc.1 hdt
        rw [hσ] at hc
        have hx0 : 0 < x t := by
          rcases hxt.lt_or_eq with h | h
          · exact h
          · rw [← h, hd0] at hpos; norm_num at hpos
        nlinarith)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hts hsδ _ ↦
      ⟨(hS₁ s hs hts (hsδ.trans_le (by linarith [min_le_left δ₁ δ₂]))).le,
        (hS₂ s hs hts (hsδ.trans_le (by linarith [min_le_right δ₁ δ₂]))).le⟩⟩
  · intro t ht h2t htb hld hS
    have htk := P.mem_kappa_of_le_b ht htb
    exact ⟨nonneg_of_left ht hld h2t (hx.1.continuousOn t ht) fun s hs h1 h2 ↦ (hS s hs h1 h2).1,
      nonneg_of_left ht hld h2t (continuousWithinAt_deltaDeriv hx.1 htk)
        fun s hs h1 h2 ↦ (hS s hs h1 h2).2⟩

/-- `x` and `x^Δ` are nondecreasing on `[t₂, b]`. -/
theorem mono_of_start {u t : ℝ} (hu : u ∈ T) (ht : t ∈ T) (h2u : t₂ ≤ u) (hut : u ≤ t)
    (htb : t ≤ P.b) : x u ≤ x t ∧ T.deltaDeriv x u ≤ T.deltaDeriv x t := by
  have hnn := P.nonneg_of_start hν hx hne ht₂ hrt₂ h0 h1
  have htk := P.mem_kappa_of_le_b ht htb
  constructor
  · have := le_of_hasDeltaDerivAt_nonpos (f := fun s ↦ -x s)
      (f' := fun s ↦ -T.deltaDeriv x s) hu ht hut
      (fun s hs hus hst ↦ ⟨
        ((hx.1.1 s (P.mem_kappa_of_le_b hs (hst.le.trans htb))).hasDeltaDerivAt).neg,
        by linarith [(hnn s hs (h2u.trans hus) (hst.le.trans htb)).2]⟩)
      (hx.1.continuousOn t ht).neg
    linarith
  · have := le_of_hasDeltaDerivAt_nonpos (f := fun s ↦ -T.deltaDeriv x s)
      (f' := fun s ↦ (P.q s + ν) * x (T.σ s)) hu ht hut
      (fun s hs hus hst ↦ by
        have hs2 := P.mem_kappa2_of_lt_b hs (hst.trans_le htb)
        refine ⟨by simpa using (P.hasDeltaDerivAt_deltaDeriv hx hs2).neg, ?_⟩
        have hm := P.q_add_le hν hs (hrt₂.trans (h2u.trans hus)) (hst.le.trans htb)
        have hσ := (hnn _ (T.sigma_mem hs) ((h2u.trans hus).trans (T.le_sigma s))
          ((T.sigma_le_of_lt ht hst).trans htb)).1
        nlinarith)
      (continuousWithinAt_deltaDeriv hx.1 htk).neg
    linarith

/-- Convexity: `x(t) ≥ x(t₂) + x^Δ(t₂)(t - t₂)` on `[t₂, b]`. -/
theorem ge_tangent {t : ℝ} (ht : t ∈ T) (h2t : t₂ ≤ t) (htb : t ≤ P.b) :
    x t₂ + T.deltaDeriv x t₂ * (t - t₂) ≤ x t := by
  have := le_of_hasDeltaDerivAt_nonpos
    (f := fun s ↦ x t₂ + T.deltaDeriv x t₂ * (s - t₂) - x s)
    (f' := fun s ↦ T.deltaDeriv x t₂ * 1 - T.deltaDeriv x s) ht₂ ht h2t
    (fun s hs h2s hst ↦ by
      refine ⟨by
        convert ((hasDeltaDerivAt_const T (x t₂) s).add (((hasDeltaDerivAt_id T s).sub
          (hasDeltaDerivAt_const T t₂ s)).const_mul (T.deltaDeriv x t₂))).sub
          ((hx.1.1 s (P.mem_kappa_of_le_b hs (hst.le.trans htb))).hasDeltaDerivAt) using 1
        ring, ?_⟩
      have := (P.mono_of_start hν hx hne ht₂ hrt₂ h0 h1 ht₂ hs le_rfl h2s
        (hst.le.trans htb)).2
      linarith)
    (((continuousWithinAt_const.add (continuousWithinAt_const.mul
      (continuousWithinAt_id.sub continuousWithinAt_const))).sub (hx.1.continuousOn t ht)))
  simp only [sub_self, mul_zero, add_zero] at this
  linarith

/-- Growth of `x^Δ`: with `M = 1 + λ* - ν`,
`x^Δ(s) ≥ M (x(t₂)(s - t₂) + x^Δ(t₂)(s - t₂)²/2)` on `[t₂, b]`. -/
theorem deltaDeriv_ge_growth {s : ℝ} (hs : s ∈ T) (h2s : t₂ ≤ s) (hsb : s ≤ P.b) :
    (1 + P.lambdaStar - ν) * (x t₂ * (s - t₂) + T.deltaDeriv x t₂ * (1 / 2 * ((s - t₂) * (s - t₂))))
      ≤ T.deltaDeriv x s := by
  set M := 1 + P.lambdaStar - ν with hM
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  have hnn := P.nonneg_of_start hν hx hne ht₂ hrt₂ h0 h1
  have := le_of_hasDeltaDerivAt_nonpos
    (f := fun u ↦ M * (x t₂ * (u - t₂) + T.deltaDeriv x t₂ * (1 / 2 * ((u - t₂) * (u - t₂)))) -
      T.deltaDeriv x u)
    (f' := fun u ↦ M * (x t₂ * (1 - 0) + T.deltaDeriv x t₂ *
      (1 / 2 * ((1 - 0) * (u - t₂) + (T.σ u - t₂) * (1 - 0)))) - -((P.q u + ν) * x (T.σ u)))
    ht₂ hs h2s
    (fun u hu h2u hus ↦ by
      have hu2 := P.mem_kappa2_of_lt_b hu (hus.trans_le hsb)
      have hd1 := (hasDeltaDerivAt_id T u).sub (hasDeltaDerivAt_const T t₂ u)
      refine ⟨by
        convert (((hd1.const_mul (x t₂)).add (((hd1.mul hd1 hu).const_mul (1 / 2)).const_mul
          (T.deltaDeriv x t₂))).const_mul M).sub (P.hasDeltaDerivAt_deltaDeriv hx hu2) using 1,
        ?_⟩
      have hσT := T.sigma_mem hu
      have hσs : T.σ u ≤ s := T.sigma_le_of_lt hs hus
      have hσ0 := (hnn _ hσT (h2u.trans (T.le_sigma u)) (hσs.trans hsb)).1
      have htan := P.ge_tangent hν hx hne ht₂ hrt₂ h0 h1 hσT (h2u.trans (T.le_sigma u))
        (hσs.trans hsb)
      have hq := P.q_le hu (hrt₂.trans h2u) (hus.le.trans hsb)
      have hle : u - t₂ ≤ T.σ u - t₂ := by linarith [T.le_sigma u]
      have e1 : (P.q u + ν) * x (T.σ u) ≤ -M * x (T.σ u) := by
        rw [hM]; nlinarith
      have e2 : T.deltaDeriv x t₂ * (1 / 2 * ((1 - 0) * (u - t₂) + (T.σ u - t₂) * (1 - 0))) ≤
          T.deltaDeriv x t₂ * (T.σ u - t₂) := by
        apply mul_le_mul_of_nonneg_left _ h1; linarith
      have e3 : M * (x t₂ * (1 - 0) + T.deltaDeriv x t₂ *
          (1 / 2 * ((1 - 0) * (u - t₂) + (T.σ u - t₂) * (1 - 0)))) ≤ M * x (T.σ u) := by
        apply mul_le_mul_of_nonneg_left _ hM0; linarith
      linarith)
    ((continuousWithinAt_const.mul ((continuousWithinAt_const.mul
      (continuousWithinAt_id.sub continuousWithinAt_const)).add (continuousWithinAt_const.mul
      (continuousWithinAt_const.mul ((continuousWithinAt_id.sub continuousWithinAt_const).mul
      (continuousWithinAt_id.sub continuousWithinAt_const)))))).sub
      (continuousWithinAt_deltaDeriv hx.1 (P.mem_kappa_of_le_b hs hsb)))
  simp only [sub_self, mul_zero, add_zero] at this
  linarith

/-- `x^Δ(b) ≥ x^Δ(s) + M x(s)(b - s)` and `x(b) ≤ x(s) + (b - s) x^Δ(b)` for `s ∈ [t₂, b]`. -/
theorem ratio_bounds {s : ℝ} (hs : s ∈ T) (h2s : t₂ ≤ s) (hsb : s ≤ P.b) :
    T.deltaDeriv x s + (1 + P.lambdaStar - ν) * x s * (P.b - s) ≤ T.deltaDeriv x P.b ∧
      x P.b ≤ x s + (P.b - s) * T.deltaDeriv x P.b := by
  set M := 1 + P.lambdaStar - ν with hM
  have hnn := P.nonneg_of_start hν hx hne ht₂ hrt₂ h0 h1
  have hbk := P.b_mem
  constructor
  · have := le_of_hasDeltaDerivAt_nonpos
      (f := fun u ↦ T.deltaDeriv x s + M * x s * (u - s) - T.deltaDeriv x u)
      (f' := fun u ↦ 0 + M * x s * (1 - 0) - -((P.q u + ν) * x (T.σ u)))
      hs P.b_mem_T hsb
      (fun u hu hsu hub ↦ by
        have hu2 := P.mem_kappa2_of_lt_b hu hub
        refine ⟨((hasDeltaDerivAt_const T _ u).add (((hasDeltaDerivAt_id T u).sub
          (hasDeltaDerivAt_const T s u)).const_mul _)).sub
          (P.hasDeltaDerivAt_deltaDeriv hx hu2), ?_⟩
        have hσT := T.sigma_mem hu
        have hσ := (P.mono_of_start hν hx hne ht₂ hrt₂ h0 h1 hs hσT h2s
          (hsu.trans (T.le_sigma u)) (T.sigma_le_of_lt P.b_mem_T hub)).1
        have hq := P.q_le hu (hrt₂.trans (h2s.trans hsu)) hub.le
        have hxs := (hnn s hs h2s hsb).1
        have : (P.q u + ν) * x (T.σ u) ≤ -M * x (T.σ u) := by
          have := (hnn _ hσT (h2s.trans (hsu.trans (T.le_sigma u)))
            (T.sigma_le_of_lt P.b_mem_T hub)).1
          rw [hM]; nlinarith
        have : M * x s ≤ M * x (T.σ u) := mul_le_mul_of_nonneg_left hσ (by rw [hM]; linarith)
        linarith)
      ((continuousWithinAt_const.add (continuousWithinAt_const.mul
        (continuousWithinAt_id.sub continuousWithinAt_const))).sub
        (continuousWithinAt_deltaDeriv hx.1 hbk))
    simp only [sub_self, mul_zero, add_zero] at this
    linarith
  · have := le_of_hasDeltaDerivAt_nonpos
      (f := fun u ↦ x u - T.deltaDeriv x P.b * (u - s))
      (f' := fun u ↦ T.deltaDeriv x u - T.deltaDeriv x P.b * (1 - 0))
      hs P.b_mem_T hsb
      (fun u hu hsu hub ↦ ⟨((hx.1.1 u (P.mem_kappa_of_le_b hu hub.le)).hasDeltaDerivAt).sub
        (((hasDeltaDerivAt_id T u).sub (hasDeltaDerivAt_const T s u)).const_mul _), by
          have := (P.mono_of_start hν hx hne ht₂ hrt₂ h0 h1 hu P.b_mem_T (h2s.trans hsu) hub.le
            le_rfl).2
          linarith⟩)
      ((hx.1.continuousOn _ P.b_mem_T).sub (continuousWithinAt_const.mul
        (continuousWithinAt_id.sub continuousWithinAt_const)))
    simp only [sub_self, mul_zero, sub_zero] at this
    linarith

end Growth

/-- `σ(ρ(a)) = a` (by (4.54)). -/
theorem sigma_rho_a : T.σ (T.ρ P.a) = P.a := by
  rcases P.rho_a_le_a.lt_or_eq with h | h
  · exact T.sigma_rho_of_isLeftScattered ⟨P.a_mem, h⟩
  · rw [h]
    rcases T.sigma_eq_self_or_isRightScattered P.a_mem with hσ | hrs
    · exact hσ
    · exact absurd h (P.scattered_a hrs).rho_lt.ne

theorem rho_a_lt_kappa2 : T.ρ P.a ∈ kappa2 T := P.mem_kappa2_of_lt_b P.rho_a_mem P.rho_a_lt_b

theorem sol_a (ν : ℝ) : P.sol ν P.a = P.β - P.α * T.μ (T.ρ P.a) := by
  have h := sol_sigma (P.sol_isSolution ν).1 P.rho_a_mem_kappa
  rw [P.sigma_rho_a, P.sol_rho_a, P.deltaDeriv_sol_rho_a] at h
  rw [h]; ring

theorem deltaDeriv_sol_a (ν : ℝ) : T.deltaDeriv (P.sol ν) P.a =
    -P.α - T.μ (T.ρ P.a) * ((P.q (T.ρ P.a) + ν) * (P.β - P.α * T.μ (T.ρ P.a))) := by
  have h := P.deltaDeriv_sigma (P.sol_isSolution ν) P.rho_a_lt_kappa2
  rw [P.sigma_rho_a, P.deltaDeriv_sol_rho_a, P.sol_a] at h
  exact h

/-- A point of `T` strictly between `t` and `c ∈ T` if `σ(t) < c`. -/
theorem exists_between_of_sigma_lt {t c : ℝ} (ht : t ∈ T) (hc : c ∈ T) (hσ : T.σ t < c) :
    ∃ s ∈ T, t < s ∧ s < c := by
  rcases T.sigma_eq_self_or_isRightScattered ht with h | hrs
  · rw [h] at hσ
    have hrd : T.IsRightDense t := ⟨ht, h, c, hc, hσ⟩
    obtain ⟨s, hsT, h1, h2⟩ := (T.isRightDense_iff ht).mp hrd (c - t) (by linarith)
    exact ⟨s, hsT, h1, by linarith⟩
  · exact ⟨_, T.sigma_mem ht, hrs.lt_sigma, hσ⟩

/-- The conclusion of `exists_start`: a point `t₂ < b` from which `x(·, ν) ≥ 0` and
`x^Δ(·, ν) ≥ 0` for all sufficiently negative `ν`, with no generalized zeros in `(a, t₂]`. -/
def IsStart (t₂ c₀ ν₀ : ℝ) : Prop :=
  t₂ ∈ T ∧ 0 < c₀ ∧ ν₀ ≤ P.lambdaStar ∧ T.ρ P.a ≤ t₂ ∧ t₂ < P.b ∧
    (∀ ν ≤ ν₀, 0 ≤ P.sol ν t₂ ∧ 0 ≤ T.deltaDeriv (P.sol ν) t₂ ∧
      c₀ ≤ P.sol ν t₂ + T.deltaDeriv (P.sol ν) t₂ ∧
      ∀ t ∈ T, P.a < t → t ≤ t₂ → ¬HasGenZeroAt T 1 (P.sol ν) t) ∧
    ((∃ s₀ ∈ T, t₂ < s₀ ∧ s₀ < P.b) ∨
      Tendsto (fun ν ↦ T.deltaDeriv (P.sol ν) t₂) atBot atTop ∨
      (P.β = P.α * T.μ (T.ρ P.a) ∧ t₂ = P.a ∧ T.σ P.a = P.b))

/-- The start point when `a` is right-dense, `β > 0` and `α > 0`. -/
theorem exists_start_dense (hr : T.ρ P.a = P.a) (hσa : T.σ P.a = P.a) (hβ : 0 < P.β)
    (hα : 0 < P.α) : ∃ t₂ c₀ ν₀, P.IsStart t₂ c₀ ν₀ := by
  have hab := P.a_lt_b
  have hrd : T.IsRightDense P.a := ⟨P.a_mem, hσa, P.b, P.b_mem_T, hab⟩
  obtain ⟨τ, hτT, haτ, hτ⟩ := (T.isRightDense_iff P.a_mem).mp hrd (min (P.b - P.a)
    (P.β / (2 * P.α))) (lt_min (by linarith) (by positivity))
  have hτb : τ < P.b := by linarith [min_le_left (P.b - P.a) (P.β / (2 * P.α))]
  have hτa : τ - P.a ≤ P.β / (2 * P.α) := by linarith [min_le_right (P.b - P.a) (P.β / (2 * P.α))]
  have hατ : P.α * (τ - P.a) ≤ P.β / 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * P.α)] at hτa
    linarith
  set ν₀ := min P.lambdaStar (1 + P.lambdaStar - 2 * P.α / (P.β * (τ - P.a))) with hν₀
  have hrb := P.rho_a_lt_b
  -- the main estimate on `[a, τ]`
  have key : ∀ ν ≤ P.lambdaStar, ∀ t ∈ T, P.a ≤ t → t ≤ τ →
      0 < P.sol ν t ∧ -P.α ≤ T.deltaDeriv (P.sol ν) t ∧
        P.β - P.α * (t - P.a) ≤ P.sol ν t := by
    intro ν hν
    have hx := P.sol_isSolution ν
    set x := P.sol ν
    have hx0 : x P.a = P.β := by rw [← P.sol_rho_a ν, hr]
    have hx1 : T.deltaDeriv x P.a = -P.α := by rw [← P.deltaDeriv_sol_rho_a ν, hr]
    have hpos : ∀ t, P.a ≤ t → t ≤ τ → 0 < P.β - P.α * (t - P.a) := fun t h1 h2 ↦ by
      have : P.α * (t - P.a) ≤ P.α * (τ - P.a) := mul_le_mul_of_nonneg_left (by linarith) hα.le
      linarith
    have hm : ∀ t ∈ T, P.a ≤ t → t ≤ τ → P.q t + ν ≤ -1 := fun t ht h1 h2 ↦
      P.q_add_le hν ht (by rw [hr]; exact h1) (h2.trans hτb.le)
    refine T.induction_Icc P.a_mem ⟨by rw [hx0]; exact hβ, by rw [hx1], by rw [hx0]; simp⟩
      ?_ ?_ ?_
    · intro t ht hat htτ _ ⟨hxt, hdt, hlt⟩
      have ht2 := P.mem_kappa2_of_lt_b ht (htτ.trans hτb)
      have hστ : T.σ t ≤ τ := T.sigma_le_of_lt hτT htτ
      have hσ := sol_sigma hx.1 ht2.1
      have hlin : P.β - P.α * (T.σ t - P.a) ≤ x (T.σ t) := by
        rw [hσ, ← T.add_mu t]
        nlinarith [T.mu_nonneg t]
      have hxσ : 0 < x (T.σ t) := (hpos _ (hat.trans (T.le_sigma t)) hστ).trans_le hlin
      refine ⟨hxσ, ?_, hlin⟩
      rw [P.deltaDeriv_sigma hx ht2]
      have := hm t ht hat htτ.le
      have : 0 ≤ T.μ t * (-(P.q t + ν) * x (T.σ t)) :=
        mul_nonneg (T.mu_nonneg t) (mul_nonneg (by linarith) hxσ.le)
      nlinarith
    · intro t ht hat htτ hrdt ⟨hxt, hdt, hlt⟩
      have ht2 := P.mem_kappa2_of_lt_b ht (htτ.trans hτb)
      have hσt := hrdt.sigma_eq
      obtain ⟨δ₁, hδ₁, hS₁⟩ := pos_right_of_hasDeltaDerivAt ht hσt
        (hx.1.1 t ht2.1).hasDeltaDerivAt hxt.le (Or.inl hxt)
      obtain ⟨δ₂, hδ₂, hS₂⟩ := pos_right_of_hasDeltaDerivAt (f := fun s ↦ T.deltaDeriv x s + P.α)
        ht hσt ((P.hasDeltaDerivAt_deltaDeriv hx ht2).add (hasDeltaDerivAt_const T _ t))
        (by linarith) (by
          rcases (show (0 : ℝ) ≤ T.deltaDeriv x t + P.α by linarith).lt_or_eq with h | h
          · exact Or.inl h
          · right
            rw [hσt]
            have := hm t ht hat htτ.le
            nlinarith)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hts hsδ hsτ ↦ ?_⟩
      have hs1 : s < t + δ₁ := hsδ.trans_le (by linarith [min_le_left δ₁ δ₂])
      have hs2 : s < t + δ₂ := hsδ.trans_le (by linarith [min_le_right δ₁ δ₂])
      have hd : ∀ u ∈ T, t ≤ u → u < s → -P.α ≤ T.deltaDeriv x u := by
        intro u hu htu hus
        rcases htu.lt_or_eq with h | h
        · have := hS₂ u hu h (hus.trans hs2)
          linarith
        · rw [← h]; exact hdt
      refine ⟨hS₁ s hs hts hs1, by linarith [hS₂ s hs hts hs2], ?_⟩
      have := le_of_hasDeltaDerivAt_nonpos (f := fun u ↦ -(x u - P.β + P.α * (u - P.a)))
        (f' := fun u ↦ -(T.deltaDeriv x u - 0 + P.α * (1 - 0))) ht hs hts.le
        (fun u hu htu hus ↦ ⟨(((hx.1.1 u (P.mem_kappa_of_le_b hu
          (hus.le.trans (hsτ.trans hτb.le)))).hasDeltaDerivAt.sub (hasDeltaDerivAt_const T _ u)).add
          (((hasDeltaDerivAt_id T u).sub (hasDeltaDerivAt_const T _ u)).const_mul _)).neg,
          by linarith [hd u hu htu hus]⟩)
        (((hx.1.continuousOn s hs).sub continuousWithinAt_const).add
          (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))).neg
      linarith
    · intro t ht hat htτ hld hS
      have htk := P.mem_kappa_of_le_b ht (htτ.trans hτb.le)
      have h1 := nonneg_of_left (f := fun s ↦ T.deltaDeriv x s + P.α) ht hld hat
        ((continuousWithinAt_deltaDeriv hx.1 htk).add continuousWithinAt_const)
        (fun s hs h1 h2 ↦ by linarith [(hS s hs h1 h2).2.1])
      have h2 := nonneg_of_left (f := fun s ↦ x s - (P.β - P.α * (s - P.a))) ht hld hat
        ((hx.1.continuousOn t ht).sub (continuousWithinAt_const.sub (continuousWithinAt_const.mul
          (continuousWithinAt_id.sub continuousWithinAt_const))))
        (fun s hs h1 h2 ↦ by linarith [(hS s hs h1 h2).2.2])
      exact ⟨(hpos t hat.le htτ).trans_le (by linarith), by linarith, by linarith⟩
  -- the derivative at `τ`
  have hdτ : ∀ ν ≤ P.lambdaStar, -P.α + (1 + P.lambdaStar - ν) * (P.β / 2) * (τ - P.a) ≤
      T.deltaDeriv (P.sol ν) τ := by
    intro ν hν
    have hx := P.sol_isSolution ν
    set x := P.sol ν
    have hx1 : T.deltaDeriv x P.a = -P.α := by rw [← P.deltaDeriv_sol_rho_a ν, hr]
    set M := 1 + P.lambdaStar - ν with hM
    have := le_of_hasDeltaDerivAt_nonpos
      (f := fun u ↦ -P.α + M * (P.β / 2) * (u - P.a) - T.deltaDeriv x u)
      (f' := fun u ↦ 0 + M * (P.β / 2) * (1 - 0) - -((P.q u + ν) * x (T.σ u)))
      P.a_mem hτT haτ.le
      (fun u hu hau huτ ↦ by
        have hu2 := P.mem_kappa2_of_lt_b hu (huτ.trans hτb)
        refine ⟨((hasDeltaDerivAt_const T _ u).add (((hasDeltaDerivAt_id T u).sub
          (hasDeltaDerivAt_const T _ u)).const_mul _)).sub
          (P.hasDeltaDerivAt_deltaDeriv hx hu2), ?_⟩
        have hστ := T.sigma_le_of_lt hτT huτ
        have hk := key ν hν _ (T.sigma_mem hu) (hau.trans (T.le_sigma u)) hστ
        have hlin : P.β / 2 ≤ x (T.σ u) := by
          have : P.α * (T.σ u - P.a) ≤ P.α * (τ - P.a) :=
            mul_le_mul_of_nonneg_left (by linarith) hα.le
          linarith [hk.2.2]
        have hq := P.q_le hu (by rw [hr]; exact hau) (huτ.le.trans hτb.le)
        have hM0 : 0 ≤ M := by rw [hM]; linarith
        have : (P.q u + ν) * x (T.σ u) ≤ -M * x (T.σ u) := by
          rw [hM]; nlinarith [hk.1]
        nlinarith)
      ((continuousWithinAt_const.add (continuousWithinAt_const.mul
        (continuousWithinAt_id.sub continuousWithinAt_const))).sub
        (continuousWithinAt_deltaDeriv hx.1 (P.mem_kappa_of_le_b hτT hτb.le)))
    simp only [sub_self, mul_zero, add_zero, hx1] at this
    linarith
  refine ⟨τ, P.β / 2, ν₀, hτT, by positivity, min_le_left _ _, by rw [hr]; exact haτ.le, hτb,
    fun ν hν ↦ ?_, Or.inr (Or.inl ?_)⟩
  · have hν' : ν ≤ P.lambdaStar := hν.trans (min_le_left _ _)
    have hk := key ν hν' τ hτT haτ.le le_rfl
    have hd := hdτ ν hν'
    have hM : 2 * P.α / (P.β * (τ - P.a)) ≤ 1 + P.lambdaStar - ν := by
      linarith [hν.trans (min_le_right _ _)]
    have hpos : 0 < P.β * (τ - P.a) := mul_pos hβ (by linarith)
    have hd0 : 0 ≤ T.deltaDeriv (P.sol ν) τ := by
      rw [div_le_iff₀ hpos] at hM
      nlinarith
    refine ⟨hk.1.le, hd0, ?_, fun t ht hat htτ ↦ ?_⟩
    · have : P.β / 2 ≤ P.sol ν τ := by linarith [hk.2.2]
      linarith
    · have hkt := key ν hν' t ht hat.le htτ
      rintro (h0 | ⟨hls, hneg⟩)
      · exact hkt.1.ne' h0
      · have hρ := T.le_rho_of_lt P.a_mem hat
        have hkρ := key ν hν' _ (T.rho_mem ht) hρ ((T.rho_le t).trans htτ)
        simp only [Pi.one_apply, one_mul] at hneg
        nlinarith [mul_pos hkρ.1 hkt.1]
  · refine tendsto_atTop_mono' atBot ?_ (tendsto_atTop_add_const_left _ (-P.α)
      ((tendsto_atTop_add_const_left _ (1 + P.lambdaStar) tendsto_neg_atBot_atTop).atTop_mul_const
        (by have : 0 < τ - P.a := by linarith
            positivity : (0 : ℝ) < P.β / 2 * (τ - P.a))))
    filter_upwards [eventually_le_atBot P.lambdaStar] with ν hν
    have := hdτ ν hν
    nlinarith

theorem exists_start : ∃ t₂ c₀ ν₀, P.IsStart t₂ c₀ ν₀ := by
  have hab := P.a_lt_b
  have hσr := P.sigma_rho_a
  set X₀ := P.β - P.α * T.μ (T.ρ P.a) with hX₀
  have hxa : ∀ ν, P.sol ν P.a = X₀ := P.sol_a
  have hda : ∀ ν, T.deltaDeriv (P.sol ν) P.a = -P.α - T.μ (T.ρ P.a) * ((P.q (T.ρ P.a) + ν) * X₀) :=
    P.deltaDeriv_sol_a
  have hσab : T.σ P.a ≤ P.b := T.sigma_le_of_lt P.b_mem_T hab
  have hvac : ∀ ν, ∀ t ∈ T, P.a < t → t ≤ P.a → ¬HasGenZeroAt T 1 (P.sol ν) t :=
    fun _ _ _ h1 h2 ↦ absurd h1 (not_lt.mpr h2)
  have hbetween : T.σ P.a < P.b → ∃ s₀ ∈ T, P.a < s₀ ∧ s₀ < P.b :=
    exists_between_of_sigma_lt P.a_mem P.b_mem_T
  by_cases hdeg : P.β = P.α * T.μ (T.ρ P.a)
  · -- degenerate case: `x(a) = 0`, `x^Δ(a) = 1`
    have hα : P.α = -1 := P.norm_a.2 hdeg
    have hX : X₀ = 0 := by rw [hX₀, hdeg]; ring
    refine ⟨P.a, 1, P.lambdaStar, P.a_mem, one_pos, le_rfl, P.rho_a_le_a, hab, fun ν _ ↦ ?_, ?_⟩
    · rw [hxa, hda, hX, hα]
      exact ⟨le_rfl, by norm_num, by norm_num, hvac ν⟩
    · rcases hσab.lt_or_eq with h | h
      · exact Or.inl (hbetween h)
      · exact Or.inr (Or.inr ⟨hdeg, rfl, h⟩)
  have hXpos : 0 < X₀ := P.norm_a.1 hdeg
  rcases (T.mu_nonneg (T.ρ P.a)).lt_or_eq with hμ | hμ
  · -- `ρ(a) < a`: `x(a) = X₀ > 0` and `x^Δ(a) → ∞`
    set μ := T.μ (T.ρ P.a)
    set C := -P.α - μ * P.q (T.ρ P.a) * X₀
    have hda' : ∀ ν, T.deltaDeriv (P.sol ν) P.a = C - μ * X₀ * ν := fun ν ↦ by rw [hda]; ring
    have hμX : 0 < μ * X₀ := mul_pos hμ hXpos
    refine ⟨P.a, X₀, min P.lambdaStar (C / (μ * X₀)), P.a_mem, hXpos, min_le_left _ _,
      P.rho_a_le_a, hab, fun ν hν ↦ ?_, Or.inr (Or.inl ?_)⟩
    · have hν' : ν * (μ * X₀) ≤ C := by
        have := hν.trans (min_le_right _ _)
        rwa [le_div_iff₀ hμX] at this
      have hd0 : 0 ≤ T.deltaDeriv (P.sol ν) P.a := by rw [hda']; linarith
      rw [hxa]
      exact ⟨hXpos.le, hd0, by linarith, hvac ν⟩
    · simp only [hda']
      exact tendsto_atTop_add_const_left _ C
        (by simpa [mul_comm] using tendsto_neg_atBot_atTop.atTop_mul_const hμX)
  · -- `ρ(a) = a`, `a` right-dense, `x(a) = β > 0`
    have hσρ : T.σ (T.ρ P.a) = T.ρ P.a := (T.mu_eq_zero_iff _).mp hμ.symm
    have hr : T.ρ P.a = P.a := by rw [← hσρ, hσr]
    have hσa : T.σ P.a = P.a := by rw [← hr, hσρ]
    have hβ : 0 < P.β := by rw [hX₀, ← hμ, mul_zero, sub_zero] at hXpos; exact hXpos
    rcases le_or_gt P.α 0 with hα | hα
    · refine ⟨P.a, P.β, P.lambdaStar, P.a_mem, hβ, le_rfl, P.rho_a_le_a, hab, fun ν _ ↦ ?_,
        Or.inl (hbetween (by rw [hσa]; exact hab))⟩
      have h1 : P.sol ν P.a = P.β := by rw [hxa, hX₀, ← hμ, mul_zero, sub_zero]
      have h2 : T.deltaDeriv (P.sol ν) P.a = -P.α := by rw [hda, ← hμ, zero_mul, sub_zero]
      rw [h1, h2]
      exact ⟨hβ.le, by linarith, by linarith, hvac ν⟩
    · exact P.exists_start_dense hr hσa hβ hα

/-- From a start point, `x(·, ν)` has no generalized zeros in `(a, b)` for `ν ≤ ν₀`. -/
theorem genZeros_eq_empty_of_start {t₂ c₀ ν₀ : ℝ} (hS : P.IsStart t₂ c₀ ν₀) {ν : ℝ}
    (hν : ν ≤ ν₀) : P.genZeros (P.sol ν) = ∅ := by
  obtain ⟨ht₂, -, hν₀, hrt₂, ht₂b, hS', -⟩ := hS
  obtain ⟨h0, h1, -, hno⟩ := hS' ν hν
  have hν' := hν.trans hν₀
  have hiv := P.lemma_4_99_iv hν' (P.sol_isSolution ν) (P.sol_ne_zero ν) ht₂ hrt₂ ht₂b.le
    (mul_nonneg h0 h1)
  ext t
  simp only [genZeros, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨ht, hz⟩
  have hgz : P.a < t ∧ t ≤ P.b ∧ HasGenZeroAt T 1 (P.sol ν) t := by
    rcases hz with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨h1, h2.le, Or.inl h3⟩
    · exact ⟨h1, h2, Or.inr ⟨h3, by simpa using h4⟩⟩
  obtain ⟨hat, htb, hg⟩ := hgz
  rcases le_or_gt t t₂ with h | h
  · exact hno t ht hat h hg
  · exact hiv t ht h htb hg

/-- **Theorem 4.100.** `n(λ) = 0` for all sufficiently negative `λ`. -/
theorem zeroCount_atBot : ∀ᶠ lam in atBot, P.zeroCount lam = 0 := by
  obtain ⟨t₂, c₀, ν₀, hS⟩ := P.exists_start
  filter_upwards [eventually_le_atBot ν₀] with ν hν
  rw [zeroCount, P.genZeros_eq_empty_of_start hS hν, Set.encard_empty]

/-- **Lemma 4.99 (vi).** If `λ ≤ λ*` and `n(λ) = 0`, then `n(ν) = 0` for all sufficiently
negative `ν`. (By Theorem 4.100 the hypotheses are not needed.) -/
theorem lemma_4_99_vi {lam : ℝ} (_hlam : lam ≤ P.lambdaStar) (_h : P.zeroCount lam = 0) :
    ∀ᶠ ν in atBot, P.zeroCount ν = 0 :=
  P.zeroCount_atBot

theorem tendsto_lin {C : ℝ} (hC : 0 < C) :
    Tendsto (fun ν ↦ (1 + P.lambdaStar - ν) * C) atBot atTop := by
  have h := (tendsto_atTop_add_const_left _ (1 + P.lambdaStar)
    tendsto_neg_atBot_atTop).atTop_mul_const
    hC
  simpa [sub_eq_add_neg] using h

/-- `x^Δ(b, ν) → ∞` as `ν → -∞`, with a linear lower bound. -/
theorem deltaDeriv_b_ge {t₂ c₀ ν₀ : ℝ} (hS : P.IsStart t₂ c₀ ν₀) :
    ∃ C > 0, ∀ ν ≤ ν₀, (1 + P.lambdaStar - ν) * C ≤ T.deltaDeriv (P.sol ν) P.b := by
  obtain ⟨ht₂, hc₀, hν₀, hrt₂, ht₂b, hS', -⟩ := hS
  set h := P.b - t₂ with hh
  have hh0 : 0 < h := by rw [hh]; linarith
  set m := min h (1 / 2 * (h * h)) with hm
  have hm0 : 0 < m := lt_min hh0 (by positivity)
  refine ⟨c₀ * m, mul_pos hc₀ hm0, fun ν hν ↦ ?_⟩
  obtain ⟨h0, h1, hc, -⟩ := hS' ν hν
  have hν' := hν.trans hν₀
  have hg := P.deltaDeriv_ge_growth hν' (P.sol_isSolution ν) (P.sol_ne_zero ν) ht₂ hrt₂ h0 h1
    P.b_mem_T ht₂b.le le_rfl
  have hM : 0 ≤ 1 + P.lambdaStar - ν := by linarith
  have e : c₀ * m ≤ P.sol ν t₂ * h + T.deltaDeriv (P.sol ν) t₂ * (1 / 2 * (h * h)) := by
    have := mul_le_mul_of_nonneg_left (min_le_left h (1 / 2 * (h * h))) h0
    have := mul_le_mul_of_nonneg_left (min_le_right h (1 / 2 * (h * h))) h1
    nlinarith
  rw [← hh] at hg
  nlinarith [mul_le_mul_of_nonneg_left e hM]

/-- **Theorem 4.100.** `A(λ) → ∞` as `λ → -∞`, unless `β = αμ(ρ(a))`, `δ = 0` and
`σ(a) = b`; in that case `A(λ) = μ(a) > 0` for all `λ` (`charFun_eq_mu`). -/
theorem charFun_atBot (hP : ¬(P.β = P.α * T.μ (T.ρ P.a) ∧ P.δ = 0 ∧ T.σ P.a = P.b)) :
    Tendsto P.charFun atBot atTop := by
  obtain ⟨t₂, c₀, ν₀, hS⟩ := P.exists_start
  obtain ⟨C, hC, hCb⟩ := P.deltaDeriv_b_ge hS
  obtain ⟨ht₂, hc₀, hν₀, hrt₂, ht₂b, hS', halt⟩ := hS
  have hnn : ∀ ν ≤ ν₀, ∀ t ∈ T, t₂ ≤ t → t ≤ P.b →
      0 ≤ P.sol ν t ∧ 0 ≤ T.deltaDeriv (P.sol ν) t := fun ν hν ↦
    P.nonneg_of_start (hν.trans hν₀) (P.sol_isSolution ν) (P.sol_ne_zero ν) ht₂ hrt₂
      (hS' ν hν).1 (hS' ν hν).2.1
  by_cases hδ : P.δ = 0
  · have hγ : P.γ = 1 := P.norm_b.2 hδ
    have hA : ∀ ν, P.charFun ν = P.sol ν P.b := fun ν ↦ by
      simp [charFun, Rb, hγ, hδ]
    rw [show P.charFun = fun ν ↦ P.sol ν P.b from funext hA]
    rcases halt with ⟨s₀, hs₀, h2s, hsb⟩ | htend | ⟨hdeg, hta, hσ⟩
    · -- an interior point `s₀`
      set h := s₀ - t₂ with hh
      have hh0 : 0 < h := by rw [hh]; linarith
      set m := min h (1 / 2 * (h * h))
      have hm0 : 0 < m := lt_min hh0 (by positivity)
      refine tendsto_atTop_mono' atBot ?_ (P.tendsto_lin (C := c₀ * m * (P.b - s₀))
        (by have : 0 < P.b - s₀ := by linarith
            positivity))
      filter_upwards [eventually_le_atBot ν₀] with ν hν
      have hν' := hν.trans hν₀
      obtain ⟨h0, h1, hc, -⟩ := hS' ν hν
      have hx := P.sol_isSolution ν
      have hne := P.sol_ne_zero ν
      have hg := P.deltaDeriv_ge_growth hν' hx hne ht₂ hrt₂ h0 h1 hs₀ h2s.le hsb.le
      obtain ⟨hs0, hs1⟩ := hnn ν hν s₀ hs₀ h2s.le hsb.le
      have htan := P.ge_tangent hν' hx hne hs₀ (hrt₂.trans h2s.le) hs0 hs1 P.b_mem_T hsb.le
        le_rfl
      have hM : 0 ≤ 1 + P.lambdaStar - ν := by linarith
      have e : c₀ * m ≤ P.sol ν t₂ * h + T.deltaDeriv (P.sol ν) t₂ * (1 / 2 * (h * h)) := by
        have := mul_le_mul_of_nonneg_left (min_le_left h (1 / 2 * (h * h))) h0
        have := mul_le_mul_of_nonneg_left (min_le_right h (1 / 2 * (h * h))) h1
        nlinarith
      have e2 : (1 + P.lambdaStar - ν) * (c₀ * m) ≤ T.deltaDeriv (P.sol ν) s₀ := by
        nlinarith [mul_le_mul_of_nonneg_left e hM]
      have : 0 < P.b - s₀ := by linarith
      nlinarith [mul_le_mul_of_nonneg_right e2 this.le]
    · -- `x^Δ(t₂) → ∞`
      refine tendsto_atTop_mono' atBot ?_ (htend.atTop_mul_const (by linarith : 0 < P.b - t₂))
      filter_upwards [eventually_le_atBot ν₀] with ν hν
      have hν' := hν.trans hν₀
      obtain ⟨h0, h1, -, -⟩ := hS' ν hν
      have := P.ge_tangent hν' (P.sol_isSolution ν) (P.sol_ne_zero ν) ht₂ hrt₂ h0 h1 P.b_mem_T
        ht₂b.le le_rfl
      linarith
    · exact absurd ⟨hdeg, hδ, hσ⟩ hP
  · have hδ0 : 0 < P.δ := P.norm_b.1 hδ
    set K := (2 * |P.γ| + 1) / P.δ with hK
    have hK0 : 0 < K := by positivity
    -- eventually `x^Δ(b) ≥ K x(b)`
    have hratio : ∀ᶠ ν in atBot, K * P.sol ν P.b ≤ T.deltaDeriv (P.sol ν) P.b := by
      rcases T.isLeftScattered_or_isLeftDense_or_isLeast P.b_mem_T with hls | hld | hleast
      · have hρT := T.rho_mem P.b_mem_T
        have hρb := hls.rho_lt
        have h2ρ : t₂ ≤ T.ρ P.b := T.le_rho_of_lt ht₂ ht₂b
        have hρ2 := P.mem_kappa2_of_lt_b hρT hρb
        have hμ : 0 < T.μ (T.ρ P.b) := (T.isRightScattered_rho_of_isLeftScattered hls).mu_pos
        filter_upwards [eventually_le_atBot (min ν₀ (1 + P.lambdaStar - K / T.μ (T.ρ P.b)))]
          with ν hν
        have hν1 := hν.trans (min_le_left _ _)
        have hν2 := hν.trans (min_le_right _ _)
        have hν' := hν1.trans hν₀
        have h := P.deltaDeriv_sigma (P.sol_isSolution ν) hρ2
        rw [T.sigma_rho_of_isLeftScattered hls] at h
        obtain ⟨hρ0, hρ1⟩ := hnn ν hν1 _ hρT h2ρ hρb.le
        obtain ⟨hb0, -⟩ := hnn ν hν1 _ P.b_mem_T ht₂b.le le_rfl
        have hq := P.q_le hρT (P.rho_a_le_a.trans (T.le_rho_of_lt P.a_mem P.a_lt_b)) hρb.le
        have hKμ : K ≤ T.μ (T.ρ P.b) * (1 + P.lambdaStar - ν) := by
          have : K / T.μ (T.ρ P.b) ≤ 1 + P.lambdaStar - ν := by linarith
          rw [div_le_iff₀ hμ] at this
          linarith
        rw [h]
        have : K * P.sol ν P.b ≤ T.μ (T.ρ P.b) * (1 + P.lambdaStar - ν) * P.sol ν P.b :=
          mul_le_mul_of_nonneg_right hKμ hb0
        have : T.μ (T.ρ P.b) * (1 + P.lambdaStar - ν) * P.sol ν P.b ≤
            -(T.μ (T.ρ P.b) * ((P.q (T.ρ P.b) + ν) * P.sol ν P.b)) := by
          have : 1 + P.lambdaStar - ν ≤ -(P.q (T.ρ P.b) + ν) := by linarith
          have := mul_le_mul_of_nonneg_right this hb0
          nlinarith [hμ.le]
        linarith
      · obtain ⟨s, hsT, hs1, hs2⟩ := (T.isLeftDense_iff P.b_mem_T).mp hld
          (min (P.b - t₂) (1 / (2 * K))) (lt_min (by linarith) (by positivity))
        have h2s : t₂ < s := by linarith [min_le_left (P.b - t₂) (1 / (2 * K))]
        set h := P.b - s with hh
        have hh0 : 0 < h := by rw [hh]; linarith
        have hhK : h ≤ 1 / (2 * K) := by linarith [min_le_right (P.b - t₂) (1 / (2 * K))]
        filter_upwards [eventually_le_atBot (min ν₀ (1 + P.lambdaStar - 2 * K / h))] with ν hν
        have hν1 := hν.trans (min_le_left _ _)
        have hν2 := hν.trans (min_le_right _ _)
        have hν' := hν1.trans hν₀
        obtain ⟨h0, h1, -, -⟩ := hS' ν hν1
        obtain ⟨hr1, hr2⟩ := P.ratio_bounds hν' (P.sol_isSolution ν) (P.sol_ne_zero ν) ht₂ hrt₂
          h0 h1 hsT h2s.le hs2.le
        obtain ⟨hs0, hs1'⟩ := hnn ν hν1 s hsT h2s.le hs2.le
        rw [← hh] at hr1 hr2
        have hM : 2 * K ≤ (1 + P.lambdaStar - ν) * h := by
          have : 2 * K / h ≤ 1 + P.lambdaStar - ν := by linarith
          rw [div_le_iff₀ hh0] at this
          linarith
        have hKh : 2 * K * h ≤ 1 := by
          rw [le_div_iff₀ (by positivity)] at hhK; linarith
        set D := T.deltaDeriv (P.sol ν) P.b
        have hD0 : 0 ≤ D := (hnn ν hν1 _ P.b_mem_T ht₂b.le le_rfl).2
        -- `2K x(s) ≤ D` and `2K h D ≤ D`
        have e1 : 2 * K * P.sol ν s ≤ D := by
          have : 2 * K * P.sol ν s ≤ (1 + P.lambdaStar - ν) * h * P.sol ν s :=
            mul_le_mul_of_nonneg_right hM hs0
          nlinarith
        have e2 : 2 * K * (h * D) ≤ D := by nlinarith
        nlinarith
      · exact absurd (hleast.2 ht₂) (not_le.mpr ht₂b)
    refine tendsto_atTop_mono' atBot ?_ (P.tendsto_lin (C := P.δ / 2 * C) (by positivity))
    filter_upwards [hratio, eventually_le_atBot ν₀] with ν hr hν
    have hb := hCb ν hν
    obtain ⟨hb0, hb1⟩ := hnn ν hν _ P.b_mem_T ht₂b.le le_rfl
    simp only [charFun, Rb]
    have e1 : P.γ * P.sol ν P.b ≥ -|P.γ| * P.sol ν P.b := by
      nlinarith [neg_abs_le P.γ]
    have e2 : (2 * |P.γ| + 1) * P.sol ν P.b ≤ P.δ * T.deltaDeriv (P.sol ν) P.b := by
      have := mul_le_mul_of_nonneg_left hr hδ0.le
      rw [hK, ← mul_assoc, mul_div_cancel₀ _ hδ0.ne'] at this
      exact this
    have e3 : |P.γ| * P.sol ν P.b ≤ P.δ / 2 * T.deltaDeriv (P.sol ν) P.b := by
      nlinarith [abs_nonneg P.γ]
    have e4 : P.δ / 2 * ((1 + P.lambdaStar - ν) * C) ≤ P.δ / 2 * T.deltaDeriv (P.sol ν) P.b :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    nlinarith

/-- In the exceptional case of Theorem 4.100, `A(λ) = μ(a) > 0`. -/
theorem charFun_eq_mu (hP : P.β = P.α * T.μ (T.ρ P.a) ∧ P.δ = 0 ∧ T.σ P.a = P.b) (lam : ℝ) :
    P.charFun lam = T.μ P.a ∧ 0 < T.μ P.a := by
  obtain ⟨hdeg, hδ, hσ⟩ := hP
  have hγ : P.γ = 1 := P.norm_b.2 hδ
  have hα : P.α = -1 := P.norm_a.2 hdeg
  have hak : P.a ∈ T.kappa := P.mem_kappa_of_le_b P.a_mem P.a_lt_b.le
  have h := sol_sigma (P.sol_isSolution lam).1 hak
  rw [hσ, P.sol_a, P.deltaDeriv_sol_a, hdeg, hα] at h
  refine ⟨?_, by rw [T.mu_pos_iff, hσ]; exact P.a_lt_b⟩
  simp only [charFun, Rb, hγ, hδ, h]
  ring

/-- `A(λ) > 0` for all sufficiently negative `λ`; in particular the eigenvalues of (4.51) are
bounded below. -/
theorem charFun_pos_atBot : ∀ᶠ lam in atBot, 0 < P.charFun lam := by
  by_cases hP : P.β = P.α * T.μ (T.ρ P.a) ∧ P.δ = 0 ∧ T.σ P.a = P.b
  · exact Eventually.of_forall fun lam ↦ by
      rw [(P.charFun_eq_mu hP lam).1]; exact (P.charFun_eq_mu hP lam).2
  · exact (P.charFun_atBot hP).eventually_gt_atTop 0

/-! ### Lemma 4.97

We prove, by induction along `[a, b]`, that for every `s` and all `ν` near `λ`, `x(·, ν)` has at
most as many generalized zeros in `(a, s]` (a zero at `s` included) as `x(·, λ)`, and one fewer
if `x(s, λ) = 0` and `x(·, ν)` has not yet crossed zero at `s`. -/

/-- The generalized zeros `t` of `y` with `a < t ≤ s`; a zero at `s` is included. -/
def genZerosLe (y : ℝ → ℝ) (s : ℝ) : Set ℝ :=
  {t | t ∈ T ∧ P.a < t ∧ t ≤ s ∧ (y t = 0 ∨ (T.IsLeftScattered t ∧ y (T.ρ t) * y t < 0))}

/-- The generalized zeros of `y` in `(s, s']`. -/
def genZerosIoc (y : ℝ → ℝ) (s s' : ℝ) : Set ℝ :=
  {t | t ∈ P.genZerosLe y s' ∧ s < t}

theorem encard_genZerosLe {y : ℝ → ℝ} {s s' : ℝ} (h : s ≤ s') :
    (P.genZerosLe y s').encard =
      (P.genZerosLe y s).encard + (P.genZerosIoc y s s').encard := by
  have e : P.genZerosLe y s' = P.genZerosLe y s ∪ P.genZerosIoc y s s' := by
    ext t
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases le_or_gt t s with hts | hts
      · exact Or.inl ⟨h1, h2, hts, h4⟩
      · exact Or.inr ⟨⟨h1, h2, h3, h4⟩, hts⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, -⟩)
      · exact ⟨h1, h2, h3.trans h, h4⟩
      · exact h1
  rw [e, encard_union_eq]
  rw [Set.disjoint_left]
  rintro t ⟨-, -, hts, -⟩ ⟨-, hst⟩
  exact absurd hts (not_le.mpr hst)

theorem mul_pos_of_abs_sub_lt {u v : ℝ} (h : |u - v| < |v|) : 0 < u * v := by
  rw [abs_sub_lt_iff] at h
  rcases lt_trichotomy v 0 with hv | hv | hv
  · rw [abs_of_neg hv] at h; nlinarith
  · rw [hv, abs_zero] at h; linarith [h.1, h.2]
  · rw [abs_of_pos hv] at h; nlinarith

/-- If `y^Δ d > 0` on `[u, w)`, then `y(u) d < y(w) d`. -/
theorem mul_lt_of_deriv {y : ℝ → ℝ} (hy : IsInD T 1 y) {d u w : ℝ} (hu : u ∈ T) (hw : w ∈ T)
    (huw : u < w) (hwb : w ≤ P.b)
    (hd : ∀ s ∈ T, u ≤ s → s < w → 0 < T.deltaDeriv y s * d) : y u * d < y w * d := by
  have := lt_of_hasDeltaDerivAt_pos (f := fun s ↦ d * y s)
    (f' := fun s ↦ d * T.deltaDeriv y s) hu hw huw
    (fun s hs h1 h2 ↦ ⟨
      ((hy.1 s (P.mem_kappa_of_le_b hs (h2.le.trans hwb))).hasDeltaDerivAt).const_mul d,
      by rw [mul_comm]; exact hd s hs h1 h2⟩)
    (continuousWithinAt_const.mul (hy.continuousOn w hw))
  simpa only [mul_comm d] using this

/-- A generalized zero `t` of `y` in `(u, w]`, where `y^Δ d > 0` on `[u, w)`, has `y(t) d ≥ 0` and
`y(s) d < 0` for `s ∈ [u, t)`. -/
theorem genZero_window {y : ℝ → ℝ} (hy : IsInD T 1 y) {d u w t : ℝ} (hu : u ∈ T)
    (hwb : w ≤ P.b) (hd : ∀ s ∈ T, u ≤ s → s < w → 0 < T.deltaDeriv y s * d) (ht : t ∈ T)
    (hut : u < t) (htw : t ≤ w) (hz : y t = 0 ∨ (T.IsLeftScattered t ∧ y (T.ρ t) * y t < 0)) :
    0 ≤ y t * d ∧ ∀ s ∈ T, u ≤ s → s < t → y s * d < 0 := by
  have hlt : ∀ s ∈ T, u ≤ s → s < t → y s * d < y t * d := fun s hs hus hst ↦
    P.mul_lt_of_deriv hy hs ht hst (htw.trans hwb)
      fun r hr h1 h2 ↦ hd r hr (hus.trans h1) (h2.trans_le htw)
  rcases hz with h0 | ⟨hls, hneg⟩
  · refine ⟨by simp [h0], fun s hs hus hst ↦ ?_⟩
    have := hlt s hs hus hst
    simpa [h0] using this
  · have hd0 : d ≠ 0 := by
      rintro rfl
      have := hd u hu le_rfl (hut.trans_le htw)
      simp at this
    have hρ : T.ρ t < t := hls.rho_lt
    have hρT : T.ρ t ∈ T := T.rho_mem ht
    have huρ : u ≤ T.ρ t := T.le_rho_of_lt hu hut
    have h1 := hlt _ hρT huρ hρ
    have hprod : (y (T.ρ t) * d) * (y t * d) < 0 := by
      have e : (y (T.ρ t) * d) * (y t * d) = (y (T.ρ t) * y t) * d ^ 2 := by ring
      rw [e]
      exact mul_neg_of_neg_of_pos hneg (by positivity)
    have hρneg : y (T.ρ t) * d < 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg hc (hc.trans h1.le)]
    refine ⟨by nlinarith, fun s hs hus hst ↦ ?_⟩
    rcases (T.le_rho_of_lt hs hst).lt_or_eq with h | h
    · have := P.mul_lt_of_deriv hy hs hρT h (hρ.le.trans (htw.trans hwb))
        fun r hr h1 h2 ↦ hd r hr (hus.trans h1) ((h2.trans hρ).trans_le htw)
      linarith
    · rw [h]; exact hρneg

theorem genZerosIoc_encard_le_one {y : ℝ → ℝ} (hy : IsInD T 1 y) {d u w : ℝ} (hu : u ∈ T)
    (hwb : w ≤ P.b) (hd : ∀ s ∈ T, u ≤ s → s < w → 0 < T.deltaDeriv y s * d) :
    (P.genZerosIoc y u w).encard ≤ 1 := by
  rw [encard_le_one_iff]
  rintro t₁ t₂ ⟨⟨ht₁, -, ht₁w, hz₁⟩, hu₁⟩ ⟨⟨ht₂, -, ht₂w, hz₂⟩, hu₂⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have a1 := (P.genZero_window hy hu hwb hd ht₁ hu₁ ht₁w hz₁).1
    have a2 := (P.genZero_window hy hu hwb hd ht₂ hu₂ ht₂w hz₂).2 t₁ ht₁ hu₁.le h
    linarith
  · have a1 := (P.genZero_window hy hu hwb hd ht₂ hu₂ ht₂w hz₂).1
    have a2 := (P.genZero_window hy hu hwb hd ht₁ hu₁ ht₁w hz₁).2 t₂ ht₂ hu₂.le h
    linarith

theorem genZerosIoc_encard_eq_zero_of_nonneg {y : ℝ → ℝ} (hy : IsInD T 1 y) {d u w : ℝ}
    (hu : u ∈ T) (hwb : w ≤ P.b) (hd : ∀ s ∈ T, u ≤ s → s < w → 0 < T.deltaDeriv y s * d)
    (h0 : 0 ≤ y u * d) : (P.genZerosIoc y u w).encard = 0 := by
  rw [encard_eq_zero, eq_empty_iff_forall_notMem]
  rintro t ⟨⟨ht, -, htw, hz⟩, hut⟩
  have := (P.genZero_window hy hu hwb hd ht hut htw hz).2 u hu le_rfl hut
  linarith

theorem genZerosIoc_encard_eq_zero_of_neg {y : ℝ → ℝ} (hy : IsInD T 1 y) {d u w : ℝ}
    (hu : u ∈ T) (hw : w ∈ T) (hwb : w ≤ P.b)
    (hd : ∀ s ∈ T, u ≤ s → s < w → 0 < T.deltaDeriv y s * d)
    (h0 : y w * d < 0) : (P.genZerosIoc y u w).encard = 0 := by
  rw [encard_eq_zero, eq_empty_iff_forall_notMem]
  rintro t ⟨⟨ht, -, htw, hz⟩, hut⟩
  have h1 := (P.genZero_window hy hu hwb hd ht hut htw hz).1
  rcases htw.lt_or_eq with h | h
  · have := P.mul_lt_of_deriv hy ht hw h hwb fun s hs h1 h2 ↦ hd s hs (hut.le.trans h1) h2
    linarith
  · rw [h] at h1; linarith

theorem genZerosIoc_encard_eq_zero_of_sign {y : ℝ → ℝ} {c u w : ℝ} (hu : u ∈ T)
    (h : ∀ r ∈ T, u ≤ r → r ≤ w → 0 < y r * c) : (P.genZerosIoc y u w).encard = 0 := by
  rw [encard_eq_zero, eq_empty_iff_forall_notMem]
  rintro t ⟨⟨ht, -, htw, hz⟩, hut⟩
  have h1 := h t ht hut.le htw
  rcases hz with h0 | ⟨-, hneg⟩
  · rw [h0, zero_mul] at h1; exact lt_irrefl _ h1
  · have h2 := h _ (T.rho_mem ht) (T.le_rho_of_lt hu hut) ((T.rho_le t).trans htw)
    nlinarith [mul_pos h1 h2, sq_nonneg c]

theorem genZerosIoc_sigma_encard_le_one {y : ℝ → ℝ} {s : ℝ} :
    (P.genZerosIoc y s (T.σ s)).encard ≤ 1 := by
  rw [encard_le_one_iff]
  have key : ∀ t ∈ P.genZerosIoc y s (T.σ s), t = T.σ s := by
    rintro t ⟨⟨ht, -, htσ, -⟩, hst⟩
    exact le_antisymm htσ (T.sigma_le_of_lt ht hst)
  intro t₁ t₂ h₁ h₂
  rw [key t₁ h₁, key t₂ h₂]

theorem one_le_genZerosIoc_sigma {y : ℝ → ℝ} {s : ℝ} (has : P.a ≤ s)
    (hrs : T.IsRightScattered s) (h : y (T.σ s) = 0 ∨ y s * y (T.σ s) < 0) :
    1 ≤ (P.genZerosIoc y s (T.σ s)).encard := by
  rw [one_le_encard_iff_nonempty]
  refine ⟨T.σ s, ⟨T.sigma_mem hrs.mem, has.trans_lt hrs.lt_sigma, le_rfl, ?_⟩, hrs.lt_sigma⟩
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr ⟨T.isLeftScattered_sigma_of_isRightScattered hrs, ?_⟩
    rwa [T.rho_sigma_of_isRightScattered hrs]

theorem genZerosIoc_sigma_encard_eq_zero {y : ℝ → ℝ} {s : ℝ} (hrs : T.IsRightScattered s)
    (h1 : y (T.σ s) ≠ 0) (h2 : 0 ≤ y s * y (T.σ s)) :
    (P.genZerosIoc y s (T.σ s)).encard = 0 := by
  rw [encard_eq_zero, eq_empty_iff_forall_notMem]
  rintro t ⟨⟨ht, -, htσ, hz⟩, hst⟩
  have e : t = T.σ s := le_antisymm htσ (T.sigma_le_of_lt ht hst)
  subst e
  rcases hz with h0 | ⟨-, hneg⟩
  · exact h1 h0
  · rw [T.rho_sigma_of_isRightScattered hrs] at hneg
    linarith

/-- Uniform convergence of `x(·, ν)` and `x^Δ(·, ν)` on `[ρ(a), b]` as `ν → λ`. -/
theorem sol_unif (lam : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ν in 𝓝 lam, ∀ t ∈ T, T.ρ P.a ≤ t →
    t ≤ P.b → |P.sol ν t - P.sol lam t| < ε ∧
      |T.deltaDeriv (P.sol ν) t - T.deltaDeriv (P.sol lam) t| < ε := by
  obtain ⟨C, δ, hδ, hC⟩ := P.sol_lipschitz lam
  have hK : 0 < ε / (|C| + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds lam (lt_min hδ hK)] with ν hν t ht h1 h2
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hν
  obtain ⟨e1, e2⟩ := hC ν hν.1.le t ht h1 h2
  have h3 : C * |ν - lam| < ε := by
    have h4 : (|C| + 1) * |ν - lam| < ε := by
      have := mul_lt_mul_of_pos_left hν.2 (by positivity : (0 : ℝ) < |C| + 1)
      rwa [mul_div_cancel₀ _ (by positivity : (|C| + 1) ≠ 0)] at this
    nlinarith [le_abs_self C, abs_nonneg (ν - lam)]
  exact ⟨e1.trans_lt h3, e2.trans_lt h3⟩

theorem eventually_sol_mul_pos (lam : ℝ) {t : ℝ} (ht : t ∈ T) (h1 : T.ρ P.a ≤ t) (h2 : t ≤ P.b)
    (h0 : P.sol lam t ≠ 0) : ∀ᶠ ν in 𝓝 lam, 0 < P.sol ν t * P.sol lam t := by
  filter_upwards [P.sol_unif lam (abs_pos.2 h0)] with ν hν
  exact mul_pos_of_abs_sub_lt (hν t ht h1 h2).1

/-- A window around `t` on which `f` and all `g ν` with `ν` near `λ` have the sign of `f(t)`. -/
theorem exists_sign_window {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {l : Filter ℝ} {t : ℝ}
    (hf : ContinuousWithinAt f (T : Set ℝ) t) (h0 : f t ≠ 0)
    (hg : ∀ ε > 0, ∀ᶠ ν in l, ∀ r ∈ T, T.ρ P.a ≤ r → r ≤ P.b → |g ν r - f r| < ε) :
    ∃ δ > 0, (∀ r ∈ T, |r - t| < δ → 0 < f r * f t) ∧
      ∀ᶠ ν in l, ∀ r ∈ T, T.ρ P.a ≤ r → r ≤ P.b → |r - t| < δ → 0 < g ν r * f t := by
  have hc : 0 < |f t| / 2 := half_pos (abs_pos.2 h0)
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousWithinAt_iff.mp hf (|f t| / 2) hc
  have e1 : ∀ r ∈ T, |r - t| < δ → |f r - f t| < |f t| / 2 := fun r hr hrt ↦ by
    have := hfδ hr (by rwa [Real.dist_eq]); rwa [Real.dist_eq] at this
  refine ⟨δ, hδ, fun r hr hrt ↦ mul_pos_of_abs_sub_lt (by linarith [e1 r hr hrt]), ?_⟩
  filter_upwards [hg _ hc] with ν hν r hr h1 h2 hrt
  have e2 := hν r hr h1 h2
  refine mul_pos_of_abs_sub_lt ?_
  calc |g ν r - f t| ≤ |g ν r - f r| + |f r - f t| := abs_sub_le _ _ _
    _ < |f t| := by linarith [e1 r hr hrt]

theorem abs_sub_lt_of_mem {r t δ s : ℝ} (h1 : s ≤ r) (h2 : r ≤ t) (h3 : t - δ < s) :
    |r - t| < δ := by
  rw [abs_sub_lt_iff]; constructor <;> linarith

theorem abs_sub_lt_of_mem' {r t δ s : ℝ} (h1 : t ≤ r) (h2 : r ≤ s) (h3 : s < t + δ) :
    |r - t| < δ := by
  rw [abs_sub_lt_iff]; constructor <;> linarith

/-- The invariant in the proof of Lemma 4.97. -/
theorem genZerosLe_le (lam : ℝ) : ∀ s ∈ T, P.a ≤ s → s ≤ P.b →
    (P.genZerosLe (P.sol lam) s).encard ≠ ⊤ ∧
    ∀ᶠ ν in 𝓝 lam, (P.genZerosLe (P.sol ν) s).encard ≤ (P.genZerosLe (P.sol lam) s).encard ∧
      (P.sol lam s = 0 → P.sol ν s * T.deltaDeriv (P.sol lam) s < 0 →
        (P.genZerosLe (P.sol ν) s).encard + 1 ≤ (P.genZerosLe (P.sol lam) s).encard) := by
  have hx := P.sol_isSolution lam
  have hne := P.sol_ne_zero lam
  have hxν : ∀ ν, IsInD T 1 (P.sol ν) := fun ν ↦ (P.sol_isSolution ν).1
  have hfin1 : ∀ {m n : ℕ∞}, m ≠ ⊤ → n ≤ 1 → m + n ≠ ⊤ := fun hm hn ↦
    ne_top_of_le_ne_top (WithTop.add_ne_top.2 ⟨hm, WithTop.one_ne_top⟩) (add_le_add le_rfl hn)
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
  refine T.induction_Icc P.a_mem ?_ ?_ ?_ ?_
  · -- `s = a`
    have e : ∀ y, P.genZerosLe y P.a = ∅ := fun y ↦
      eq_empty_iff_forall_notMem.2 fun t ⟨_, h1, h2, _⟩ ↦ absurd h1 (not_lt.2 h2)
    refine ⟨by simp [e], Eventually.of_forall fun ν ↦ ⟨by simp [e], fun h0 hneg ↦ ?_⟩⟩
    rw [P.sol_a, ← P.sol_a lam, h0, zero_mul] at hneg
    exact absurd hneg (lt_irrefl 0)
  · -- right-scattered step
    intro s hs has hsb hrs ⟨hfin, hev⟩
    have hσT := T.sigma_mem hs
    have hlt := hrs.lt_sigma
    have hσb : T.σ s ≤ P.b := T.sigma_le_of_lt P.b_mem_T hsb
    have hμ : 0 < T.μ s := (T.mu_pos_iff s).2 hlt
    have hsk := P.mem_kappa_of_le_b hs hsb.le
    have hs2 := P.mem_kappa2_of_lt_b hs hsb
    have hrs' : T.ρ P.a ≤ s := P.rho_a_le_a.trans has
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
        · exact (P.eventually_sol_mul_pos lam hs hrs' hsb.le h).mono fun _ h' _ ↦ h'
      · by_cases h : P.sol lam (T.σ s) = 0
        · exact Eventually.of_forall fun _ h' ↦ absurd h h'
        · exact (P.eventually_sol_mul_pos lam hσT (hrs'.trans hlt.le) hσb h).mono
            fun _ h' _ ↦ h'
    refine ⟨by rw [hsplit]; exact hfin1 hfin P.genZerosIoc_sigma_encard_le_one, ?_⟩
    filter_upwards [hev, hev2] with ν ⟨h1, h2⟩ ⟨h3, h4⟩
    rw [hsplit, hsplit]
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
        have h2 : 0 < P.sol lam s ^ 2 := by positivity
        have h3 : P.sol lam s * T.deltaDeriv (P.sol lam) s * T.μ s = -P.sol lam s ^ 2 := by
          linear_combination P.sol lam s * e
        by_contra hc
        push Not at hc
        nlinarith [mul_nonneg hc hμ.le]
      have hNx := P.one_le_genZerosIoc_sigma (y := P.sol lam) has hrs (Or.inl hB0)
      refine ⟨?_, fun _ hneg ↦ ?_⟩
      · calc _ ≤ (P.genZerosLe (P.sol lam) s).encard + 1 :=
              add_le_add h1 P.genZerosIoc_sigma_encard_le_one
          _ ≤ _ := add_le_add le_rfl hNx
      · rw [hDσ] at hneg
        have hAν := h3 hA0
        have hNν := P.genZerosIoc_sigma_encard_eq_zero (y := P.sol ν) hrs
          (left_ne_zero_of_mul hneg.ne) (by nlinarith [mul_neg_of_pos_of_neg hAν hneg])
        rw [hNν, add_zero]
        exact add_le_add h1 hNx
    · have hBx := h4 hB0
      have hBν : P.sol ν (T.σ s) ≠ 0 := left_ne_zero_of_mul hBx.ne'
      refine ⟨?_, fun h0 _ ↦ absurd h0 hB0⟩
      by_cases hA0 : P.sol lam s = 0
      · have hNx := P.genZerosIoc_sigma_encard_eq_zero (y := P.sol lam) hrs hB0
          (by rw [hA0, zero_mul])
        rw [hNx, add_zero]
        by_cases hp : P.sol ν s * T.deltaDeriv (P.sol lam) s < 0
        · exact (add_le_add le_rfl P.genZerosIoc_sigma_encard_le_one).trans (h2 hA0 hp)
        · push Not at hp
          have hDs : T.deltaDeriv (P.sol lam) s ≠ 0 := by
            intro h; rw [hA0, h] at hpos; norm_num at hpos
          have hBD : 0 < P.sol ν (T.σ s) * T.deltaDeriv (P.sol lam) s := by
            rw [hB, hA0, zero_add] at hBx; nlinarith
          have hD2 : 0 < T.deltaDeriv (P.sol lam) s ^ 2 := by positivity
          have hNν := P.genZerosIoc_sigma_encard_eq_zero (y := P.sol ν) hrs hBν (by
            by_contra hc; push Not at hc
            nlinarith [mul_nonneg hp hBD.le, mul_neg_of_neg_of_pos hc hD2])
          rw [hNν, add_zero]; exact h1
      · have hAx := h3 hA0
        by_cases hAB : P.sol lam s * P.sol lam (T.σ s) < 0
        · exact add_le_add h1 (P.genZerosIoc_sigma_encard_le_one.trans
            (P.one_le_genZerosIoc_sigma has hrs (Or.inr hAB)))
        · push Not at hAB
          have hNν := P.genZerosIoc_sigma_encard_eq_zero (y := P.sol ν) hrs hBν (by
            by_contra hc; push Not at hc
            nlinarith [mul_pos hAx hBx, mul_neg_of_neg_of_pos hc hAx])
          rw [hNν, add_zero]; exact h1.trans le_self_add
  · -- right-dense step
    intro t ht hat htb _ ⟨hfin, hev⟩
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
      have hXs : P.sol lam s ≠ 0 := by
        have := P.mul_lt_of_deriv hx.1 ht hs hts hsb hdx
        rw [h0, zero_mul] at this
        exact left_ne_zero_of_mul this.ne'
      refine ⟨by rw [hsplit _ hts.le, hNx, add_zero]; exact hfin, ?_⟩
      filter_upwards [hev, hwν] with ν ⟨e1, e2⟩ hν
      have hdν : ∀ r ∈ T, t ≤ r → r < s → 0 < T.deltaDeriv (P.sol ν) r *
          T.deltaDeriv (P.sol lam) t :=
        fun r hr h1 h2 ↦ hν r hr (hrt.trans h1) (h2.le.trans hsb)
          (abs_sub_lt_of_mem' h1 h2.le hsδ)
      refine ⟨?_, fun h _ ↦ absurd h hXs⟩
      rw [hsplit _ hts.le, hsplit _ hts.le, hNx, add_zero]
      by_cases hp : P.sol ν t * T.deltaDeriv (P.sol lam) t < 0
      · exact (add_le_add le_rfl (P.genZerosIoc_encard_le_one (hxν ν) ht hsb hdν)).trans
          (e2 h0 hp)
      · push Not at hp
        rw [P.genZerosIoc_encard_eq_zero_of_nonneg (hxν ν) ht hsb hdν hp, add_zero]
        exact e1
    · obtain ⟨δ, hδ, hwx, hwν⟩ := P.exists_sign_window (hx.1.continuousOn t ht) h0 hunif
      refine ⟨δ, hδ, fun s hs hts hsδ hsb ↦ ?_⟩
      have hNx := P.genZerosIoc_encard_eq_zero_of_sign (y := P.sol lam) ht
        fun r hr h1 h2 ↦ hwx r hr (abs_sub_lt_of_mem' h1 h2 hsδ)
      have hXs : P.sol lam s ≠ 0 :=
        left_ne_zero_of_mul (hwx s hs (abs_sub_lt_of_mem' hts.le le_rfl hsδ)).ne'
      refine ⟨by rw [hsplit _ hts.le, hNx, add_zero]; exact hfin, ?_⟩
      filter_upwards [hev, hwν] with ν ⟨e1, _⟩ hν
      refine ⟨?_, fun h _ ↦ absurd h hXs⟩
      rw [hsplit _ hts.le, hsplit _ hts.le, hNx, add_zero,
        P.genZerosIoc_encard_eq_zero_of_sign (y := P.sol ν) ht
          fun r hr h1 h2 ↦ hν r hr (hrt.trans h1) (h2.trans hsb)
            (abs_sub_lt_of_mem' h1 h2 hsδ), add_zero]
      exact e1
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
      obtain ⟨δ, hδ, hwx, hwν⟩ :=
        P.exists_sign_window (continuousWithinAt_deltaDeriv hx.1 htk) hd0 hunifD
      obtain ⟨r₀, hr₀, har, htr, hrt₀⟩ := hpick δ hδ
      obtain ⟨hfin, hev⟩ := hprev r₀ hr₀ har hrt₀
      have hsplit : ∀ y, (P.genZerosLe y t).encard =
          (P.genZerosLe y r₀).encard + (P.genZerosIoc y r₀ t).encard :=
        fun y ↦ P.encard_genZerosLe hrt₀.le
      have hdx : ∀ r ∈ T, r₀ ≤ r → r < t → 0 < T.deltaDeriv (P.sol lam) r *
          T.deltaDeriv (P.sol lam) t :=
        fun r hr h1 h2 ↦ hwx r hr (abs_sub_lt_of_mem h1 h2.le htr)
      have hNx1 := P.genZerosIoc_encard_le_one hx.1 hr₀ htb hdx
      have hNx2 : 1 ≤ (P.genZerosIoc (P.sol lam) r₀ t).encard :=
        one_le_encard_iff_nonempty.2 ⟨t, ⟨ht, hat, le_rfl, Or.inl h0⟩, hrt₀⟩
      refine ⟨by rw [hsplit]; exact hfin1 hfin hNx1, ?_⟩
      filter_upwards [hev, hwν] with ν ⟨e1, _⟩ hν
      have hdν : ∀ r ∈ T, r₀ ≤ r → r < t → 0 < T.deltaDeriv (P.sol ν) r *
          T.deltaDeriv (P.sol lam) t :=
        fun r hr h1 h2 ↦ hν r hr (P.rho_a_le_a.trans (har.trans h1)) (h2.le.trans htb)
          (abs_sub_lt_of_mem h1 h2.le htr)
      rw [hsplit, hsplit]
      refine ⟨add_le_add e1 ((P.genZerosIoc_encard_le_one (hxν ν) hr₀ htb hdν).trans hNx2),
        fun _ hp ↦ ?_⟩
      rw [P.genZerosIoc_encard_eq_zero_of_neg (hxν ν) hr₀ ht htb hdν hp, add_zero]
      exact add_le_add e1 hNx2
    · obtain ⟨δ, hδ, hwx, hwν⟩ := P.exists_sign_window (hx.1.continuousOn t ht) h0 hunif
      obtain ⟨r₀, hr₀, har, htr, hrt₀⟩ := hpick δ hδ
      obtain ⟨hfin, hev⟩ := hprev r₀ hr₀ har hrt₀
      have hsplit : ∀ y, (P.genZerosLe y t).encard =
          (P.genZerosLe y r₀).encard + (P.genZerosIoc y r₀ t).encard :=
        fun y ↦ P.encard_genZerosLe hrt₀.le
      have hNx := P.genZerosIoc_encard_eq_zero_of_sign (y := P.sol lam) hr₀
        fun r hr h1 h2 ↦ hwx r hr (abs_sub_lt_of_mem h1 h2 htr)
      refine ⟨by rw [hsplit, hNx, add_zero]; exact hfin, ?_⟩
      filter_upwards [hev, hwν] with ν ⟨e1, _⟩ hν
      refine ⟨?_, fun h _ ↦ absurd h h0⟩
      rw [hsplit, hsplit, hNx, add_zero,
        P.genZerosIoc_encard_eq_zero_of_sign (y := P.sol ν) hr₀
          fun r hr h1 h2 ↦ hν r hr (P.rho_a_le_a.trans (har.trans h1)) (h2.trans htb)
            (abs_sub_lt_of_mem h1 h2 htr), add_zero]
      exact e1

theorem genZeros_subset_genZerosLe (y : ℝ → ℝ) : P.genZeros y ⊆ P.genZerosLe y P.b := by
  rintro t ⟨ht, (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)⟩
  · exact ⟨ht, h1, h2.le, Or.inl h3⟩
  · exact ⟨ht, h1, h2, Or.inr ⟨h3, h4⟩⟩

theorem genZerosLe_subset (y : ℝ → ℝ) : P.genZerosLe y P.b ⊆ P.genZeros y ∪ {P.b} := by
  rintro t ⟨ht, h1, h2, h3 | h3⟩
  · rcases h2.lt_or_eq with h2 | h2
    · exact Or.inl ⟨ht, Or.inl ⟨h1, h2, h3⟩⟩
    · exact Or.inr h2
  · exact Or.inl ⟨ht, Or.inr ⟨h1, h2, h3⟩⟩

theorem genZerosLe_subset_of_ne (y : ℝ → ℝ) (hb : y P.b ≠ 0) :
    P.genZerosLe y P.b ⊆ P.genZeros y := by
  rintro t ⟨ht, h1, h2, h3 | h3⟩
  · rcases h2.lt_or_eq with h2 | h2
    · exact ⟨ht, Or.inl ⟨h1, h2, h3⟩⟩
    · exact absurd (h2 ▸ h3) hb
  · exact ⟨ht, Or.inr ⟨h1, h2, h3⟩⟩

/-- **Lemma 4.97.** `limsup_{ν → λ} n(ν) ≤ n(λ) + 1`, and if equality holds, then
`x(b, λ) = 0`. The book leaves the proof as Exercise 4.98. -/
theorem zeroCount_limsup (lam : ℝ) :
    (∀ᶠ ν in 𝓝 lam, P.zeroCount ν ≤ P.zeroCount lam + 1) ∧
      ((∃ᶠ ν in 𝓝 lam, P.zeroCount ν = P.zeroCount lam + 1) → P.sol lam P.b = 0) := by
  obtain ⟨hfin, hev⟩ := P.genZerosLe_le lam P.b P.b_mem_T P.a_lt_b.le le_rfl
  have hν : ∀ᶠ ν in 𝓝 lam, P.zeroCount ν ≤ (P.genZerosLe (P.sol lam) P.b).encard :=
    hev.mono fun ν h ↦ (encard_le_encard (P.genZeros_subset_genZerosLe _)).trans h.1
  refine ⟨hν.mono fun ν h ↦ h.trans ?_, fun hfr ↦ ?_⟩
  · refine (encard_le_encard (P.genZerosLe_subset _)).trans ((encard_union_le _ _).trans ?_)
    rw [encard_singleton]; rfl
  · by_contra hb
    have hle : (P.genZerosLe (P.sol lam) P.b).encard ≤ P.zeroCount lam :=
      encard_le_encard (P.genZerosLe_subset_of_ne _ hb)
    have hlt : P.zeroCount lam ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (encard_le_encard (P.genZeros_subset_genZerosLe _))
    obtain ⟨ν, h1, h2⟩ := (hfr.and_eventually hν).exists
    rw [h1] at h2
    exact lt_irrefl _ ((ENat.add_one_le_iff hlt).1 (h2.trans hle))

end SLProblem

end TimeScale.SelfAdjoint
