import Mathlib

/-!
# Sandbox 3: Regressivity, Circle Plus `⊕`, and the Generalized Exponential `e_p`

Try this file directly in your browser on `live.lean-lang.org`!
It develops the Hilger regressive group `(ℛ, ⊕)` for arbitrary graininess `μ(t) ≥ 0`
and proves the fundamental IVP, semigroup, product (`e_p · e_q = e_{p ⊕ q}`), and
positivity properties of the generalized exponential `e_p(t, t₀)` on `hℤ`.
-/

namespace TimeScalesSandbox

/-! ### Part 1: Pointwise Regressivity and the Hilger Group `(ℛ, ⊕)` -/

/-- A coefficient `p : ℝ → ℝ` is regressive for graininess `μ : ℝ → ℝ` if
`1 + μ(t) p(t) ≠ 0` everywhere. -/
def IsRegressive (μ p : ℝ → ℝ) : Prop :=
  ∀ t, 1 + μ t * p t ≠ 0

/-- A coefficient is positively regressive (`p ∈ ℛ⁺`) if `1 + μ(t) p(t) > 0`. -/
def IsPosRegressive (μ p : ℝ → ℝ) : Prop :=
  ∀ t, 0 < 1 + μ t * p t

/-- Circle addition `(p ⊕ q)(t) = p(t) + q(t) + μ(t) p(t) q(t)`. -/
def circlePlus (μ p q : ℝ → ℝ) (t : ℝ) : ℝ :=
  p t + q t + μ t * p t * q t

/-- Circle negation `(⊖ p)(t) = -p(t) / (1 + μ(t) p(t))`. -/
noncomputable def circleMinus (μ p : ℝ → ℝ) (t : ℝ) : ℝ :=
  -p t / (1 + μ t * p t)

/-- Key factorization `1 + μ(t)(p ⊕ q)(t) = (1 + μ(t)p(t))(1 + μ(t)q(t))`. -/
theorem one_add_mu_mul_circlePlus (μ p q : ℝ → ℝ) (t : ℝ) :
    1 + μ t * circlePlus μ p q t = (1 + μ t * p t) * (1 + μ t * q t) := by
  unfold circlePlus; ring

theorem isRegressive_circlePlus {μ p q : ℝ → ℝ}
    (hp : IsRegressive μ p) (hq : IsRegressive μ q) :
    IsRegressive μ (circlePlus μ p q) := fun t ↦ by
  rw [one_add_mu_mul_circlePlus]
  exact mul_ne_zero (hp t) (hq t)

theorem isPosRegressive_circlePlus {μ p q : ℝ → ℝ}
    (hp : IsPosRegressive μ p) (hq : IsPosRegressive μ q) :
    IsPosRegressive μ (circlePlus μ p q) := fun t ↦ by
  rw [one_add_mu_mul_circlePlus]
  exact mul_pos (hp t) (hq t)

theorem circlePlus_comm (μ p q : ℝ → ℝ) :
    circlePlus μ p q = circlePlus μ q p := by
  ext t; unfold circlePlus; ring

theorem circlePlus_assoc (μ p q r : ℝ → ℝ) :
    circlePlus μ (circlePlus μ p q) r = circlePlus μ p (circlePlus μ q r) := by
  ext t; unfold circlePlus; ring

theorem circlePlus_circleMinus {μ p : ℝ → ℝ} (hp : IsRegressive μ p) :
    circlePlus μ p (circleMinus μ p) = 0 := by
  ext t
  unfold circlePlus circleMinus
  have hne : 1 + μ t * p t ≠ 0 := hp t
  have hne' : 1 + p t * μ t ≠ 0 := by rwa [mul_comm]
  simp only [Pi.zero_apply]
  field_simp [hne, hne']
  ring

/-! ### Part 2: Generalized Exponential `e_p(t, t₀)` on `hℤ` (`h > 0`) -/

/-- On `hℤ` (`h > 0`), for constant regressive `p` (`1 + h p ≠ 0`), the generalized
exponential from `t₀ = m·h` to `t = n·h` is `e_p(n·h, m·h) = (1 + h p)^(n - m)`. -/
noncomputable def expH (h p : ℝ) (n m : ℤ) : ℝ :=
  (1 + h * p) ^ (n - m)

/-- Initial value condition `e_p(m·h, m·h) = 1`. -/
theorem expH_self (h p : ℝ) (m : ℤ) : expH h p m m = 1 := by
  simp [expH]

/-- Dynamic equation IVP: the forward `h`-difference satisfies
`(e_p((n+1)h, mh) - e_p(nh, mh)) / h = p · e_p(nh, mh)`. -/
theorem expH_deltaDeriv {h p : ℝ} (hh : h ≠ 0) (hp : 1 + h * p ≠ 0) (n m : ℤ) :
    (expH h p (n + 1) m - expH h p n m) / h = p * expH h p n m := by
  unfold expH
  have hsub : n + 1 - m = (n - m) + 1 := by ring
  rw [hsub, zpow_add_one₀ hp]
  field_simp [hh]
  ring

/-- Semigroup law `e_p(n·h, k·h) · e_p(k·h, m·h) = e_p(n·h, m·h)`. -/
theorem expH_semigroup {h p : ℝ} (hp : 1 + h * p ≠ 0) (n k m : ℤ) :
    expH h p n k * expH h p k m = expH h p n m := by
  unfold expH
  rw [← zpow_add₀ hp]
  congr 1; ring

/-- Product law `e_p · e_q = e_{p ⊕ q}` linking Hilger addition to multiplication! -/
theorem expH_circlePlus (h p q : ℝ) (n m : ℤ) :
    expH h p n m * expH h q n m = expH h (p + q + h * p * q) n m := by
  unfold expH
  rw [← mul_zpow]
  congr 1; ring

/-- Reciprocal law `1 / e_p(n·h, m·h) = e_{⊖ p}(n·h, m·h)`. -/
theorem expH_circleMinus {h p : ℝ} (hp : 1 + h * p ≠ 0) (n m : ℤ) :
    (expH h p n m)⁻¹ = expH h (-p / (1 + h * p)) n m := by
  unfold expH
  have h1 : 1 + h * (-p / (1 + h * p)) = (1 + h * p)⁻¹ := by
    field_simp [hp]; ring
  rw [h1, inv_zpow]

/-- Positivity (Bohner & Peterson Theorem 2.48): if `p ∈ ℛ⁺` (`1 + h p > 0`),
then `e_p(n·h, m·h) > 0` for all `n, m ∈ ℤ`. -/
theorem expH_pos {h p : ℝ} (hp : 0 < 1 + h * p) (n m : ℤ) :
    0 < expH h p n m :=
  zpow_pos hp (n - m)

end TimeScalesSandbox
