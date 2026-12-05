/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.SecondOrder.NonconstantCoeff

/-!
# Hyperbolic and trigonometric functions II (Bohner & Peterson, §3.6)

Following Pospíšil, we consider (3.30) `x^ΔΔ = (p^Δ - p² + q²) x^σ` under condition (3.31)
`2p + μ(p² - q²) = 0`, and (3.33) `x^ΔΔ = (p^Δ - p² - q²) x^σ` under (3.34)
`2p + μ(p² + q²) = 0`.

## Main definitions

* `TimeScale.SecondOrder.chΔ T p q`, `TimeScale.SecondOrder.shΔ T p q` (Definition 3.54).
* `TimeScale.SecondOrder.cΔ T p q`, `TimeScale.SecondOrder.sΔ T p q` (Definition 3.60).

## Main statements

* `TimeScale.SecondOrder.pospisil_lemma` (Lemma 3.52), `TimeScale.SecondOrder.pospisil_solutions`
  (Theorem 3.53),
  `TimeScale.SecondOrder.hasDeltaDerivAt_chΔ`, `TimeScale.SecondOrder.chΔ_sq_sub_shΔ_sq` (Lemma
  3.55),
  `TimeScale.SecondOrder.pospisil_ivp` (Theorem 3.56),
  `TimeScale.SecondOrder.fundamental_deltaExp_circleMinus`
  (Theorem 3.58), `TimeScale.SecondOrder.hasDeltaDerivAt_cΔ`,
  `TimeScale.SecondOrder.cΔ_sq_add_sΔ_sq` (Lemma 3.61).
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale.SecondOrder

open TimeScale

variable (T : TimeScale)

/-- Condition (3.31): `2p + μ(p² - q²) = 0` on `T`. -/
def Cond331 (p q : ℝ → ℂ) : Prop :=
  ∀ t ∈ T, 2 * p t + (T.μ t : ℂ) * (p t ^ 2 - q t ^ 2) = 0

/-- Condition (3.34): `2p + μ(p² + q²) = 0` on `T`. -/
def Cond334 (p q : ℝ → ℂ) : Prop :=
  ∀ t ∈ T, 2 * p t + (T.μ t : ℂ) * (p t ^ 2 + q t ^ 2) = 0

/-- **Definition 3.54.** `ch_pq = (e_{p+q} + e_{p-q}) / 2`. -/
noncomputable def chΔ (p q : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp (p + q) t s + T.deltaExp (p - q) t s) / 2

/-- **Definition 3.54.** `sh_pq = (e_{p+q} - e_{p-q}) / 2`. -/
noncomputable def shΔ (p q : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp (p + q) t s - T.deltaExp (p - q) t s) / 2

/-- **Definition 3.60.** `c_pq = (e_{p+iq} + e_{p-iq}) / 2`. -/
noncomputable def cΔ (p q : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp (fun u ↦ p u + Complex.I * q u) t s +
    T.deltaExp (fun u ↦ p u - Complex.I * q u) t s) / 2

/-- **Definition 3.60.** `s_pq = (e_{p+iq} - e_{p-iq}) / (2i)`. -/
noncomputable def sΔ (p q : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp (fun u ↦ p u + Complex.I * q u) t s -
    T.deltaExp (fun u ↦ p u - Complex.I * q u) t s) / (2 * Complex.I)

variable {T}

/-- **Lemma 3.52.** Under (3.31): (i) `[1 + μ(p + q)][1 + μ(p - q)] = 1`;
(ii) `p + q`, `p - q` are regressive (given rd-continuity); (iii) `(p - q)^⟨2⟩ = (p + q)^⟨2⟩ =
q² - p²`; (iv) `(p - q) ⊕ (p + q) = 0`; (v) `⊖(p - q) = p + q`. -/
theorem pospisil_lemma {p q : ℝ → ℂ} (hc : Cond331 T p q) (hp : T.IsRdContinuous p)
    (hq : T.IsRdContinuous q) :
    (∀ t ∈ T, (1 + (T.μ t : ℂ) * (p t + q t)) * (1 + (T.μ t : ℂ) * (p t - q t)) = 1) ∧
      T.IsRegressive (p + q) ∧ T.IsRegressive (p - q) ∧
      (∀ t ∈ T, angleSq T (p - q) t = q t ^ 2 - p t ^ 2 ∧
        angleSq T (p + q) t = q t ^ 2 - p t ^ 2) ∧
      (∀ t ∈ T, T.circlePlus (p - q) (p + q) t = 0) ∧
      (∀ t ∈ T, T.circleMinus (p - q) t = (p + q) t) := by
  have h1 : ∀ t ∈ T, (1 + (T.μ t : ℂ) * (p t + q t)) * (1 + (T.μ t : ℂ) * (p t - q t)) = 1 :=
    fun t ht ↦ by linear_combination (T.μ t : ℂ) * hc t ht
  have hm : ∀ t ∈ T, 1 + (T.μ t : ℂ) * (p t - q t) ≠ 0 := fun t ht h ↦ by
    have := h1 t ht
    rw [h, mul_zero] at this
    exact zero_ne_one this
  have hpl : ∀ t ∈ T, 1 + (T.μ t : ℂ) * (p t + q t) ≠ 0 := fun t ht h ↦ by
    have := h1 t ht
    rw [h, zero_mul] at this
    exact zero_ne_one this
  refine ⟨h1, ⟨hp.add hq, fun t ht ↦ ?_⟩, ⟨hp.sub hq, fun t ht ↦ ?_⟩, fun t ht ↦ ⟨?_, ?_⟩,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [Pi.add_apply, Complex.real_smul] using hpl t ht.1
  · simpa only [Pi.sub_apply, Complex.real_smul] using hm t ht.1
  · simp only [angleSq, hilgerSquare, Pi.sub_apply, mul_comm (p t - q t)]
    rw [div_eq_iff (hm t ht)]
    linear_combination (p t - q t) * hc t ht
  · simp only [angleSq, hilgerSquare, Pi.add_apply, mul_comm (p t + q t)]
    rw [div_eq_iff (hpl t ht)]
    linear_combination (p t + q t) * hc t ht
  · simp only [circlePlus, Pi.sub_apply, Pi.add_apply, Complex.real_smul]
    linear_combination hc t ht
  · have hm' : 1 + T.μ t • (p - q) t ≠ 0 := by
      simpa only [Pi.sub_apply, Complex.real_smul] using hm t ht
    simp only [circleMinus]
    rw [div_eq_iff hm']
    simp only [Pi.sub_apply, Pi.add_apply, Complex.real_smul]
    linear_combination (-1 : ℂ) * hc t ht

/-- **Theorem 3.53.** If `p` is differentiable, `q` is constant and (3.31) holds, then
`e_{p-q}(·, t₀)` and `e_{p+q}(·, t₀)` solve (3.30), and their Wronskian is `2q`. -/
theorem pospisil_solutions {p p' : ℝ → ℂ} {q : ℂ} (hp : T.IsRdContinuous p)
    (hp' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt p (p' t) t) (hc : Cond331 T p (fun _ ↦ q))
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsSolutionSigma T 0 (fun t ↦ -(p' t - p t ^ 2 + q ^ 2))
        (fun t ↦ T.deltaExp (fun u ↦ p u - q) t t₀) ∧
      IsSolutionSigma T 0 (fun t ↦ -(p' t - p t ^ 2 + q ^ 2))
        (fun t ↦ T.deltaExp (fun u ↦ p u + q) t t₀) ∧
      ∀ t ∈ T.kappa, wronskian T (fun t ↦ T.deltaExp (fun u ↦ p u - q) t t₀)
        (fun t ↦ T.deltaExp (fun u ↦ p u + q) t t₀) t = 2 * q := by
  obtain ⟨-, hplus, hminus, hang, hcp, -⟩ := pospisil_lemma hc hp (isRdContinuous_const T q)
  have e1 : (fun u ↦ p u - q) = p - fun _ ↦ q := rfl
  have e2 : (fun u ↦ p u + q) = p + fun _ ↦ q := rfl
  rw [e1, e2]
  have hdM : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (p - fun _ ↦ q) (p' t) t := fun t ht ↦ by
    have := (hp' t ht).sub (T.hasDeltaDerivAt_const q t)
    rw [sub_zero] at this
    exact this
  have hdP : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (p + fun _ ↦ q) (p' t) t := fun t ht ↦ by
    have := (hp' t ht).add (T.hasDeltaDerivAt_const q t)
    rw [add_zero] at this
    exact this
  refine ⟨isSolutionSigma_deltaExp_of_riccati hminus hdM (fun t ht ↦ ?_) ht₀,
    isSolutionSigma_deltaExp_of_riccati hplus hdP (fun t ht ↦ ?_) ht₀, fun t ht ↦ ?_⟩
  · rw [(hang t ht.1).1]
    simp only [Pi.zero_apply]
    ring
  · rw [(hang t ht.1).2]
    simp only [Pi.zero_apply]
    ring
  · have d₁ := T.hasDeltaDerivAt_deltaExp hminus ht₀ ht.1
    have d₂ := T.hasDeltaDerivAt_deltaExp hplus ht₀ ht.1
    rw [wronskian, d₁.deltaDeriv_eq ht, d₂.deltaDeriv_eq ht]
    have he : T.deltaExp (p - fun _ ↦ q) t t₀ * T.deltaExp (p + fun _ ↦ q) t t₀ = 1 := by
      rw [← T.deltaExp_circlePlus hminus hplus ht.1 ht₀, deltaExp_congr (r := 0) hcp,
        deltaExp_zero]
    simp only [Pi.sub_apply, Pi.add_apply]
    linear_combination (2 * q) * he

/-- **Lemma 3.55.** Under (3.31), `ch_pq^Δ = p ch_pq + q sh_pq` and
`sh_pq^Δ = q ch_pq + p sh_pq`. -/
theorem hasDeltaDerivAt_chΔ {p q : ℝ → ℂ} (hc : Cond331 T p q) (hp : T.IsRdContinuous p)
    (hq : T.IsRdContinuous q) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun u ↦ chΔ T p q u s) (p t * chΔ T p q t s + q t * shΔ T p q t s) t ∧
      T.HasDeltaDerivAt (fun u ↦ shΔ T p q u s)
        (q t * chΔ T p q t s + p t * shΔ T p q t s) t := by
  obtain ⟨-, hplus, hminus, -⟩ := pospisil_lemma hc hp hq
  have d₁ := T.hasDeltaDerivAt_deltaExp hplus hs ht
  have d₂ := T.hasDeltaDerivAt_deltaExp hminus hs ht
  constructor
  · have h := (d₁.add d₂).const_mul (1 / 2 : ℂ)
    have hf : (fun u ↦ chΔ T p q u s) =
        fun u ↦ 1 / 2 * (T.deltaExp (p + q) u s + T.deltaExp (p - q) u s) := by
      funext u; simp only [chΔ]; ring
    rw [hf]
    convert h using 1
    simp only [chΔ, shΔ, Pi.add_apply, Pi.sub_apply]
    ring
  · have h := (d₁.sub d₂).const_mul (1 / 2 : ℂ)
    have hf : (fun u ↦ shΔ T p q u s) =
        fun u ↦ 1 / 2 * (T.deltaExp (p + q) u s - T.deltaExp (p - q) u s) := by
      funext u; simp only [shΔ]; ring
    rw [hf]
    convert h using 1
    simp only [chΔ, shΔ, Pi.add_apply, Pi.sub_apply]
    ring

/-- **Lemma 3.55.** Under (3.31), `ch_pq² - sh_pq² = 1`. -/
theorem chΔ_sq_sub_shΔ_sq {p q : ℝ → ℂ} (hc : Cond331 T p q) (hp : T.IsRdContinuous p)
    (hq : T.IsRdContinuous q) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    chΔ T p q t s ^ 2 - shΔ T p q t s ^ 2 = 1 := by
  obtain ⟨-, hplus, hminus, -, hcp, -⟩ := pospisil_lemma hc hp hq
  have hcp' : ∀ u ∈ T, T.circlePlus (p + q) (p - q) u = (0 : ℝ → ℂ) u := fun u hu ↦ by
    rw [Pi.zero_apply, ← hcp u hu]
    simp only [circlePlus, Pi.add_apply, Pi.sub_apply]
    ring
  have he : T.deltaExp (p + q) t s * T.deltaExp (p - q) t s = 1 := by
    rw [← T.deltaExp_circlePlus hplus hminus ht hs, deltaExp_congr hcp', deltaExp_zero]
  rw [chΔ, shΔ]
  linear_combination he

/-- **Theorem 3.56.** If `p` is differentiable, `q ≠ 0` is constant and (3.31) holds, the
solution of `x^ΔΔ = (p^Δ - p² + q²) x^σ`, `x(t₀) = x₀`, `x^Δ(t₀) = x₀'` is
`x(t) = x₀ ch_pq(t, t₀) + (x₀' - p(t₀) x₀)/q sh_pq(t, t₀)`. -/
theorem pospisil_ivp {p p' : ℝ → ℂ} {q : ℂ} (hq0 : q ≠ 0) (hp : T.IsRdContinuous p)
    (hp' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt p (p' t) t) (hc : Cond331 T p (fun _ ↦ q))
    {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) (x₀ x₀' : ℂ) :
    let x : ℝ → ℂ := fun t ↦
      x₀ * chΔ T p (fun _ ↦ q) t t₀ + (x₀' - p t₀ * x₀) / q * shΔ T p (fun _ ↦ q) t t₀
    IsSolutionSigma T 0 (fun t ↦ -(p' t - p t ^ 2 + q ^ 2)) x ∧ x t₀ = x₀ ∧
      T.deltaDeriv x t₀ = x₀' := by
  intro x
  obtain ⟨hsM, hsP, -⟩ := pospisil_solutions hp hp' hc ht₀.1
  set c := (x₀' - p t₀ * x₀) / q with hcdef
  have hsM' : IsSolutionSigma T 0 (fun t ↦ -(p' t - p t ^ 2 + q ^ 2))
      (fun t ↦ T.deltaExp (p - fun _ ↦ q) t t₀) := hsM
  have hsP' : IsSolutionSigma T 0 (fun t ↦ -(p' t - p t ^ 2 + q ^ 2))
      (fun t ↦ T.deltaExp (p + fun _ ↦ q) t t₀) := hsP
  have d := fun t (ht : t ∈ T) ↦ hasDeltaDerivAt_chΔ hc hp (isRdContinuous_const T q) ht₀.1 ht
  have hx : ∀ s ∈ T, (x₀ / 2 + c / 2) * T.deltaExp (p + fun _ ↦ q) s t₀ +
      (x₀ / 2 - c / 2) * T.deltaExp (p - fun _ ↦ q) s t₀ = x s := fun s _ ↦ by
    simp only [x, chΔ, shΔ]
    ring
  refine ⟨(hsP'.linear_comb hsM' _ _).congr hx, ?_, ?_⟩
  · simp [x, chΔ, shΔ]
  · have h := ((d t₀ ht₀.1).1.const_mul x₀).add ((d t₀ ht₀.1).2.const_mul c)
    rw [h.deltaDeriv_eq ht₀]
    simp only [chΔ, shΔ, deltaExp_self]
    rw [hcdef]
    field_simp
    ring

/-- **Theorem 3.58.** Let `a ∈ ℛ` be such that `a` and `⊖a` are different and differentiable
with the same derivative `a'`. Then `e_a(·, t₀)`, `e_{⊖a}(·, t₀)` solve (3.32)
`x^ΔΔ = (a^Δ + a^⟨2⟩) x^σ`, and with `ch_a = (e_a + e_{⊖a})/2`, `sh_a = (e_a - e_{⊖a})/2`
the IVP with `x(t₀) = x₀`, `x^Δ(t₀) = x₀'` is solved by
`x₀ ch_a(t, t₀) + (2x₀' - x₀[a + ⊖a](t₀)) / (a - ⊖a)(t₀) sh_a(t, t₀)`. -/
theorem fundamental_deltaExp_circleMinus {a a' : ℝ → ℂ} (ha : T.IsRegressive a)
    (hne : ∀ t ∈ T, a t ≠ T.circleMinus a t)
    (ha' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt a (a' t) t)
    (hma' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (T.circleMinus a) (a' t) t) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T.kappa) (x₀ x₀' : ℂ) :
    let Q : ℝ → ℂ := fun t ↦ -(a' t + angleSq T a t)
    let ch : ℝ → ℂ := fun t ↦ (T.deltaExp a t t₀ + T.deltaExp (T.circleMinus a) t t₀) / 2
    let sh : ℝ → ℂ := fun t ↦ (T.deltaExp a t t₀ - T.deltaExp (T.circleMinus a) t t₀) / 2
    let x : ℝ → ℂ := fun t ↦ x₀ * ch t +
      (2 * x₀' - x₀ * (a t₀ + T.circleMinus a t₀)) / (a t₀ - T.circleMinus a t₀) * sh t
    IsSolutionSigma T 0 Q (fun t ↦ T.deltaExp a t t₀) ∧
      IsSolutionSigma T 0 Q (fun t ↦ T.deltaExp (T.circleMinus a) t t₀) ∧
      IsSolutionSigma T 0 Q x ∧ x t₀ = x₀ ∧ T.deltaDeriv x t₀ = x₀' := by
  intro Q ch sh x
  have hma := ha.circleMinus
  have hang : ∀ t ∈ T, angleSq T (T.circleMinus a) t = angleSq T a t := fun t ht ↦ by
    have h1 := one_add_mu_mul_ne_zero ha ht
    have h1' := one_add_mul_mu_ne_zero ha ht
    simp only [angleSq, hilgerSquare, circleMinus, Complex.real_smul]
    field_simp
    ring
  have s₁ := isSolutionSigma_deltaExp_of_riccati (p := 0) (q := Q) ha ha'
    (fun t _ ↦ by simp only [Q, Pi.zero_apply]; ring) ht₀.1
  have s₂ := isSolutionSigma_deltaExp_of_riccati (p := 0) (q := Q) hma hma'
    (fun t ht ↦ by simp only [Q, Pi.zero_apply, hang t ht.1]; ring) ht₀.1
  set K := (2 * x₀' - x₀ * (a t₀ + T.circleMinus a t₀)) / (a t₀ - T.circleMinus a t₀) with hK
  have hx : ∀ s ∈ T, (x₀ / 2 + K / 2) * T.deltaExp a s t₀ +
      (x₀ / 2 - K / 2) * T.deltaExp (T.circleMinus a) s t₀ = x s := fun s _ ↦ by
    simp only [x, ch, sh]
    ring
  refine ⟨s₁, s₂, (s₁.linear_comb s₂ _ _).congr hx, by simp [x, ch, sh], ?_⟩
  have h := (((T.hasDeltaDerivAt_deltaExp ha ht₀.1 ht₀.1).const_mul (x₀ / 2 + K / 2)).add
    ((T.hasDeltaDerivAt_deltaExp hma ht₀.1 ht₀.1).const_mul (x₀ / 2 - K / 2))).congr ht₀.1 hx
  rw [h.deltaDeriv_eq ht₀]
  simp only [deltaExp_self]
  have hne' := sub_ne_zero.mpr (hne t₀ ht₀.1)
  rw [hK]
  field_simp
  ring

/-- Under (3.34), `p ± iq` are regressive and `(p + iq) ⊕ (p - iq) = 0`. -/
theorem isRegressive_cond334 {p q : ℝ → ℂ} (hc : Cond334 T p q) (hp : T.IsRdContinuous p)
    (hq : T.IsRdContinuous q) :
    T.IsRegressive (fun u ↦ p u + Complex.I * q u) ∧
      T.IsRegressive (fun u ↦ p u - Complex.I * q u) ∧
      ∀ t ∈ T, T.circlePlus (fun u ↦ p u + Complex.I * q u) (fun u ↦ p u - Complex.I * q u) t =
        (0 : ℝ → ℂ) t := by
  have h1 : ∀ t ∈ T, (1 + T.μ t • (p t + Complex.I * q t)) *
      (1 + T.μ t • (p t - Complex.I * q t)) = 1 := fun t ht ↦ by
    simp only [Complex.real_smul]
    linear_combination (T.μ t : ℂ) * hc t ht - ((T.μ t : ℂ) ^ 2 * q t ^ 2) * Complex.I_sq
  refine ⟨⟨hp.add (hq.const_mul _), fun t ht h ↦ ?_⟩, ⟨hp.sub (hq.const_mul _), fun t ht h ↦ ?_⟩,
    fun t ht ↦ ?_⟩
  · have := h1 t ht.1
    rw [h, zero_mul] at this
    exact zero_ne_one this
  · have := h1 t ht.1
    rw [h, mul_zero] at this
    exact zero_ne_one this
  · simp only [circlePlus, Complex.real_smul, Pi.zero_apply]
    linear_combination hc t ht - ((T.μ t : ℂ) * q t ^ 2) * Complex.I_sq

theorem sΔ_eq (p q : ℝ → ℂ) (t s : ℝ) :
    sΔ T p q t s = -Complex.I / 2 * (T.deltaExp (fun u ↦ p u + Complex.I * q u) t s -
      T.deltaExp (fun u ↦ p u - Complex.I * q u) t s) := by
  rw [sΔ, div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  linear_combination (T.deltaExp (fun u ↦ p u + Complex.I * q u) t s -
    T.deltaExp (fun u ↦ p u - Complex.I * q u) t s) * Complex.I_sq

/-- **Lemma 3.61.** Under (3.34), `c_pq^Δ = p c_pq - q s_pq` and `s_pq^Δ = q c_pq + p s_pq`. -/
theorem hasDeltaDerivAt_cΔ {p q : ℝ → ℂ} (hc : Cond334 T p q) (hp : T.IsRdContinuous p)
    (hq : T.IsRdContinuous q) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun u ↦ cΔ T p q u s) (p t * cΔ T p q t s - q t * sΔ T p q t s) t ∧
      T.HasDeltaDerivAt (fun u ↦ sΔ T p q u s) (q t * cΔ T p q t s + p t * sΔ T p q t s) t := by
  obtain ⟨h₁, h₂, -⟩ := isRegressive_cond334 hc hp hq
  have d₁ := T.hasDeltaDerivAt_deltaExp h₁ hs ht
  have d₂ := T.hasDeltaDerivAt_deltaExp h₂ hs ht
  constructor
  · have h := (d₁.add d₂).const_mul (1 / 2 : ℂ)
    have hf : (fun u ↦ cΔ T p q u s) = fun u ↦ 1 / 2 *
        (T.deltaExp (fun u ↦ p u + Complex.I * q u) u s +
          T.deltaExp (fun u ↦ p u - Complex.I * q u) u s) := by
      funext u; simp only [cΔ]; ring
    rw [hf]
    convert h using 1
    rw [sΔ_eq]
    simp only [cΔ]
    ring
  · have h := (d₁.sub d₂).const_mul (-Complex.I / 2)
    have hf : (fun u ↦ sΔ T p q u s) = fun u ↦ -Complex.I / 2 *
        (T.deltaExp (fun u ↦ p u + Complex.I * q u) u s -
          T.deltaExp (fun u ↦ p u - Complex.I * q u) u s) := by
      funext u; exact sΔ_eq p q u s
    rw [hf]
    convert h using 1
    rw [sΔ_eq]
    simp only [cΔ]
    linear_combination (q t * (T.deltaExp (fun u ↦ p u + Complex.I * q u) t s +
      T.deltaExp (fun u ↦ p u - Complex.I * q u) t s) / 2) * Complex.I_sq

/-- **Lemma 3.61.** Under (3.34), `c_pq² + s_pq² = 1`. -/
theorem cΔ_sq_add_sΔ_sq {p q : ℝ → ℂ} (hc : Cond334 T p q) (hp : T.IsRdContinuous p)
    (hq : T.IsRdContinuous q) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    cΔ T p q t s ^ 2 + sΔ T p q t s ^ 2 = 1 := by
  obtain ⟨h₁, h₂, hcp⟩ := isRegressive_cond334 hc hp hq
  have he : T.deltaExp (fun u ↦ p u + Complex.I * q u) t s *
      T.deltaExp (fun u ↦ p u - Complex.I * q u) t s = 1 := by
    rw [← T.deltaExp_circlePlus h₁ h₂ ht hs, deltaExp_congr hcp, deltaExp_zero]
  rw [cΔ, sΔ_eq]
  linear_combination he + ((T.deltaExp (fun u ↦ p u + Complex.I * q u) t s -
    T.deltaExp (fun u ↦ p u - Complex.I * q u) t s) ^ 2 / 4) * Complex.I_sq

end TimeScale.SecondOrder
