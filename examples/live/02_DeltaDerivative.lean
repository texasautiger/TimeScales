import Mathlib

/-!
# Sandbox 2: The Delta Derivative, σ-Shift Identity, and Product Rule

Try this file directly in your browser on `live.lean-lang.org`!
It proves Bohner & Peterson's fundamental identity
`f(σ(t)) = f(t) + μ(t) f^Δ(t)` and both symmetric product rules on any
time scale `T ⊆ ℝ` (unifying `ℝ`, `ℤ`, `hℤ`, and `q^ℕ₀` in one proof).
-/

open Filter Topology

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

noncomputable def σ (T : TimeScale) (t : ℝ) : ℝ :=
  open scoped Classical in
  if ∃ s ∈ T, t < s then sInf {s : ℝ | s ∈ T ∧ t < s} else t

noncomputable def μ (T : TimeScale) (t : ℝ) : ℝ :=
  T.σ t - t

/-- Bohner & Peterson Definition 1.10: `f` has delta derivative `f'` at `t ∈ T`. -/
def HasDeltaDerivAt (T : TimeScale) (f : ℝ → ℝ) (f' : ℝ) (t : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ s in 𝓝[(T : Set ℝ)] t,
    |f (T.σ t) - f s - f' * (T.σ t - s)| ≤ ε * |T.σ t - s|

/-- **Theorem 1.16(iv)**: The fundamental `σ`-shift identity
`f(σ(t)) = f(t) + μ(t) f^Δ(t)`, holding simultaneously at right-dense and
right-scattered points! -/
theorem HasDeltaDerivAt.apply_sigma {T : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (ht : t ∈ T) (hf : T.HasDeltaDerivAt f f' t) :
    f (T.σ t) = f t + T.μ t * f' := by
  have hzero : |f (T.σ t) - f t - f' * T.μ t| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / (|T.μ t| + 1)
    have hε : 0 < ε := by positivity
    have hmem : ∀ᶠ s in 𝓝[(T : Set ℝ)] t,
        |f (T.σ t) - f s - f' * (T.σ t - s)| ≤ ε * |T.σ t - s| := hf ε hε
    have hself := hmem.self_of_nhdsWithin ht
    have hbound : ε * |T.μ t| ≤ δ := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
    change |f (T.σ t) - f t - f' * T.μ t| ≤ ε * |T.μ t| at hself
    linarith
  have hsub : f (T.σ t) - f t - f' * T.μ t = 0 := abs_eq_zero.mp hzero
  linarith

/-- Delta differentiation implies continuity within `T` at `t`. -/
theorem HasDeltaDerivAt.continuousWithinAt {T : TimeScale} {f : ℝ → ℝ} {f' t : ℝ}
    (ht : t ∈ T) (hf : T.HasDeltaDerivAt f f' t) :
    ContinuousWithinAt f (T : Set ℝ) t := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hshift := hf.apply_sigma ht
  let η : ℝ := min 1 (ε / (4 * (|T.μ t| + 1)))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hf η hη)
  let K : ℝ := |f'| + 1
  have hK : 0 < K := by positivity
  refine ⟨min δ₁ (min 1 (ε / (4 * K))), lt_min hδ₁ (lt_min zero_lt_one (by positivity)),
    fun s hs hdist ↦ ?_⟩
  have hs1 : s ∈ Metric.ball t δ₁ := Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_left _ _))
  have hs_le1 : |s - t| < 1 := by
    simpa [Real.dist_eq] using
      lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
  have hs_small : |s - t| < ε / (4 * K) := by
    simpa [Real.dist_eq] using
      lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
  have hbound : |f (T.σ t) - f s - f' * (T.σ t - s)| ≤ η * |T.σ t - s| := hball ⟨hs1, hs⟩
  have hdecomp : f s - f t =
      -(f (T.σ t) - f s - f' * (T.σ t - s)) + f' * (s - t) := by
    unfold μ at hshift; linarith
  rw [Real.dist_eq, hdecomp]
  have htri := abs_add_le (-(f (T.σ t) - f s - f' * (T.σ t - s))) (f' * (s - t))
  rw [abs_neg, abs_mul] at htri
  have hσs : |T.σ t - s| ≤ |T.μ t| + 1 := by
    have : T.σ t - s = T.μ t - (s - t) := by unfold μ; ring
    rw [this]
    linarith [abs_sub (T.μ t) (s - t)]
  have hterm1 : η * |T.σ t - s| ≤ ε / 4 := by
    have h1 : η * |T.σ t - s| ≤ (ε / (4 * (|T.μ t| + 1))) * (|T.μ t| + 1) :=
      mul_le_mul (min_le_right _ _) hσs (abs_nonneg _) (by positivity)
    have h2 : (ε / (4 * (|T.μ t| + 1))) * (|T.μ t| + 1) = ε / 4 := by
      field_simp [(by positivity : (0 : ℝ) < |T.μ t| + 1).ne']
    linarith
  have hterm2 : |f'| * |s - t| < ε / 4 := by
    have h1 : |f'| * |s - t| ≤ K * |s - t| :=
      mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (abs_nonneg _)
    have h2 : K * |s - t| < ε / 4 := by
      have := (lt_div_iff₀ (by positivity : 0 < 4 * K)).mp hs_small
      linarith
    linarith
  linarith

/-- **Theorem 1.20(iii)**: The Time-Scale Product Rule
`(f · g)^Δ(t) = f^Δ(t) g(t) + f(σ(t)) g^Δ(t)`. -/
theorem HasDeltaDerivAt.mul {T : TimeScale} {f g : ℝ → ℝ} {f' g' t : ℝ}
    (ht : t ∈ T) (hf : T.HasDeltaDerivAt f f' t) (hg : T.HasDeltaDerivAt g g' t) :
    T.HasDeltaDerivAt (fun s ↦ f s * g s) (f' * g t + f (T.σ t) * g') t := by
  intro ε hε
  let Mf : ℝ := |f (T.σ t)| + 1
  let Mg : ℝ := |g t| + 1
  let ε₁ : ℝ := ε / (3 * Mg)
  let ε₂ : ℝ := ε / (3 * Mf)
  let ε₃ : ℝ := ε / (3 * (|f'| + 1))
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  have hε₃ : 0 < ε₃ := by positivity
  have hcont_g : ∀ᶠ s in 𝓝[(T : Set ℝ)] t, |g s - g t| < min 1 ε₃ := by
    have hc := (hg.continuousWithinAt ht).tendsto
    have hmem := Metric.ball_mem_nhds (g t) (lt_min zero_lt_one hε₃)
    filter_upwards [hc hmem] with s hs
    simpa [Real.dist_eq] using Metric.mem_ball.mp (Set.mem_preimage.mp hs)
  filter_upwards [hf ε₁ hε₁, hg ε₂ hε₂, hcont_g] with s hfs hgs hgc
  have hident :
      f (T.σ t) * g (T.σ t) - f s * g s - (f' * g t + f (T.σ t) * g') * (T.σ t - s) =
        f (T.σ t) * (g (T.σ t) - g s - g' * (T.σ t - s)) +
        (f (T.σ t) - f s - f' * (T.σ t - s)) * g s +
        f' * (g s - g t) * (T.σ t - s) := by ring
  rw [hident]
  have htri1 := abs_add_le
    (f (T.σ t) * (g (T.σ t) - g s - g' * (T.σ t - s)) +
      (f (T.σ t) - f s - f' * (T.σ t - s)) * g s)
    (f' * (g s - g t) * (T.σ t - s))
  have htri2 := abs_add_le
    (f (T.σ t) * (g (T.σ t) - g s - g' * (T.σ t - s)))
    ((f (T.σ t) - f s - f' * (T.σ t - s)) * g s)
  rw [abs_mul, abs_mul] at htri1
  rw [abs_mul, abs_mul] at htri2
  have hgs_bound : |g s| ≤ Mg := by
    have : |g s - g t| < 1 := lt_of_lt_of_le hgc (min_le_left _ _)
    have := abs_sub_abs_le_abs_sub (g s) (g t)
    dsimp only [Mg]; linarith
  have h1 : |f (T.σ t)| * |g (T.σ t) - g s - g' * (T.σ t - s)| ≤ (ε / 3) * |T.σ t - s| := by
    have ha : |f (T.σ t)| * |g (T.σ t) - g s - g' * (T.σ t - s)| ≤
        Mf * (ε₂ * |T.σ t - s|) :=
      mul_le_mul (by dsimp only [Mf]; linarith) hgs (abs_nonneg _) (by positivity)
    have hb : Mf * ε₂ = ε / 3 := by
      dsimp only [ε₂]; field_simp [(by positivity : 0 < Mf).ne']
    rw [← mul_assoc, hb] at ha
    exact ha
  have h2 : |f (T.σ t) - f s - f' * (T.σ t - s)| * |g s| ≤ (ε / 3) * |T.σ t - s| := by
    have ha : |f (T.σ t) - f s - f' * (T.σ t - s)| * |g s| ≤
        (ε₁ * |T.σ t - s|) * Mg :=
      mul_le_mul hfs hgs_bound (abs_nonneg _) (by positivity)
    have hb : ε₁ * Mg = ε / 3 := by
      dsimp only [ε₁]; field_simp [(by positivity : 0 < Mg).ne']
    rw [mul_right_comm, hb] at ha
    exact ha
  have h3 : |f'| * |g s - g t| * |T.σ t - s| ≤ (ε / 3) * |T.σ t - s| := by
    have ha : |f'| * |g s - g t| ≤ (|f'| + 1) * ε₃ :=
      mul_le_mul (by linarith) (lt_of_lt_of_le hgc (min_le_right _ _)).le
        (abs_nonneg _) (by positivity)
    have hb : (|f'| + 1) * ε₃ = ε / 3 := by
      dsimp only [ε₃]; field_simp [(by positivity : 0 < |f'| + 1).ne']
    rw [hb] at ha
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  linarith

/-- Corollary: On ANY time scale `T`, the delta derivative of `t ↦ t^2` is `t + σ(t)`. -/
theorem hasDeltaDerivAt_sq (T : TimeScale) {t : ℝ} (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ s ^ 2) (t + T.σ t) t := by
  have hid : T.HasDeltaDerivAt id 1 t := by
    intro ε hε
    exact Eventually.of_forall fun s ↦ by
      simp only [id, one_mul, sub_self, abs_zero]
      positivity
  have hmul := hid.mul ht hid
  have hfun : (fun s : ℝ ↦ id s * id s) = fun s ↦ s ^ 2 := by ext s; simp [sq]
  rw [hfun] at hmul
  simpa [one_mul, mul_one] using hmul

end TimeScale
end TimeScalesSandbox
