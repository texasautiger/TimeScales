/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Higher.Wronskian

/-!
# Derivatives of determinants (Bohner & Peterson, Exercise 5.106)

Exercise 5.106 asks for the derivatives of the determinants of

`(y₁, y₂; y₁^{ΔΔ}, y₂^{ΔΔ})`,  `V(y₁, y₂)`,  `(1, t, t²; t, 1, t; t², t, 1)`,  `V(y₁, y₂, y₃)`,

by Theorem 5.105 and by direct computation. Throughout, `Y j` is the chain of derivatives of
`y_j` (`Y j k = y_j^{Δ^k}`).

## Main statements

* `TimeScale.Systems.ex106_i`, `TimeScale.Systems.ex106_i_direct`: the first matrix.
* `TimeScale.Systems.ex106_ii`, `TimeScale.Systems.ex106_ii_direct`:
  `W(y₁, y₂)^Δ = y₁^σ y₂^{ΔΔ} - y₂^σ y₁^{ΔΔ}`.
* `TimeScale.Systems.ex106_iii`, `TimeScale.Systems.det_ex106_iii`: the determinant is
  `(1 - t²)²`, with `Δ`-derivative `(t + σ(t))(t² + σ(t)² - 2)` on any time scale.
* `TimeScale.Systems.ex106_iv`: `W(y₁, y₂, y₃)^Δ` (Corollary 5.107 with `m = 3`).
-/

@[expose] public section

open Matrix

namespace TimeScale.Systems

open TimeScale

variable {𝕂 : Type*} [RCLike 𝕂] {T : TimeScale}

/-! ### The first matrix -/

/-- The matrix `(y₁, y₂; y₁^{ΔΔ}, y₂^{ΔΔ})`. -/
def ex106Mat (Y : Fin 2 → ℕ → ℝ → 𝕂) (t : ℝ) : Matrix (Fin 2) (Fin 2) 𝕂 :=
  !![Y 0 0 t, Y 1 0 t; Y 0 2 t, Y 1 2 t]

/-- **Exercise 5.106**, first matrix, by Theorem 5.105:
`(det)^Δ = det(y₁^Δ, y₂^Δ; y₁^{ΔΔ}, y₂^{ΔΔ}) + det(y₁^σ, y₂^σ; y₁^{ΔΔΔ}, y₂^{ΔΔΔ})`. -/
theorem ex106_i {Y : Fin 2 → ℕ → ℝ → 𝕂} (hY : ∀ j, IsDeltaChain T (Y j) 3) {t : ℝ}
    (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (fun s ↦ (ex106Mat Y s).det)
      ((!![Y 0 1 t, Y 1 1 t; Y 0 2 t, Y 1 2 t] : Matrix (Fin 2) (Fin 2) 𝕂).det +
        (!![Y 0 0 (T.σ t), Y 1 0 (T.σ t); Y 0 3 t, Y 1 3 t] : Matrix (Fin 2) (Fin 2) 𝕂).det) t := by
  have hA : HasMDerivAt T (ex106Mat Y) !![Y 0 1 t, Y 1 1 t; Y 0 3 t, Y 1 3 t] t := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hY 0 0 (by norm_num) t ht
    · exact hY 1 0 (by norm_num) t ht
    · exact hY 0 2 (by norm_num) t ht
    · exact hY 1 2 (by norm_num) t ht
  convert hasDeltaDerivAt_det hA (T.kappa_subset ht) using 1
  rw [Fin.sum_univ_two]
  congr 2 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [detRowMat, ex106Mat]

/-- **Exercise 5.106**, first matrix, by direct computation:
`(y₁ y₂^{ΔΔ} - y₂ y₁^{ΔΔ})^Δ = y₁^Δ y₂^{ΔΔ} - y₂^Δ y₁^{ΔΔ} + y₁^σ y₂^{ΔΔΔ} - y₂^σ y₁^{ΔΔΔ}`. -/
theorem ex106_i_direct {Y : Fin 2 → ℕ → ℝ → 𝕂} (hY : ∀ j, IsDeltaChain T (Y j) 3) {t : ℝ}
    (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (fun s ↦ (ex106Mat Y s).det)
      (Y 0 1 t * Y 1 2 t - Y 1 1 t * Y 0 2 t +
        (Y 0 0 (T.σ t) * Y 1 3 t - Y 1 0 (T.σ t) * Y 0 3 t)) t := by
  convert ex106_i hY ht using 1
  simp [Matrix.det_fin_two]

/-! ### `V(y₁, y₂)` -/

/-- **Exercise 5.106**, `V(y₁, y₂)`, by Corollary 5.107. -/
theorem ex106_ii {Y : Fin 2 → ℕ → ℝ → 𝕂} (hY : ∀ j, IsDeltaChain T (Y j) 2) {t : ℝ}
    (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (wronskian 2 Y)
      (!![Y 0 0 (T.σ t), Y 1 0 (T.σ t); Y 0 2 t, Y 1 2 t] : Matrix (Fin 2) (Fin 2) 𝕂).det t := by
  convert hasDeltaDerivAt_wronskian (m := 1) hY ht using 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [wronskMat, Matrix.updateRow_apply]

/-- **Exercise 5.106**, `V(y₁, y₂)`, by direct computation:
`(y₁ y₂^Δ - y₂ y₁^Δ)^Δ = y₁^σ y₂^{ΔΔ} - y₂^σ y₁^{ΔΔ}`. -/
theorem ex106_ii_direct {Y : Fin 2 → ℕ → ℝ → 𝕂} (hY : ∀ j, IsDeltaChain T (Y j) 2) {t : ℝ}
    (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (fun s ↦ Y 0 0 s * Y 1 1 s - Y 1 0 s * Y 0 1 s)
      (Y 0 0 (T.σ t) * Y 1 2 t - Y 1 0 (T.σ t) * Y 0 2 t) t := by
  have htT := T.kappa_subset ht
  have h := ((hY 0 0 (by norm_num) t ht).mul (hY 1 1 (by norm_num) t ht) htT).sub
    ((hY 1 0 (by norm_num) t ht).mul (hY 0 1 (by norm_num) t ht) htT)
  convert h using 1
  ring

/-! ### The matrix `(1, t, t²; t, 1, t; t², t, 1)` -/

/-- The matrix `(1, t, t²; t, 1, t; t², t, 1)`. -/
def ex106Mat3 (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, t, t ^ 2; t, 1, t; t ^ 2, t, 1]

theorem det_ex106_iii (t : ℝ) : (ex106Mat3 t).det = (1 - t ^ 2) ^ 2 := by
  simp [ex106Mat3, Matrix.det_fin_three]; ring

/-- **Exercise 5.106**, the third matrix: on any time scale,
`(det)^Δ(t) = (t + σ(t))(t² + σ(t)² - 2)`. -/
theorem ex106_iii {t : ℝ} (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ (ex106Mat3 s).det)
      ((t + T.σ t) * (t ^ 2 + T.σ t ^ 2 - 2)) t := by
  have hf : T.HasDeltaDerivAt (fun s : ℝ ↦ 1 - s * s) (-(1 * t + T.σ t * 1)) t := by
    simpa using (hasDeltaDerivAt_const T (1 : ℝ) t).sub
      ((hasDeltaDerivAt_id T t).mul (hasDeltaDerivAt_id T t) ht)
  have h := hf.mul hf ht
  simp only [det_ex106_iii]
  convert h using 1
  · ext s; ring
  · ring

/-! ### `V(y₁, y₂, y₃)` -/

/-- **Exercise 5.106**, `V(y₁, y₂, y₃)`, by Corollary 5.107:
`W^Δ = det(y_j^σ; (y_j^Δ)^σ; y_j^{ΔΔΔ})`. -/
theorem ex106_iv {Y : Fin 3 → ℕ → ℝ → 𝕂} (hY : ∀ j, IsDeltaChain T (Y j) 3) {t : ℝ}
    (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (wronskian 3 Y)
      (!![Y 0 0 (T.σ t), Y 1 0 (T.σ t), Y 2 0 (T.σ t);
          Y 0 1 (T.σ t), Y 1 1 (T.σ t), Y 2 1 (T.σ t);
          Y 0 3 t, Y 1 3 t, Y 2 3 t] : Matrix (Fin 3) (Fin 3) 𝕂).det t := by
  convert hasDeltaDerivAt_wronskian (m := 2) hY ht using 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [wronskMat, Matrix.updateRow_apply]

end TimeScale.Systems
