/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TimeScales.Exponential

/-!
# Hilger's Complex Plane

This file formalizes Bohner and Peterson, *Dynamic Equations on Time Scales*,
Section 2.1.
-/

@[expose] public section

open Set Filter Topology

namespace TimeScale

/-- The Hilger complex plane `ℂ_h = {z | 1 + h z ≠ 0}`. -/
def hilgerPlane (h : ℝ) : Set ℂ :=
  {z | 1 + (h : ℂ) * z ≠ 0}

/-- The Hilger real axis; at `h = 0` this is the usual real axis. -/
def hilgerRealAxis (h : ℝ) : Set ℂ :=
  {z | z ∈ hilgerPlane h ∧ z.im = 0 ∧ (h = 0 ∨ z.re > -1 / h)}

/-- The Hilger alternating axis, empty when `h = 0`. -/
def hilgerAlternatingAxis (h : ℝ) : Set ℂ :=
  {z | z ∈ hilgerPlane h ∧ h ≠ 0 ∧ z.im = 0 ∧ z.re < -1 / h}

/-- The Hilger imaginary circle; at `h = 0` it is the imaginary axis. -/
def hilgerImaginaryCircle (h : ℝ) : Set ℂ :=
  {z | z ∈ hilgerPlane h ∧
    (if h = 0 then z.re = 0 else ‖z + (1 / (h : ℂ))‖ = 1 / h)}

/-- The Hilger real part. -/
noncomputable def hilgerRe (h : ℝ) (z : ℂ) : ℝ :=
  if h = 0 then z.re else (‖z * (h : ℂ) + 1‖ - 1) / h

/-- The Hilger imaginary part. -/
noncomputable def hilgerIm (h : ℝ) (z : ℂ) : ℝ :=
  if h = 0 then z.im else (z * (h : ℂ) + 1).arg / h

/-- The Hilger purely imaginary number. -/
noncomputable def hilgerPureIm (h ω : ℝ) : ℂ :=
  if h = 0 then Complex.I * ω else (Complex.exp (Complex.I * ω * h) - 1) / h

/-- Pointwise Hilger circle addition `z ⊕ₕ w`. -/
def hilgerAdd (h : ℝ) (z w : ℂ) : ℂ :=
  z + w + z * w * h

/-- Pointwise Hilger circle negation `⊖ₕ z`. -/
noncomputable def hilgerNeg (h : ℝ) (z : ℂ) : ℂ :=
  -z / (1 + z * h)

/-- Pointwise Hilger circle subtraction `z ⊖ₕ w`. -/
noncomputable def hilgerSub (h : ℝ) (z w : ℂ) : ℂ :=
  hilgerAdd h z (hilgerNeg h w)

/-- The generalized square `zᵠ = z² / (1 + zh)`. -/
noncomputable def hilgerSquare (h : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 / (1 + z * h)

/-- The image strip of the cylinder transformation. -/
noncomputable def hilgerCylinderStrip (h : ℝ) : Set ℂ :=
  if 0 < h then {z | -(Real.pi / h) < z.im ∧ z.im ≤ Real.pi / h} else Set.univ

/-- Inverse cylinder transformation, with the continuous-time value at `h = 0`. -/
noncomputable def hilgerCylinderInv (h : ℝ) (z : ℂ) : ℂ :=
  if h = 0 then z else (Complex.exp ((h : ℂ) * z) - 1) / (h : ℂ)

theorem hilgerCylinderInv_of_ne_zero {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    hilgerCylinderInv h z = (Complex.exp ((h : ℂ) * z) - 1) / (h : ℂ) := by
  simp [hilgerCylinderInv, hh]

theorem one_add_mul_hilgerCylinderInv (h : ℝ) (z : ℂ) :
    1 + (h : ℂ) * hilgerCylinderInv h z = Complex.exp ((h : ℂ) * z) := by
  by_cases hh : h = 0
  · simp [hilgerCylinderInv, hh]
  · rw [hilgerCylinderInv_of_ne_zero hh]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    rw [mul_div_cancel₀ _ hhC, add_sub_cancel]

theorem hilgerCylinderInv_mem_plane (h : ℝ) (z : ℂ) :
    hilgerCylinderInv h z ∈ hilgerPlane h := by
  change 1 + (h : ℂ) * hilgerCylinderInv h z ≠ 0
  rw [one_add_mul_hilgerCylinderInv]
  exact Complex.exp_ne_zero _

theorem hilgerCylinder_mem_strip {h : ℝ} (z : ℂ) :
    cylinder h z ∈ hilgerCylinderStrip h := by
  unfold hilgerCylinderStrip
  split_ifs with hh
  · rw [cylinder_of_ne_zero hh.ne']
    have him : (Complex.log (1 + (h : ℂ) * z) / (h : ℂ)).im =
        (1 + (h : ℂ) * z).arg / h := by
      rw [Complex.div_ofReal_im, Complex.log_im]
    change -(Real.pi / h) < (Complex.log (1 + (h : ℂ) * z) / (h : ℂ)).im ∧
      (Complex.log (1 + (h : ℂ) * z) / (h : ℂ)).im ≤ Real.pi / h
    rw [him]
    exact ⟨by simpa only [neg_div] using div_lt_div_of_pos_right (Complex.neg_pi_lt_arg _) hh,
      div_le_div_of_nonneg_right (Complex.arg_le_pi _) hh.le⟩
  · trivial

theorem hilgerCylinderInv_cylinder {h : ℝ} {z : ℂ}
    (hz : z ∈ hilgerPlane h) :
    hilgerCylinderInv h (cylinder h z) = z := by
  by_cases hh : h = 0
  · simp [hilgerCylinderInv, hh]
  · rw [hilgerCylinderInv_of_ne_zero hh, exp_mul_cylinder hz, add_sub_cancel_left]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    exact mul_div_cancel_left₀ z hhC

theorem hilgerCylinder_cylinderInv {h : ℝ} (hh : 0 ≤ h) {z : ℂ}
    (hz : z ∈ hilgerCylinderStrip h) :
    cylinder h (hilgerCylinderInv h z) = z := by
  rcases eq_or_lt_of_le hh with rfl | hpos
  · simp [hilgerCylinderInv]
  · rw [cylinder_of_ne_zero hpos.ne', one_add_mul_hilgerCylinderInv]
    unfold hilgerCylinderStrip at hz
    simp only [hpos, ↓reduceIte, mem_ofPred_eq] at hz
    have him1 : -Real.pi < ((h : ℂ) * z).im := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have h1 := (mul_lt_mul_iff_right₀ hpos).mpr hz.1
      rwa [mul_neg, mul_div_cancel₀ _ hpos.ne'] at h1
    have him2 : ((h : ℂ) * z).im ≤ Real.pi := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have h2 := (mul_le_mul_iff_right₀ hpos).mpr hz.2
      rwa [mul_div_cancel₀ _ hpos.ne'] at h2
    rw [Complex.log_exp him1 him2]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    exact mul_div_cancel_left₀ z hhC

/-- The cylinder transformation is a bijection from the Hilger plane to its image strip. -/
noncomputable def hilgerCylinderEquiv (h : ℝ) (hh : 0 ≤ h) :
    hilgerPlane h ≃ hilgerCylinderStrip h where
  toFun z := ⟨cylinder h z.1, hilgerCylinder_mem_strip z.1⟩
  invFun z := ⟨hilgerCylinderInv h z.1, hilgerCylinderInv_mem_plane h z.1⟩
  left_inv z := Subtype.ext (hilgerCylinderInv_cylinder z.2)
  right_inv z := Subtype.ext (hilgerCylinder_cylinderInv hh z.2)

@[simp]
theorem hilgerPlane_zero : hilgerPlane 0 = Set.univ := by
  ext z
  simp [hilgerPlane]

@[simp]
theorem hilgerAlternatingAxis_zero : hilgerAlternatingAxis 0 = ∅ := by
  ext z
  simp [hilgerAlternatingAxis]

@[simp]
theorem hilgerRealAxis_zero : hilgerRealAxis 0 = {z : ℂ | z.im = 0} := by
  ext z
  simp [hilgerRealAxis]

@[simp]
theorem hilgerImaginaryCircle_zero :
    hilgerImaginaryCircle 0 = {z : ℂ | z.re = 0} := by
  ext z
  simp [hilgerImaginaryCircle]

theorem hilgerRe_zero (z : ℂ) : hilgerRe 0 z = z.re := by
  simp [hilgerRe]

theorem hilgerIm_zero (z : ℂ) : hilgerIm 0 z = z.im := by
  simp [hilgerIm]

@[simp]
theorem hilgerPureIm_zero (ω : ℝ) :
    hilgerPureIm 0 ω = Complex.I * ω := by
  simp [hilgerPureIm]

/-- The explicit formula for `Reₕ(z)` when `h ≠ 0`. -/
theorem hilgerRe_of_ne_zero {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    hilgerRe h z = (‖z * (h : ℂ) + 1‖ - 1) / h := by
  simp [hilgerRe, hh]

/-- The explicit formula for `Imₕ(z)` when `h ≠ 0`. -/
theorem hilgerIm_of_ne_zero {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    hilgerIm h z = (z * (h : ℂ) + 1).arg / h := by
  simp [hilgerIm, hh]

/-- The exponential parameterization of the Hilger imaginary circle. -/
theorem hilgerPureIm_mem_hilgerPlane (h ω : ℝ) :
    hilgerPureIm h ω ∈ hilgerPlane h := by
  change 1 + (h : ℂ) * hilgerPureIm h ω ≠ 0
  by_cases hh : h = 0
  · simp [hilgerPureIm, hh]
  · rw [hilgerPureIm, if_neg hh]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    rw [show (h : ℂ) * ((Complex.exp (Complex.I * (ω : ℂ) * h) - 1) / h) =
      Complex.exp (Complex.I * (ω : ℂ) * h) - 1 by
        rw [mul_div_cancel₀ _ hhC]]
    rw [show 1 + (Complex.exp (Complex.I * (ω : ℂ) * h) - 1) =
      Complex.exp (Complex.I * (ω : ℂ) * h) by ring]
    exact Complex.exp_ne_zero _

/-- Arc-chord formula (Theorem 2.6). -/
theorem norm_hilgerPureIm_sq (h ω : ℝ) (hh : 0 < h) :
    ‖hilgerPureIm h ω‖ ^ 2 =
      (4 / h ^ 2) * Real.sin (ω * h / 2) ^ 2 := by
  rw [hilgerPureIm]
  simp only [if_neg hh.ne']
  have hnorm :
      ‖Complex.exp (Complex.I * ω * h) - 1‖ ^ 2 =
        4 * Real.sin (ω * h / 2) ^ 2 := by
    have hbase (x : ℝ) :
        ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 =
          4 * Real.sin (x / 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
      have hExpNorm :
          Complex.normSq (Complex.exp ((x : ℂ) * Complex.I)) = 1 := by
        rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
        simp
      have hExpRe :
          (Complex.exp ((x : ℂ) * Complex.I)).re = Real.cos x := by
        rw [Complex.exp_mul_I]
        simp only [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re,
          Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
          zero_mul, mul_zero, sub_zero, add_zero]
      simp [hExpNorm, hExpRe]
      have hdouble : 2 * (x / 2) = x := by ring
      have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
        rw [← hdouble, Real.cos_two_mul]
        have hhalf : 2 * (x / 2) / 2 = x / 2 := by ring
        rw [hhalf, Real.sin_sq]
        ring
      nlinarith
    have harg : Complex.I * (ω : ℂ) * (h : ℂ) = ((ω * h : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
    exact hbase (ω * h)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  rw [div_pow, hnorm]
  field_simp [ne_of_gt hh]

/-- The Hilger circle inverse is complex conjugation on the imaginary circle. -/
theorem hilgerNeg_eq_conj_of_mem_hilgerImaginaryCircle {h : ℝ} (hh : 0 < h)
    {z : ℂ} (hz : z ∈ hilgerImaginaryCircle h) :
    hilgerNeg h z = starRingEnd ℂ z := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hcircle : ‖z + 1 / (h : ℂ)‖ = 1 / h := by
    simpa [hilgerImaginaryCircle, hh.ne'] using hz.2
  have hfactor : 1 + z * h = (h : ℂ) * (z + 1 / (h : ℂ)) := by
    field_simp [hhC]
    ring
  have hnorm : ‖1 + z * h‖ = 1 := by
    rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
      hcircle]
    field_simp
  have hnormSq : Complex.normSq (1 + z * h) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hprod : (1 + z * h) * (1 + starRingEnd ℂ z * h) = 1 := by
    have h := Complex.mul_conj (1 + z * h)
    rw [hnormSq] at h
    simpa [star_add, star_mul, mul_comm, mul_left_comm, mul_assoc]
      using h
  have hlinear : z + starRingEnd ℂ z + z * starRingEnd ℂ z * h = 0 := by
    have hprod' : (h : ℂ) *
        (z + starRingEnd ℂ z + z * starRingEnd ℂ z * h) = 0 := by
      calc
        _ = (1 + z * h) * (1 + starRingEnd ℂ z * h) - 1 := by ring
        _ = 0 := by rw [hprod]; ring
    exact (mul_eq_zero.mp hprod').resolve_left hhC
  have hden : 1 + z * h ≠ 0 := by
    have hzPlane := hz.1
    change 1 + (h : ℂ) * z ≠ 0 at hzPlane
    simpa [mul_comm] using hzPlane
  unfold hilgerNeg
  rw [div_eq_iff hden]
  calc
    -z = starRingEnd ℂ z + z * starRingEnd ℂ z * h := by
      linear_combination -hlinear
    _ = starRingEnd ℂ z * (1 + z * h) := by ring

/-- Every Hilger purely imaginary number with positive step lies on the imaginary circle. -/
theorem hilgerPureIm_mem_hilgerImaginaryCircle (h ω : ℝ) (hh : 0 < h) :
    hilgerPureIm h ω ∈ hilgerImaginaryCircle h := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hz : hilgerPureIm h ω ∈ hilgerPlane h := hilgerPureIm_mem_hilgerPlane h ω
  refine ⟨hz, ?_⟩
  simp only [hilgerPureIm, if_neg hh.ne']
  have hcenter :
      (Complex.exp (Complex.I * (ω : ℂ) * h) - 1) / (h : ℂ) +
        1 / (h : ℂ) = Complex.exp (Complex.I * (ω : ℂ) * h) / (h : ℂ) := by
    field_simp [hhC]
    ring
  rw [hcenter, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  rw [Complex.norm_exp]
  simp [Complex.I_re, Complex.mul_re]

/-- The generalized square of a Hilger purely imaginary number. -/
theorem neg_hilgerSquare_hilgerPureIm (h ω : ℝ) (hh : 0 < h) :
    -hilgerSquare h (hilgerPureIm h ω) =
      (((4 / h ^ 2) * Real.sin (ω * h / 2) ^ 2 : ℝ) : ℂ) := by
  let z := hilgerPureIm h ω
  have hzCircle : z ∈ hilgerImaginaryCircle h := by
    simpa [z] using hilgerPureIm_mem_hilgerImaginaryCircle h ω hh
  have hzNeg : hilgerNeg h z = starRingEnd ℂ z :=
    hilgerNeg_eq_conj_of_mem_hilgerImaginaryCircle hh hzCircle
  have hsq : hilgerSquare h z = (-z) * hilgerNeg h z := by
    rw [hilgerSquare, hilgerNeg]
    field_simp [Complex.ofReal_ne_zero.mpr hh.ne']
  rw [show hilgerPureIm h ω = z by rfl, hsq, hzNeg]
  rw [show (-z) * starRingEnd ℂ z = -(z * starRingEnd ℂ z) by simp,
    Complex.mul_conj]
  rw [Complex.normSq_eq_norm_sq, norm_hilgerPureIm_sq h ω hh]
  simp

theorem one_add_mul_hilgerAdd (h : ℝ) (z w : ℂ) :
    1 + (h : ℂ) * hilgerAdd h z w =
      (1 + (h : ℂ) * z) * (1 + (h : ℂ) * w) := by
  unfold hilgerAdd
  ring

theorem hilgerAdd_mem_hilgerPlane {h : ℝ} {z w : ℂ}
    (hz : z ∈ hilgerPlane h) (hw : w ∈ hilgerPlane h) :
    hilgerAdd h z w ∈ hilgerPlane h := by
  change 1 + (h : ℂ) * hilgerAdd h z w ≠ 0
  rw [one_add_mul_hilgerAdd]
  change 1 + (h : ℂ) * z ≠ 0 at hz
  change 1 + (h : ℂ) * w ≠ 0 at hw
  exact mul_ne_zero hz hw

theorem hilgerNeg_mem_hilgerPlane {h : ℝ} {z : ℂ}
    (hz : z ∈ hilgerPlane h) : hilgerNeg h z ∈ hilgerPlane h := by
  change 1 + (h : ℂ) * hilgerNeg h z ≠ 0
  unfold hilgerNeg
  have hden : 1 + z * h ≠ 0 := by
    change 1 + (h : ℂ) * z ≠ 0 at hz
    simpa [mul_comm] using hz
  have hid : 1 + (h : ℂ) * (-z / (1 + z * h)) = (1 + z * h)⁻¹ := by
    have hden' : 1 + (h : ℂ) * z ≠ 0 := by simpa [mul_comm] using hden
    field_simp [hden, hden'] <;> ring
  rw [hid]
  exact inv_ne_zero hden

theorem hilgerAdd_assoc (h : ℝ) (z w v : ℂ) :
    hilgerAdd h (hilgerAdd h z w) v = hilgerAdd h z (hilgerAdd h w v) := by
  simp [hilgerAdd]
  ring

theorem hilgerAdd_comm (h : ℝ) (z w : ℂ) :
    hilgerAdd h z w = hilgerAdd h w z := by
  simp [hilgerAdd]
  ring

@[simp]
theorem hilgerAdd_zero (h : ℝ) (z : ℂ) : hilgerAdd h z 0 = z := by
  simp [hilgerAdd]

@[simp]
theorem hilgerZero_hilgerAdd (h : ℝ) (z : ℂ) : hilgerAdd h 0 z = z := by
  simp [hilgerAdd]

theorem hilgerAdd_hilgerNeg (h : ℝ) (z : ℂ) (hz : z ∈ hilgerPlane h) :
    hilgerAdd h z (hilgerNeg h z) = 0 := by
  unfold hilgerAdd hilgerNeg
  have hden : 1 + z * h ≠ 0 := by
    change 1 + (h : ℂ) * z ≠ 0 at hz
    simpa [mul_comm] using hz
  field_simp [hden]
  ring

theorem hilgerSub_eq (h : ℝ) (z w : ℂ) (hw : w ∈ hilgerPlane h) :
    hilgerSub h z w = (z - w) / (1 + w * h) := by
  unfold hilgerSub hilgerAdd hilgerNeg
  have hden : 1 + w * h ≠ 0 := by
    change 1 + (h : ℂ) * w ≠ 0 at hw
    simpa [mul_comm] using hw
  field_simp [hden]
  ring

theorem hilgerSquare_eq (h : ℝ) (z : ℂ) :
    hilgerSquare h z = z ^ 2 / (1 + z * h) := rfl

theorem hilgerSquare_neg (h : ℝ) (z : ℂ) (hz : z ∈ hilgerPlane h) :
    hilgerSquare h (hilgerNeg h z) = hilgerSquare h z := by
  unfold hilgerSquare hilgerNeg
  have hden : 1 + z * h ≠ 0 := by
    change 1 + (h : ℂ) * z ≠ 0 at hz
    simpa [mul_comm] using hz
  field_simp [hden]
  ring

theorem one_add_mul_eq_div_hilgerSquare {h : ℝ} {z : ℂ}
    (hz : z ∈ hilgerPlane h) (hz0 : z ≠ 0) :
    1 + z * h = z ^ 2 / hilgerSquare h z := by
  unfold hilgerSquare
  have hden : 1 + z * h ≠ 0 := by
    change 1 + (h : ℂ) * z ≠ 0 at hz
    simpa [mul_comm] using hz
  field_simp [hden, hz0]

theorem hilgerAdd_square_eq (h : ℝ) (z : ℂ) (hz : z ∈ hilgerPlane h) :
    hilgerAdd h z (hilgerSquare h z) = z + z ^ 2 := by
  unfold hilgerAdd hilgerSquare
  have hden : 1 + z * h ≠ 0 := by
    change 1 + (h : ℂ) * z ≠ 0 at hz
    simpa [mul_comm] using hz
  field_simp [hden]
  ring

theorem hilgerAdd_neg_eq_square_mul {h : ℝ} {z : ℂ}
    (hz : z ∈ hilgerPlane h) :
    z + hilgerNeg h z = hilgerSquare h z * h := by
  unfold hilgerNeg hilgerSquare
  have hden : 1 + z * h ≠ 0 := by
    change 1 + (h : ℂ) * z ≠ 0 at hz
    simpa [mul_comm] using hz
  field_simp [hden]
  ring

theorem hilgerSquare_im_zero_iff {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : z ∈ hilgerPlane h) :
    (hilgerSquare h z).im = 0 ↔
      z.im = 0 ∨ 2 * z.re + h * ‖z‖ ^ 2 = 0 := by
  have hden : 1 + z * (h : ℂ) ≠ 0 := by
    change 1 + (h : ℂ) * z ≠ 0 at hz
    simpa [mul_comm] using hz
  have hdenNorm : Complex.normSq (1 + z * (h : ℂ)) ≠ 0 :=
    (Complex.normSq_pos.mpr hden).ne'
  have hfactor :
      (z ^ 2).im * (1 + z * (h : ℂ)).re -
        (z ^ 2).re * (1 + z * (h : ℂ)).im =
          z.im * (2 * z.re + h * ‖z‖ ^ 2) := by
    have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
    simp only [pow_two] at hnorm ⊢
    rw [hnorm]
    ring
  rw [hilgerSquare, Complex.div_im]
  rw [← sub_div]
  constructor
  · intro hzero
    have hnum := (div_eq_zero_iff).mp hzero
    rcases hnum with hnum | hbad
    · rw [hfactor] at hnum
      rcases mul_eq_zero.mp hnum with him | hsq
      · exact Or.inl him
      · exact Or.inr hsq
    · exact False.elim (hdenNorm hbad)
  · rintro (hzIm | hzSq)
    · apply (div_eq_zero_iff).2
      exact Or.inl (by rw [hfactor]; simp [hzIm])
    · apply (div_eq_zero_iff).2
      exact Or.inl (by rw [hfactor]; simp [hzSq])

/-- The imaginary-circle condition is equivalent to the quadratic equation for its circle. -/
theorem mem_hilgerImaginaryCircle_iff {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : z ∈ hilgerPlane h) :
    z ∈ hilgerImaginaryCircle h ↔ 2 * z.re + h * ‖z‖ ^ 2 = 0 := by
  have hcenter : (1 / (h : ℂ)) = ((1 / h : ℝ) : ℂ) := by
    rw [one_div, ← Complex.ofReal_inv, one_div]
  have hnorm :
      ‖z + (1 / (h : ℂ))‖ ^ 2 =
        ‖z‖ ^ 2 + 2 * z.re / h + (1 / h) ^ 2 := by
    rw [hcenter, Complex.sq_norm, Complex.normSq_add, Complex.sq_norm,
      Complex.normSq_ofReal, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      mul_zero, sub_zero, add_zero, zero_add]
    ring
  have hrad : 0 < 1 / h := one_div_pos.mpr hh
  have hsquare :
      ‖z + (1 / (h : ℂ))‖ = 1 / h ↔
        ‖z + (1 / (h : ℂ))‖ ^ 2 = (1 / h) ^ 2 := by
    constructor
    · intro heq
      rw [heq]
    · intro heq
      have hnonneg : 0 ≤ ‖z + (1 / (h : ℂ))‖ := norm_nonneg _
      nlinarith
  have hcalc :
      ‖z + (1 / (h : ℂ))‖ ^ 2 = (1 / h) ^ 2 ↔
        2 * z.re + h * ‖z‖ ^ 2 = 0 := by
    rw [hnorm]
    constructor <;> intro heq
    · have hmul := congrArg (fun x : ℝ => x * h) heq
      field_simp [hh.ne'] at hmul
      nlinarith
    · have hmul := congrArg (fun x : ℝ => x * h) heq
      field_simp [hh.ne'] at hmul
      field_simp [hh.ne'] at heq ⊢
      nlinarith
  change z ∈ hilgerPlane h ∧
      (if h = 0 then z.re = 0 else ‖z + (1 / (h : ℂ))‖ = 1 / h) ↔ _
  simp only [hz, true_and, if_neg hh.ne']
  exact hsquare.trans hcalc

/-- The generalized square is real exactly on the three classical Hilger axes/circle. -/
theorem hilgerSquare_im_eq_zero_iff_axes {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : z ∈ hilgerPlane h) :
    (hilgerSquare h z).im = 0 ↔
      z ∈ hilgerRealAxis h ∪ hilgerAlternatingAxis h ∪ hilgerImaginaryCircle h := by
  rw [hilgerSquare_im_zero_iff hh hz]
  have hnot (hreal : z.im = 0) : z.re ≠ -1 / h := by
    intro heq
    change 1 + (h : ℂ) * z ≠ 0 at hz
    have hzeq : z = ((-1 / h : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [heq]
      · simpa [hreal]
    have hzero : 1 + (h : ℂ) * z = 0 := by
      rw [hzeq]
      push_cast
      field_simp [hh.ne']
      norm_num
    exact hz hzero
  constructor
  · rintro (hreal | hcircle)
    · rcases lt_or_gt_of_ne (hnot hreal) with hlt | hgt
      · left
        right
        simp [hilgerAlternatingAxis, hz, hh.ne', hreal, hlt]
      · left
        left
        simp [hilgerRealAxis, hz, hh.ne', hreal, hgt]
    · right
      exact (mem_hilgerImaginaryCircle_iff hh hz).mpr hcircle
  · intro hm
    rcases hm with (hm | hm) | hm
    · left
      have hreal : z.im = 0 := by
        dsimp [hilgerRealAxis] at hm
        exact hm.2.1
      exact hreal
    · left
      have hreal : z.im = 0 := by
        dsimp [hilgerAlternatingAxis] at hm
        exact hm.2.2.1
      exact hreal
    · right
      exact (mem_hilgerImaginaryCircle_iff hh hz).mp hm

/-- Zero in the Hilger plane. -/
noncomputable instance hilgerPlaneZero (h : ℝ) : Zero (↥(hilgerPlane h)) where
  zero := ⟨0, by change 1 + (h : ℂ) * 0 ≠ 0; simp⟩

/-- Circle addition on the Hilger plane. -/
noncomputable instance hilgerPlaneAdd (h : ℝ) : Add (↥(hilgerPlane h)) where
  add z w := ⟨hilgerAdd h z w, hilgerAdd_mem_hilgerPlane z.2 w.2⟩

/-- Circle negation on the Hilger plane. -/
noncomputable instance hilgerPlaneNeg (h : ℝ) : Neg (↥(hilgerPlane h)) where
  neg z := ⟨hilgerNeg h z, hilgerNeg_mem_hilgerPlane z.2⟩

/-- The Hilger plane is an abelian group under circle addition. -/
noncomputable instance hilgerPlaneAddCommGroup (h : ℝ) :
    AddCommGroup (↥(hilgerPlane h)) where
  add_assoc z w v := by
    apply Subtype.ext
    exact hilgerAdd_assoc h z w v
  zero_add z := by
    apply Subtype.ext
    exact hilgerZero_hilgerAdd h z
  add_zero z := by
    apply Subtype.ext
    exact hilgerAdd_zero h z
  add_comm z w := by
    apply Subtype.ext
    exact hilgerAdd_comm h z w
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel z := by
    apply Subtype.ext
    change hilgerAdd h (hilgerNeg h z.1) z.1 = 0
    rw [hilgerAdd_comm]
    exact hilgerAdd_hilgerNeg h z.1 z.2
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The real part of the cylinder coordinate. -/
noncomputable def hilgerGrowthRate (h : ℝ) (z : ℂ) : ℝ :=
  (cylinder h z).re

/-- The imaginary part of the cylinder coordinate. -/
noncomputable def hilgerFrequency (h : ℝ) (z : ℂ) : ℝ :=
  (cylinder h z).im

theorem hilgerGrowthRate_zero (z : ℂ) : hilgerGrowthRate 0 z = z.re := by
  simp [hilgerGrowthRate]

theorem hilgerFrequency_zero (z : ℂ) : hilgerFrequency 0 z = z.im := by
  simp [hilgerFrequency]

theorem hilgerGrowthRate_of_ne_zero {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    hilgerGrowthRate h z = Real.log ‖1 + (h : ℂ) * z‖ / h := by
  unfold hilgerGrowthRate
  rw [cylinder_of_ne_zero hh, Complex.div_ofReal_re, Complex.log_re]

theorem hilgerFrequency_of_ne_zero {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    hilgerFrequency h z = (1 + (h : ℂ) * z).arg / h := by
  unfold hilgerFrequency
  rw [cylinder_of_ne_zero hh, Complex.div_ofReal_im, Complex.log_im]

theorem hilgerIm_eq_hilgerFrequency (h : ℝ) (z : ℂ) :
    hilgerIm h z = hilgerFrequency h z := by
  by_cases hh : h = 0
  · simp [hilgerIm, hilgerFrequency, hh]
  · rw [hilgerIm_of_ne_zero hh, hilgerFrequency_of_ne_zero hh]
    rw [show z * (h : ℂ) + 1 = 1 + (h : ℂ) * z by ring]

theorem ofReal_hilgerRe (h : ℝ) {z : ℂ} (hz : z ∈ hilgerPlane h) :
    (hilgerRe h z : ℂ) = hilgerCylinderInv h (hilgerGrowthRate h z : ℂ) := by
  by_cases hh : h = 0
  · simp [hilgerRe, hilgerGrowthRate, hilgerCylinderInv, hh]
  · rw [hilgerRe_of_ne_zero hh z, hilgerCylinderInv_of_ne_zero hh]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    rw [show z * (h : ℂ) + 1 = 1 + (h : ℂ) * z by ring]
    have hmul :
        (h : ℂ) * (hilgerGrowthRate h z : ℂ) =
          (Real.log ‖1 + (h : ℂ) * z‖ : ℂ) := by
      rw [hilgerGrowthRate_of_ne_zero hh, Complex.ofReal_div, mul_div_cancel₀ _ hhC]
    rw [hmul, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hz)]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div]

theorem hilgerPureIm_eq_cylinderInv (h ω : ℝ) :
    hilgerPureIm h ω = hilgerCylinderInv h (Complex.I * ω) := by
  by_cases hh : h = 0
  · simp [hilgerPureIm, hilgerCylinderInv, hh]
  · rw [hilgerPureIm, if_neg hh, hilgerCylinderInv_of_ne_zero hh]
    have harg : Complex.I * (ω : ℂ) * (h : ℂ) =
        (h : ℂ) * (Complex.I * (ω : ℂ)) := by ring
    rw [harg]

theorem hilgerCylinderInv_add_cylinder {h : ℝ} {z w : ℂ}
    (hz : z ∈ hilgerPlane h) (hw : w ∈ hilgerPlane h) :
    hilgerCylinderInv h (cylinder h z + cylinder h w) = hilgerAdd h z w := by
  by_cases hh : h = 0
  · simp [hilgerCylinderInv, hilgerAdd, hh]
  · rw [hilgerCylinderInv_of_ne_zero hh, mul_add, Complex.exp_add,
      exp_mul_cylinder hz, exp_mul_cylinder hw]
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    unfold hilgerAdd
    field_simp [hhC]
    ring

/-- Every Hilger number is the circle sum of its Hilger real and purely imaginary parts. -/
theorem hilger_decomp {h : ℝ} (hh : 0 ≤ h) {z : ℂ}
    (hz : z ∈ hilgerPlane h) :
    z = hilgerAdd h (hilgerRe h z : ℂ) (hilgerPureIm h (hilgerIm h z)) := by
  rw [ofReal_hilgerRe h hz, hilgerPureIm_eq_cylinderInv]
  have hgrowth : (hilgerGrowthRate h z : ℂ) ∈ hilgerCylinderStrip h := by
    unfold hilgerCylinderStrip
    split_ifs with hpos
    · simp only [mem_setOf_eq, Complex.ofReal_im]
      have hbound : 0 < Real.pi / h := div_pos Real.pi_pos hpos
      exact ⟨by linarith, hbound.le⟩
    · simp
  have hfreq : Complex.I * hilgerIm h z ∈ hilgerCylinderStrip h := by
    rw [hilgerIm_eq_hilgerFrequency]
    have hmem := hilgerCylinder_mem_strip (h := h) z
    unfold hilgerCylinderStrip at hmem ⊢
    split_ifs with hpos
    · simp only [hpos, ↓reduceIte, mem_setOf_eq, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, one_mul, zero_add] at hmem ⊢
      exact hmem
    · simp
  rw [← hilgerCylinderInv_add_cylinder
      (hilgerCylinderInv_mem_plane h _) (hilgerCylinderInv_mem_plane h _),
    hilgerCylinder_cylinderInv hh hgrowth, hilgerCylinder_cylinderInv hh hfreq]
  have hsum : (hilgerGrowthRate h z : ℂ) + Complex.I * hilgerIm h z =
      cylinder h z := by
    rw [hilgerIm_eq_hilgerFrequency]
    apply Complex.ext <;> simp [hilgerGrowthRate, hilgerFrequency]
  rw [hsum, hilgerCylinderInv_cylinder hz]

/-- The Hilger real part converges to the ordinary real part as `h → 0+`. -/
theorem tendsto_hilgerRe_zero (z : ℂ) :
    Tendsto (fun h : ℝ => hilgerRe h z) (𝓝[>] 0) (𝓝 z.re) := by
  have hsq : ∀ h : ℝ, ‖1 + (h : ℂ) * z‖ ^ 2 - 1 =
      h * (2 * z.re + ‖z‖ ^ 2 * h) := by
    intro h
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im,
      Complex.mul_im, zero_add]
    ring
  have hlim :
      Tendsto (fun h : ℝ => (2 * z.re + ‖z‖ ^ 2 * h) / (‖1 + (h : ℂ) * z‖ + 1))
        (𝓝[>] 0) (𝓝 z.re) := by
    have hcontNum : ContinuousAt (fun h : ℝ => 2 * z.re + ‖z‖ ^ 2 * h) 0 := by fun_prop
    have hcontDen : ContinuousAt (fun h : ℝ => ‖1 + (h : ℂ) * z‖ + 1) 0 := by fun_prop
    have hdiv := hcontNum.div hcontDen (by norm_num)
    convert hdiv.tendsto.mono_left nhdsWithin_le_nhds using 1 <;> norm_num
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hden : ‖1 + (h : ℂ) * z‖ + 1 ≠ 0 := by positivity
  rw [hilgerRe_of_ne_zero hh.ne' z]
  have hnorm : ‖z * (h : ℂ) + 1‖ = ‖1 + (h : ℂ) * z‖ := by
    congr 1
    ring
  rw [hnorm]
  apply (div_eq_div_iff hden hh.ne').2
  have hdiff : (‖1 + (h : ℂ) * z‖ - 1) * (‖1 + (h : ℂ) * z‖ + 1) =
      ‖1 + (h : ℂ) * z‖ ^ 2 - 1 := by ring
  calc
    (2 * z.re + ‖z‖ ^ 2 * h) * h =
        h * (2 * z.re + ‖z‖ ^ 2 * h) := by ring
    _ = ‖1 + (h : ℂ) * z‖ ^ 2 - 1 := hsq h |>.symm
    _ = (‖1 + (h : ℂ) * z‖ - 1) * (‖1 + (h : ℂ) * z‖ + 1) :=
      hdiff.symm

/-- The Hilger imaginary part converges to the ordinary imaginary part as `h → 0+`. -/
theorem tendsto_hilgerIm_zero (z : ℂ) :
    Tendsto (fun h : ℝ => hilgerIm h z) (𝓝[>] 0) (𝓝 z.im) := by
  have hcyl : Tendsto (fun h : ℝ => cylinder h z) (𝓝[>] (0 : ℝ)) (𝓝 z) :=
    tendsto_cylinder (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
  have him := (Complex.continuous_im.tendsto z).comp hcyl
  refine him.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  change (cylinder h z).im = hilgerIm h z
  rw [hilgerIm_of_ne_zero hh.ne', cylinder_of_ne_zero hh.ne',
    Complex.div_ofReal_im, Complex.log_im]
  rw [show z * (h : ℂ) + 1 = 1 + (h : ℂ) * z by ring]

/-- The Hilger purely imaginary number converges to `iω` as `h → 0+`. -/
theorem tendsto_hilgerPureIm_zero (ω : ℝ) :
    Tendsto (fun h : ℝ => hilgerPureIm h ω) (𝓝[>] 0) (𝓝 (Complex.I * ω)) := by
  have hderiv : HasDerivAt
      (fun h : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (h : ℂ)))
      (Complex.I * (ω : ℂ)) 0 := by
    have hlinear : HasDerivAt
        (fun h : ℝ => Complex.I * (ω : ℂ) * (h : ℂ))
        (Complex.I * (ω : ℂ)) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
        (Complex.I * (ω : ℂ))
    simpa using hlinear.cexp
  have hsl := hderiv.tendsto_slope_zero_right
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [hilgerPureIm, if_neg hh.ne']
  simp only [zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv]
  ring

/-- The cylinder transformation is a homomorphism modulo its imaginary period. -/
theorem cylinder_hilgerAdd_mod {h : ℝ} (hh : 0 < h) {z w : ℂ}
    (hz : z ∈ hilgerPlane h) (hw : w ∈ hilgerPlane h) :
    ∃ k : ℤ, cylinder h (hilgerAdd h z w) =
      cylinder h z + cylinder h w +
        (k : ℂ) * (2 * Real.pi * Complex.I / (h : ℂ)) := by
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hexp : Complex.exp ((h : ℂ) * cylinder h (hilgerAdd h z w)) =
      Complex.exp ((h : ℂ) * (cylinder h z + cylinder h w)) := by
    calc
      Complex.exp ((h : ℂ) * cylinder h (hilgerAdd h z w)) =
          1 + (h : ℂ) * hilgerAdd h z w :=
        exp_mul_cylinder (by
          change 1 + (h : ℂ) * hilgerAdd h z w ≠ 0
          exact hilgerAdd_mem_hilgerPlane hz hw)
      _ = (1 + (h : ℂ) * z) * (1 + (h : ℂ) * w) :=
        one_add_mul_hilgerAdd h z w
      _ = Complex.exp ((h : ℂ) * cylinder h z) *
          Complex.exp ((h : ℂ) * cylinder h w) := by
        rw [exp_mul_cylinder hz, exp_mul_cylinder hw]
      _ = Complex.exp ((h : ℂ) * (cylinder h z + cylinder h w)) := by
        rw [mul_add, Complex.exp_add]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  refine ⟨k, ?_⟩
  have hdiv := congrArg (fun x : ℂ => x / (h : ℂ)) hk
  simp only [mul_div_cancel_left₀ _ hhC] at hdiv
  rw [hdiv, add_div, mul_div_cancel_left₀ _ hhC, mul_div_assoc]

end TimeScale
