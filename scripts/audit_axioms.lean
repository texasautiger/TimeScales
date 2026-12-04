/-
Automated axiom audit for the core `TimeScales` library (Bohner & Peterson Ch. 1–2).
Run via: `lake env lean scripts/audit_axioms.lean`
-/
import TimeScales

-- Chapter 1.1: Basic time scale structure, jump operators, classification, countability
#print axioms TimeScale.le_sigma
#print axioms TimeScale.rho_le
#print axioms TimeScale.sigma_mem
#print axioms TimeScale.rho_mem
#print axioms TimeScale.mu_nonneg
#print axioms TimeScale.countable_rightScatteredSet
#print axioms TimeScale.countable_leftScatteredSet

-- Chapter 1.1 (Thm. 1.7): Time Scale Induction Principle
#print axioms TimeScale.induction_filter
#print axioms TimeScale.induction
#print axioms TimeScale.induction_Icc
#print axioms TimeScale.induction_left

-- Chapter 1.2 (Thms. 1.16, 1.20): Delta Derivative, Mean Value Inequality
#print axioms TimeScale.hasDeltaDerivAt_iff_hasDerivWithinAt
#print axioms TimeScale.HasDeltaDerivAt.apply_sigma
#print axioms TimeScale.hasDeltaDerivAt_iff_of_isRightScattered
#print axioms TimeScale.HasDeltaDerivAt.unique
#print axioms TimeScale.HasDeltaDerivAt.mul
#print axioms TimeScale.HasDeltaDerivAt.mul'
#print axioms TimeScale.HasDeltaDerivAt.inv
#print axioms TimeScale.HasDeltaDerivAt.div
#print axioms TimeScale.continuousOn_of_hasDeltaDerivAt
#print axioms TimeScale.norm_sub_le_of_hasDeltaDerivAt
#print axioms TimeScale.eq_of_hasDeltaDerivAt_zero

-- Chapter 1.3: Concrete Examples
#print axioms TimeScale.hasDeltaDerivAt_reals_iff
#print axioms TimeScale.hasDeltaDerivAt_integers
#print axioms TimeScale.hasDeltaDerivAt_hIntegers
#print axioms TimeScale.hasDeltaDerivAt_qNumbers
#print axioms TimeScale.isRightDense_qClosure_zero

-- Chapter 1.4: Regulated and rd-Continuous Functions
#print axioms TimeScale.isRdContinuous_mu
#print axioms TimeScale.isRdContinuous_sigma
#print axioms TimeScale.IsRdContinuous.sigmaComp
#print axioms TimeScale.IsRegulated.exists_norm_le_on_Icc
#print axioms TimeScale.IsRdContinuous.measurable_indicator

-- Chapter 1.4 (Thms. 1.74–1.77): Lebesgue Δ-Measure and Δ-Integral
#print axioms TimeScale.deltaMeasure_Ico
#print axioms TimeScale.IsRdContinuous.integrableOn_Ico
#print axioms TimeScale.hasDeltaDerivAt_deltaIntegral
#print axioms TimeScale.deltaIntegral_eq_sub_of_hasDeltaDerivAt
#print axioms TimeScale.deltaIntegral_mul_deriv_sigma
#print axioms TimeScale.deltaIntegral_mul_deriv
#print axioms TimeScale.reals_deltaIntegral_eq_intervalIntegral
#print axioms TimeScale.integers_deltaIntegral_eq_sum

-- Chapter 2.1–2.2: Regressive Group (ℛ, ⊕) and Positive Regressivity ℛ⁺
#print axioms TimeScale.Regressive.instAddCommGroup
#print axioms TimeScale.Regressive.posSubgroup

-- Chapter 2.2: Cylinder Transformation & Generalized Exponential e_p(t, t₀)
#print axioms TimeScale.tendsto_cylinder
#print axioms TimeScale.isRdContinuous_cylinder
#print axioms TimeScale.hasDeltaDerivAt_deltaExp
#print axioms TimeScale.eq_mul_deltaExp_of_hasDeltaDerivAt
#print axioms TimeScale.deltaExp_circlePlus
#print axioms TimeScale.deltaExp_circleMinus
#print axioms TimeScale.deltaExpReal_pos
#print axioms TimeScale.reals_deltaExp_const
#print axioms TimeScale.integers_deltaExp_const
#print axioms TimeScale.integers_deltaExp_const_zpow

-- Chapter 2.3–2.4 & 6.1: Variation of Constants & Gronwall's Inequality
#print axioms TimeScale.hasDeltaDerivAt_variationOfConstants
#print axioms TimeScale.eq_variationOfConstants_of_hasDeltaDerivAt
#print axioms TimeScale.hasDeltaDerivAt_variationOfConstantsAdjoint
#print axioms TimeScale.eq_variationOfConstantsAdjoint_of_hasDeltaDerivAt
#print axioms TimeScale.hasDeltaDerivAt_variationOfConstantsReal
#print axioms TimeScale.gronwall
#print axioms TimeScale.gronwall_const

-- Chapter 1.7 (Thm. 1.117, Exercise 1.118): differentiating parameter-dependent Δ-integrals
#print axioms TimeScale.hasDeltaDerivAt_deltaIntegral_fixed
#print axioms TimeScale.hasDeltaDerivAt_deltaIntegral_diag
#print axioms TimeScale.hasDeltaDerivAt_deltaIntegral_param
#print axioms TimeScale.hasDeltaDerivAt_deltaIntegral_param_left
#print axioms TimeScale.hasDeltaDerivAt_deltaIntegral_param_of_continuousWithinAt
#print axioms TimeScale.hasDeltaDerivAt_deltaIntegral_param_left_of_continuousWithinAt
