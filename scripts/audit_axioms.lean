/-
Automated axiom audit for the core `TimeScales` library (Bohner & Peterson Ch. 1–4).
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
#print axioms TimeScale.hasDeltaDerivAt_sub_const_pow
#print axioms TimeScale.hasDeltaDerivAt_sub_const_zpow_neg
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
#print axioms TimeScale.hIntegers_deltaIntegral_eq_sum
#print axioms TimeScale.monotoneOn_of_deltaDeriv_nonneg

-- Chapter 1.5: Chain Rules and Substitution
#print axioms TimeScale.exists_hasDeltaDerivAt_comp
#print axioms TimeScale.hasDeltaDerivAt_comp
#print axioms TimeScale.sigma_eq_of_strictMonoOn_image
#print axioms TimeScale.HasDeltaDerivAt.comp_of_sigma
#print axioms TimeScale.hasDeltaDerivAt_inverse
#print axioms TimeScale.deltaIntegral_substitution

-- Chapter 2.1–2.2: Regressive Group (ℛ, ⊕) and Positive Regressivity ℛ⁺
#print axioms TimeScale.Regressive.instAddCommGroup
#print axioms TimeScale.Regressive.posSubgroup

-- Chapter 2.1: Hilger's complex plane
#print axioms TimeScale.hilgerPlaneAddCommGroup
#print axioms TimeScale.hilgerCylinderEquiv
#print axioms TimeScale.norm_hilgerPureIm_sq
#print axioms TimeScale.neg_hilgerSquare_hilgerPureIm
#print axioms TimeScale.hilgerSquare_neg
#print axioms TimeScale.one_add_mul_eq_div_hilgerSquare
#print axioms TimeScale.hilgerAdd_neg_eq_square_mul
#print axioms TimeScale.hilgerAdd_square_eq
#print axioms TimeScale.hilgerSquare_im_eq_zero_iff_axes
#print axioms TimeScale.hilger_decomp
#print axioms TimeScale.cylinder_hilgerAdd_mod
#print axioms TimeScale.tendsto_hilgerRe_zero
#print axioms TimeScale.tendsto_hilgerIm_zero
#print axioms TimeScale.tendsto_hilgerPureIm_zero

-- Chapter 2.2: Cylinder Transformation & Generalized Exponential e_p(t, t₀)
#print axioms TimeScale.tendsto_cylinder
#print axioms TimeScale.isRdContinuous_cylinder
#print axioms TimeScale.hasDeltaDerivAt_deltaExp
#print axioms TimeScale.eq_mul_deltaExp_of_hasDeltaDerivAt
#print axioms TimeScale.deltaExp_circlePlus
#print axioms TimeScale.deltaExp_circleMinus
#print axioms TimeScale.hasDeltaDerivAt_deltaExp_circleSub
#print axioms TimeScale.deltaIntegral_mul_deltaExp_second
#print axioms TimeScale.deltaExpReal_sigma
#print axioms TimeScale.deltaExpReal_pos
#print axioms TimeScale.deltaExpReal_mul_sigma_neg
#print axioms TimeScale.deltaExpReal_changes_sign
#print axioms TimeScale.reals_deltaExp_const
#print axioms TimeScale.integers_deltaExp_const
#print axioms TimeScale.integers_deltaExp_const_zpow

-- Chapter 2.3–2.4 & 6.1: Variation of Constants & Gronwall's Inequality
#print axioms TimeScale.hasDeltaDerivAt_variationOfConstants
#print axioms TimeScale.eq_variationOfConstants_of_hasDeltaDerivAt
#print axioms TimeScale.hasDeltaDerivAt_variationOfConstantsAdjoint
#print axioms TimeScale.eq_variationOfConstantsAdjoint_of_hasDeltaDerivAt
#print axioms TimeScale.L₁
#print axioms TimeScale.L₁Adjoint
#print axioms TimeScale.firstOrder_lagrange_identity
#print axioms TimeScale.firstOrder_lagrange_constant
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

-- Chapter 1.7 (Thms. 1.115, 1.119–1.120): Intermediate Value Theorem and L'Hôpital's rules
#print axioms TimeScale.leftLimitFilter
#print axioms TimeScale.atTopFilter
#print axioms TimeScale.leftLimitFilter_neBot
#print axioms TimeScale.eventually_mem_leftLimitFilter
#print axioms TimeScale.leftLimitFilter_cofinal
#print axioms TimeScale.atTopFilter_neBot
#print axioms TimeScale.eventually_mem_atTopFilter
#print axioms TimeScale.atTopFilter_cofinal
#print axioms TimeScale.intermediateValue
#print axioms TimeScale.lhopital_zero_zero_sandwich
#print axioms TimeScale.lhopital_zero_zero
#print axioms TimeScale.lhopital_infty_sandwich
#print axioms TimeScale.lhopital_infty
#print axioms TimeScale.lhopital_infty_lower
#print axioms TimeScale.lhopital_infty_atTop
#print axioms TimeScale.lhopital_infty_atBot

-- Chapter 1.6: Higher derivatives and generalized Taylor polynomials
#print axioms TimeScale.kappaN
#print axioms TimeScale.iterDeltaDeriv
#print axioms TimeScale.gPoly
#print axioms TimeScale.hPoly
#print axioms TimeScale.isRdContinuous_gPoly
#print axioms TimeScale.isRdContinuous_hPoly
#print axioms TimeScale.hasDeltaDerivAt_gPoly
#print axioms TimeScale.hasDeltaDerivAt_hPoly
#print axioms TimeScale.hasDeltaDerivAt_leibniz_one
#print axioms TimeScale.taylor_via_gPoly_one
#print axioms TimeScale.taylor_via_hPoly_one

-- Chapter 3
#print axioms BPCh3.annihilator_comm
#print axioms BPCh3.annihilate_deltaExp
#print axioms BPCh3.annihilate_sinΔ_cosΔ
#print axioms BPCh3.eulerCauchy_fundamental
#print axioms BPCh3.eulerCauchy_double_root
#print axioms BPCh3.factored_form
#print axioms BPCh3.factored_form_const
#print axioms BPCh3.general_solution_angleSq
#print axioms BPCh3.isRegressiveEq_const_iff
#print axioms BPCh3.fundamental_deltaExp
#print axioms BPCh3.hasDeltaDerivAt_coshΔ
#print axioms BPCh3.coshΔ_sq_sub_sinhΔ_sq
#print axioms BPCh3.isSolution_coshΔ
#print axioms BPCh3.fundamental_coshΔ_sinhΔ
#print axioms BPCh3.fundamental_coshΔ_mul_deltaExp
#print axioms BPCh3.hasDeltaDerivAt_cosΔ
#print axioms BPCh3.cosΔ_sq_add_sinΔ_sq
#print axioms BPCh3.fundamental_cosΔ_sinΔ
#print axioms BPCh3.fundamental_cosΔ_mul_deltaExp
#print axioms BPCh3.pospisil_lemma
#print axioms BPCh3.pospisil_solutions
#print axioms BPCh3.hasDeltaDerivAt_chΔ
#print axioms BPCh3.chΔ_sq_sub_shΔ_sq
#print axioms BPCh3.pospisil_ivp
#print axioms BPCh3.fundamental_deltaExp_circleMinus
#print axioms BPCh3.hasDeltaDerivAt_cΔ
#print axioms BPCh3.cΔ_sq_add_sΔ_sq
#print axioms BPCh3.HasLaplace.linear
#print axioms BPCh3.deltaExp_circleMinus_sigma
#print axioms BPCh3.hasLaplace_one
#print axioms BPCh3.HasLaplace.deltaDeriv
#print axioms BPCh3.HasLaplace.deltaDeriv_two
#print axioms BPCh3.HasLaplace.deltaIntegral
#print axioms BPCh3.hasLaplace_taylorMono
#print axioms BPCh3.hasLaplace_deltaExp
#print axioms BPCh3.shifting
#print axioms BPCh3.hasLaplace_conv
#print axioms BPCh3.conv_comm
#print axioms BPCh3.conv_deltaExp_deltaExp
#print axioms BPCh3.conv_deltaExp_self
#print axioms BPCh3.conv_deltaExp_taylorMono
#print axioms BPCh3.conv_deltaExp_sinΔ
#print axioms BPCh3.conv_deltaExp_cosΔ
#print axioms BPCh3.conv_sinΔ_sinΔ
#print axioms BPCh3.conv_cosΔ_cosΔ
#print axioms BPCh3.conv_sinΔ_cosΔ
#print axioms BPCh3.conv_sinΔ_self
#print axioms BPCh3.conv_cosΔ_self
#print axioms BPCh3.isSolutionSigma_deltaExp_of_riccati
#print axioms BPCh3.ivp_solution_of_riccati
#print axioms BPCh3.fundamental_reductionOfOrder
#print axioms BPCh3.reals_reductionOfOrder
#print axioms BPCh3.integers_reductionOfOrder
#print axioms BPCh3.L2_linear_comb
#print axioms BPCh3.IsSolution.linear_comb
#print axioms BPCh3.IsSolution.add_homogeneous
#print axioms BPCh3.IsSolution.eq_of_initial
#print axioms BPCh3.hasDeltaDerivAt_taylorMono
#print axioms BPCh3.variationOfParameters
#print axioms BPCh3.wronskian_eq_div_mu
#print axioms BPCh3.IsFundamentalSystem.general_solution
#print axioms BPCh3.IsFundamentalSystem.ivp_solution
#print axioms BPCh3.wronskian_eq_sigma
#print axioms BPCh3.hasDeltaDerivAt_wronskian
#print axioms BPCh3.hasDeltaDerivAt_wronskian_of_isSolution
#print axioms BPCh3.abel
#print axioms BPCh3.isSolutionSigma_iff
#print axioms BPCh3.isSolution_iff_isSolutionSigma
#print axioms BPCh3.abel_sigma
#print axioms BPCh3.wronskian_const
#print axioms BPCh3.conv_sinΔ_taylorMono
#print axioms BPCh3.conv_cosΔ_taylorMono
#print axioms TimeScale.hasDeltaDerivAt_deltaIntegral_fixed
#print axioms TimeScale.hasDeltaDerivAt_deltaIntegral_diag
#print axioms TimeScale.hasDeltaDerivAt_deltaIntegral_param
#print axioms TimeScale.hasDeltaDerivAt_deltaIntegral_param_left
#print axioms TimeScale.hasDeltaDerivAt_deltaIntegral_param_of_continuousWithinAt
#print axioms TimeScale.hasDeltaDerivAt_deltaIntegral_param_left_of_continuousWithinAt
#print axioms BPCh3.norm_taylorMono_le
#print axioms BPCh3.norm_taylorMono_sub_le
#print axioms BPCh3.exists_lipschitz_taylorMono_right
#print axioms BPCh3.continuousOn_taylorMono_right
#print axioms BPCh3.isRdContinuous_taylorMono_sigma
#print axioms BPCh3.hasDeltaDerivAt_conv_taylorMono_succ
#print axioms BPCh3.conv_taylorMono_succ_eq
#print axioms BPCh3.hasLaplace_conv_taylorMono
#print axioms BPCh3.conv_taylorMono_taylorMono
#print axioms BPCh3.conv_taylorMono_deltaExp
#print axioms BPCh3.hasLaplace_conv_exp
#print axioms BPCh3.conv_comm_exp

-- Chapter 4
#print axioms BPCh4.IsInD.linear_comb
#print axioms BPCh4.L_linear_comb
#print axioms BPCh4.IsSolution.linear_comb
#print axioms BPCh4.IsSolution.sub
#print axioms BPCh4.IsSolution.add_homogeneous
#print axioms BPCh4.IsSolution.isSolutionOn
#print axioms BPCh4.IsSolution.eq_of_initial
#print axioms BPCh4.exists_isSolution
#print axioms BPCh4.IsSolutionOn.eq_of_initial
#print axioms BPCh4.existsUnique_isSolution
#print axioms BPCh4.one_add_mu_mul_selfAdjointCoeff
#print axioms BPCh4.isRegressive_selfAdjointCoeff
#print axioms BPCh4.selfAdjoint_form
#print axioms BPCh4.deltaExpReal_sigma_selfAdjointCoeff
#print axioms BPCh4.selfAdjoint_form_sigma
#print axioms BPCh4.sq_add_quasiDeriv_sq_pos
#print axioms BPCh4.exists_prufer
#print axioms BPCh4.prufer
#print axioms BPCh4.wronskian_eq_sigma
#print axioms BPCh4.lagrangeBracket_eq
#print axioms BPCh4.lagrange_identity
#print axioms BPCh4.abel
#print axioms BPCh4.lagrangeBracket_const
#print axioms BPCh4.wronskian_eq_zero_or_ne_zero
#print axioms BPCh4.IsSolution.eq_linear_comb
#print axioms BPCh4.green_identity
#print axioms BPCh4.isCauchyFunction_cauchyFormula
#print axioms BPCh4.IsCauchyFunction.unique
#print axioms BPCh4.IsCauchyFunction.eq_cauchyFormula
#print axioms BPCh4.exists_isCauchyFunction
#print axioms BPCh4.isCauchyFunction_integral_inv
#print axioms BPCh4.isCauchyFunction_sub_sigma
#print axioms BPCh4.fundamental_integral_inv
#print axioms BPCh4.variationOfConstants
#print axioms BPCh4.comparison_ivp
#print axioms BPCh4.principal_solution_pos
#print axioms BPCh4.p_add_mu_mul_riccatiSubst
#print axioms BPCh4.riccati_of_no_genZero
#print axioms BPCh4.p_add_mu_mul_pos_of_no_genZero
#print axioms BPCh4.exists_pos_solution_iff_riccati
#print axioms BPCh4.L_eq_sigma_mul_riccati
#print axioms BPCh4.exists_pos_solution_of_not_oscillatory
#print axioms BPCh4.wintner
#print axioms BPCh4.oscillatory_of_integral_ge
#print axioms BPCh4.integral_lt_of_not_oscillatory
#print axioms BPCh4.oscillatory_of_seq
#print axioms BPCh4.oscillatory_of_seq_mu
#print axioms BPCh4.exists_pos_of_disconjugate
#print axioms BPCh4.disconjugate_of_pos
#print axioms BPCh4.disconjugate_iff_exists_pos
#print axioms BPCh4.picone
#print axioms BPCh4.quadFunctional_cutoff
#print axioms BPCh4.jacobi
#print axioms BPCh4.disconjugate_q_zero
#print axioms BPCh4.polya_factorization
#print axioms BPCh4.polya_factorization_pos
#print axioms BPCh4.trench_factorization
#print axioms BPCh4.exists_recessive
#print axioms BPCh4.leighton_wintner
#print axioms BPCh4.bvp_existsUnique
#print axioms BPCh4.hasOnlyTrivial_q_zero_iff
#print axioms BPCh4.isGreenFunction_greenFun
#print axioms BPCh4.greenFun_jump
#print axioms BPCh4.L_greenFun_isolated
#print axioms BPCh4.isGreenFunction_phi_psi
#print axioms BPCh4.green_symm
#print axioms BPCh4.isGreenFunction_conjugate
#print axioms BPCh4.isGreenFunction_conjugate_q_zero
#print axioms BPCh4.isGreenFunction_conjugate_one
#print axioms BPCh4.greenFun_conjugate_neg
#print axioms BPCh4.comparison_conjugate
#print axioms BPCh4.isGreenFunction_focal
#print axioms BPCh4.isGreenFunction_focal_q_zero
#print axioms BPCh4.isGreenFunction_focal_one
#print axioms BPCh4.comparison_focal
#print axioms BPCh4.periodic_existsUnique
#print axioms BPCh4.isGreenFunction_periodic
#print axioms BPCh4.SLProblem.rho_a_mem_kappa
#print axioms BPCh4.SLProblem.selfAdjointHyp
#print axioms BPCh4.SLProblem.sol_spec
#print axioms BPCh4.SLProblem.isEigenvalue_iff
#print axioms BPCh4.SLProblem.IsEigenfunction.eq_smul
#print axioms BPCh4.SLProblem.inner_sigma_eq_zero
#print axioms BPCh4.SLProblem.hasDerivAt_sol
#print axioms BPCh4.SLProblem.isolated
#print axioms BPCh4.SLProblem.zeroCount_limsup
#print axioms BPCh4.SLProblem.lemma_4_99_i
#print axioms BPCh4.SLProblem.lemma_4_99_ii
#print axioms BPCh4.SLProblem.lemma_4_99_iii
#print axioms BPCh4.SLProblem.lemma_4_99_iv
#print axioms BPCh4.SLProblem.lemma_4_99_v
#print axioms BPCh4.SLProblem.lemma_4_99_vi
#print axioms BPCh4.SLProblem.zeroCount_atBot
#print axioms BPCh4.SLProblem.charFun_atBot
#print axioms BPCh4.SLProblem.picone
#print axioms BPCh4.SLProblem.extended_picone
#print axioms BPCh4.SLProblem.zeroCount_eq
#print axioms BPCh4.SLProblem.dirichlet_le_rayleigh
#print axioms BPCh4.SLProblem.encard_dirichlet
#print axioms BPCh4.SLProblem.encard_robin
#print axioms BPCh4.SLProblem.encard_robin_top
#print axioms BPCh4.SLProblem.encard_eigenvalues
#print axioms BPCh4.SLProblem.finite_eigenvalues_le
#print axioms BPCh4.SLProblem.oscillation
#print axioms BPCh4.SLProblem.comparison
#print axioms BPCh4.SLProblem.rayleigh_principle
