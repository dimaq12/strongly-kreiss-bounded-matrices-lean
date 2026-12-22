import StrongKreissMatrices

-- StrongKreissCondition (22 declarations)
#print axioms StrongKreissMatrices.ResolventBound
#print axioms StrongKreissMatrices.ExpBound
#print axioms StrongKreissMatrices.ExpBound.mono
#print axioms StrongKreissMatrices.ExpBound.norm_one_le
#print axioms StrongKreissMatrices.ExpBound.smul
#print axioms StrongKreissMatrices.laplaceKernel
#print axioms StrongKreissMatrices.laplace
#print axioms StrongKreissMatrices.hasDerivAt_laplaceKernel
#print axioms StrongKreissMatrices.laplaceKernel_comm
#print axioms StrongKreissMatrices.continuous_laplaceKernel
#print axioms StrongKreissMatrices.norm_laplaceKernel_le
#print axioms StrongKreissMatrices.integrableOn_laplaceKernel
#print axioms StrongKreissMatrices.tendsto_laplaceKernel
#print axioms StrongKreissMatrices.laplace_mul
#print axioms StrongKreissMatrices.laplace_step
#print axioms StrongKreissMatrices.norm_laplace_pow_le
#print axioms StrongKreissMatrices.ExpBound.resolventBound
#print axioms StrongKreissMatrices.norm_pow_sub_pow_le
#print axioms StrongKreissMatrices.norm_exp_le_exp_norm
#print axioms StrongKreissMatrices.tendsto_one_add_smul_pow
#print axioms StrongKreissMatrices.ResolventBound.expBound
#print axioms StrongKreissMatrices.resolventBound_iff_expBound

-- HilbertConstantOne (16 declarations)
#print axioms StrongKreissMatrices.NumRadiusLeOne
#print axioms StrongKreissMatrices.NumRadiusLeOne.smul
#print axioms StrongKreissMatrices.numRadiusLeOne_of_re
#print axioms StrongKreissMatrices.pearcyVec
#print axioms StrongKreissMatrices.sum_pearcyVec
#print axioms StrongKreissMatrices.sub_apply_pearcyVec
#print axioms StrongKreissMatrices.re_inner_pow_le
#print axioms StrongKreissMatrices.NumRadiusLeOne.pow
#print axioms StrongKreissMatrices.NumRadiusLeOne.norm_le_two
#print axioms StrongKreissMatrices.hasDerivAt_exp_apply
#print axioms StrongKreissMatrices.ExpBound.numRadiusLeOne
#print axioms StrongKreissMatrices.NumRadiusLeOne.expBound
#print axioms StrongKreissMatrices.expBound_one_iff
#print axioms StrongKreissMatrices.norm_pow_le_two_of_expBound_one
#print axioms StrongKreissMatrices.twoNilpotent
#print axioms StrongKreissMatrices.twoNilpotent_sharp

-- UnimodularTower (17 declarations)
#print axioms StrongKreissMatrices.dampedExp
#print axioms StrongKreissMatrices.IsTower
#print axioms StrongKreissMatrices.IsTower.antitone
#print axioms StrongKreissMatrices.IsTower.sixth_of_lt
#print axioms StrongKreissMatrices.dampedExp_re_nonpos
#print axioms StrongKreissMatrices.norm_dampedExp_le_one
#print axioms StrongKreissMatrices.norm_dampedExp_sub_le
#print axioms StrongKreissMatrices.norm_dampedExp_le_of_far
#print axioms StrongKreissMatrices.IsTower.exists_index
#print axioms StrongKreissMatrices.tail_variation_le
#print axioms StrongKreissMatrices.towerAngle
#print axioms StrongKreissMatrices.towerPoint
#print axioms StrongKreissMatrices.norm_towerPoint
#print axioms StrongKreissMatrices.towerPoint_pow_self
#print axioms StrongKreissMatrices.towerPoint_pow
#print axioms StrongKreissMatrices.towerPoint_isTower
#print axioms StrongKreissMatrices.exists_tower

-- SummingBasis (23 declarations)
#print axioms StrongKreissMatrices.EllOne
#print axioms StrongKreissMatrices.coord
#print axioms StrongKreissMatrices.coord_fin
#print axioms StrongKreissMatrices.norm_eq_sum_coord
#print axioms StrongKreissMatrices.coord_add
#print axioms StrongKreissMatrices.coord_smul
#print axioms StrongKreissMatrices.summingValue
#print axioms StrongKreissMatrices.summingMul
#print axioms StrongKreissMatrices.coord_summingMul
#print axioms StrongKreissMatrices.ext_coord
#print axioms StrongKreissMatrices.summingMul_basis
#print axioms StrongKreissMatrices.sum_coord_summingMul
#print axioms StrongKreissMatrices.summingMul_mul
#print axioms StrongKreissMatrices.summingMul_one
#print axioms StrongKreissMatrices.summingMul_congr
#print axioms StrongKreissMatrices.summingMul_add
#print axioms StrongKreissMatrices.summingMul_smul
#print axioms StrongKreissMatrices.summingMul_pow
#print axioms StrongKreissMatrices.summingHom
#print axioms StrongKreissMatrices.exp_summingMul
#print axioms StrongKreissMatrices.norm_summingMul_le
#print axioms StrongKreissMatrices.le_norm_summingMul
#print axioms StrongKreissMatrices.ellOne_linear_growth

-- Renorming (11 declarations)
#print axioms StrongKreissMatrices.norm_orbit_le
#print axioms StrongKreissMatrices.orbitFun
#print axioms StrongKreissMatrices.orbitMap
#print axioms StrongKreissMatrices.orbitMap_apply
#print axioms StrongKreissMatrices.norm_le_orbitMap
#print axioms StrongKreissMatrices.norm_orbitMap_le
#print axioms StrongKreissMatrices.orbitMap_injective
#print axioms StrongKreissMatrices.norm_orbitMap_exp_le
#print axioms StrongKreissMatrices.exists_renorming
#print axioms StrongKreissMatrices.norm_le_mul_norm_conj
#print axioms StrongKreissMatrices.linear_growth_constant_one

-- BinomialCoefficients (14 declarations)
#print axioms StrongKreissMatrices.coef
#print axioms StrongKreissMatrices.coef_zero
#print axioms StrongKreissMatrices.coef_succ
#print axioms StrongKreissMatrices.coef_pos
#print axioms StrongKreissMatrices.coef_shift
#print axioms StrongKreissMatrices.coef_zero_param
#print axioms StrongKreissMatrices.sum_coef
#print axioms StrongKreissMatrices.coef_conv
#print axioms StrongKreissMatrices.coef_conv_range
#print axioms StrongKreissMatrices.coef_partial_conv
#print axioms StrongKreissMatrices.coef_eq_Gamma
#print axioms StrongKreissMatrices.sum_coef_div_le
#print axioms StrongKreissMatrices.Gamma_sq_le
#print axioms StrongKreissMatrices.sum_coef_sq_le

-- PrefixBound (12 declarations)
#print axioms StrongKreissMatrices.l2_norm_le_of_sq
#print axioms StrongKreissMatrices.schur_test
#print axioms StrongKreissMatrices.toep
#print axioms StrongKreissMatrices.toep_apply
#print axioms StrongKreissMatrices.prefixProj
#print axioms StrongKreissMatrices.toep_prefix_toep
#print axioms StrongKreissMatrices.prefixProj_self
#print axioms StrongKreissMatrices.toep_mul
#print axioms StrongKreissMatrices.toep_zero
#print axioms StrongKreissMatrices.prefix_entry
#print axioms StrongKreissMatrices.gamma_quotient_eq_tan
#print axioms StrongKreissMatrices.prefix_bound

-- BlockCalculus (34 declarations)
#print axioms StrongKreissMatrices.pos
#print axioms StrongKreissMatrices.pos_lt
#print axioms StrongKreissMatrices.basisMat
#print axioms StrongKreissMatrices.basisInv
#print axioms StrongKreissMatrices.toep_mul_neg
#print axioms StrongKreissMatrices.toep_neg_mul
#print axioms StrongKreissMatrices.basisMat_mul_basisInv
#print axioms StrongKreissMatrices.basisInv_mul_basisMat
#print axioms StrongKreissMatrices.blockCalc
#print axioms StrongKreissMatrices.blockCalc_mul
#print axioms StrongKreissMatrices.blockCalc_one
#print axioms StrongKreissMatrices.blockCalc_congr
#print axioms StrongKreissMatrices.eigProj
#print axioms StrongKreissMatrices.blockCalc_eq_sum
#print axioms StrongKreissMatrices.blockCalc_smul
#print axioms StrongKreissMatrices.blockCalc_add
#print axioms StrongKreissMatrices.blockCalc_mul_eigProj
#print axioms StrongKreissMatrices.exp_blockCalc
#print axioms StrongKreissMatrices.blockCalc_eq_fromBlocks
#print axioms StrongKreissMatrices.norm_mulVec_sq_le
#print axioms StrongKreissMatrices.norm_fromBlocks_diag_le
#print axioms StrongKreissMatrices.norm_fromBlocks_anti_le
#print axioms StrongKreissMatrices.norm_orthonormal_part_le
#print axioms StrongKreissMatrices.norm_conj_diagonal_sub_le
#print axioms StrongKreissMatrices.norm_rankOne_sub_le
#print axioms StrongKreissMatrices.toep_col_sq_le
#print axioms StrongKreissMatrices.toep_row_sq_le
#print axioms StrongKreissMatrices.norm_offDiagonal_sub_le
#print axioms StrongKreissMatrices.variation
#print axioms StrongKreissMatrices.variation_nonneg
#print axioms StrongKreissMatrices.sum_half_diff_le
#print axioms StrongKreissMatrices.sum_mean_diff_le
#print axioms StrongKreissMatrices.multiplier_constant
#print axioms StrongKreissMatrices.norm_blockCalc_le

-- AlternatingMultiplier (6 declarations)
#print axioms StrongKreissMatrices.coef_growth
#print axioms StrongKreissMatrices.sum_toep_entries
#print axioms StrongKreissMatrices.corner_sum_le
#print axioms StrongKreissMatrices.blockCalc_alternating
#print axioms StrongKreissMatrices.le_norm_blockCalc_alternating
#print axioms StrongKreissMatrices.blockCalc_pow

-- HilbertPolynomialGrowth (3 declarations)
#print axioms StrongKreissMatrices.hilbert_polynomial_growth
#print axioms StrongKreissMatrices.hilbert_growth_above_one
#print axioms StrongKreissMatrices.matrix_norm_pow_le_two

-- Variation (33 declarations)
#print axioms StrongKreissMatrices.y
#print axioms StrongKreissMatrices.y_succ
#print axioms StrongKreissMatrices.y_pos
#print axioms StrongKreissMatrices.y_le_succ
#print axioms StrongKreissMatrices.y_mono
#print axioms StrongKreissMatrices.two_le_y
#print axioms StrongKreissMatrices.five_le_y
#print axioms StrongKreissMatrices.pow_five_mul_le
#print axioms StrongKreissMatrices.mu
#print axioms StrongKreissMatrices.ev
#print axioms StrongKreissMatrices.mu_re
#print axioms StrongKreissMatrices.mu_im
#print axioms StrongKreissMatrices.mu_ne_zero
#print axioms StrongKreissMatrices.ev_mul_mu
#print axioms StrongKreissMatrices.norm_mu_sq
#print axioms StrongKreissMatrices.ev_re
#print axioms StrongKreissMatrices.y_le_norm_mu
#print axioms StrongKreissMatrices.norm_mu_sub
#print axioms StrongKreissMatrices.norm_ev_sub_le
#print axioms StrongKreissMatrices.variation_ev_le
#print axioms StrongKreissMatrices.norm_ev_le_one
#print axioms StrongKreissMatrices.variation_mu
#print axioms StrongKreissMatrices.norm_exp_sub_exp_le
#print axioms StrongKreissMatrices.shiftedExp
#print axioms StrongKreissMatrices.modulus
#print axioms StrongKreissMatrices.norm_shiftedExp
#print axioms StrongKreissMatrices.gap_nonneg
#print axioms StrongKreissMatrices.modulus_le_one
#print axioms StrongKreissMatrices.modulus_pos
#print axioms StrongKreissMatrices.norm_shiftedExp_sub_le_add
#print axioms StrongKreissMatrices.norm_shiftedExp_sub_le_lip
#print axioms StrongKreissMatrices.sum_modulus_le
#print axioms StrongKreissMatrices.variation_shiftedExp_le

-- InverseBlocks (10 declarations)
#print axioms StrongKreissMatrices.gen
#print axioms StrongKreissMatrices.genInv
#print axioms StrongKreissMatrices.gen_mul_genInv
#print axioms StrongKreissMatrices.genInv_mul_gen
#print axioms StrongKreissMatrices.exp_smul_blockCalc
#print axioms StrongKreissMatrices.norm_exp_gen_le
#print axioms StrongKreissMatrices.exp_pi_mu
#print axioms StrongKreissMatrices.y_parity
#print axioms StrongKreissMatrices.exp_pi_genInv
#print axioms StrongKreissMatrices.le_norm_exp_pi_genInv

-- CayleyBlocks (18 declarations)
#print axioms StrongKreissMatrices.KreissBound
#print axioms StrongKreissMatrices.ResolventBound.kreissBound
#print axioms StrongKreissMatrices.expBound_of_norm_pow_le
#print axioms StrongKreissMatrices.cayEv
#print axioms StrongKreissMatrices.mu_sub_ne_zero
#print axioms StrongKreissMatrices.norm_cayEv_le
#print axioms StrongKreissMatrices.chord_le_arctan
#print axioms StrongKreissMatrices.norm_inv_sub_inv_le
#print axioms StrongKreissMatrices.variation_resolvent_le
#print axioms StrongKreissMatrices.cayleyBlock
#print axioms StrongKreissMatrices.blockCalc_const
#print axioms StrongKreissMatrices.cayleyBlock_isCayley
#print axioms StrongKreissMatrices.sub_cayEv_ne_zero
#print axioms StrongKreissMatrices.resolvent_cayleyBlock
#print axioms StrongKreissMatrices.cayleyBlock_kreissBound
#print axioms StrongKreissMatrices.tendsto_resolvent_symbol
#print axioms StrongKreissMatrices.tendsto_blockCalc
#print axioms StrongKreissMatrices.cayley_strong_kreiss_growth
