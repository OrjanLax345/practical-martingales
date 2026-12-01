import PracticalMartingales

open PracticalMartingales

-- Phase 1 Core Theorems (45)
#print axioms expect_mul_condExp
#print axioms isMartingale_iff_condExp
#print axioms isSupermartingale_iff_condExp
#print axioms expect_stoppedValue_sub_initial
#print axioms optional_stopping_martingale
#print axioms optional_stopping_supermartingale
#print axioms expect_oneStepProbe_sub
#print axioms isMartingale_iff_optional_stopping
#print axioms isSupermartingale_iff_optional_stopping_pair
#print axioms snell_isSupermartingale
#print axioms expect_stoppedValue_le_expect_snell_zero
#print axioms expect_stoppedValue_optimalStoppingTime
#print axioms expect_lowerSnell_zero_le_expect_stoppedValue
#print axioms exists_minimizing_stoppingTime
#print axioms doobMartingale_isMartingale
#print axioms abs_expect_stoppedValue_sub_initial_le_drift
#print axioms expect_abs_doobDriftStep_eq_probe_diff
#print axioms totalPredictableDrift_le_n_mul_snell_range
#print axioms totalPredictableDrift_le_two_n_mul_eps
#print axioms exists_martingale_dist_le_drift
#print axioms partition_checklist_bound
#print axioms partition_checklist_bound_sharp
#print axioms partition_checklist_exact
#print axioms sharp_partition_sum_lemma
#print axioms sharp_partition_total_drift
#print axioms sharp_partition_checklist_gamma
#print axioms sharp_partition_checklist_osc
#print axioms sharp_markov_checklist_all_stopping
#print axioms totalPredictableDrift_le_two_n_sub_one_mul_eps
#print axioms abs_expect_stoppedValue_le_n_mul_oneStep
#print axioms snellMidpointMartingale_isMartingale
#print axioms snell_midpoint_martingale_upper
#print axioms snell_midpoint_martingale_lower
#print axioms clipped_l2_patching_descent
#print axioms no_small_checklist
#print axioms alternatingProcess_stopping_gap_le_one
#print axioms alternatingProcess_drift_eq_two_n
#print axioms sep_S1a_horizon2_hom_vs_markov
#print axioms sep_S1c_intervals_lt_markov
#print axioms sep_S1c_canonical_half
#print axioms sep_S2a_markov_hitting_trap
#print axioms sep_S2b_hom_and_1probe_lt_markov_and_2mem
#print axioms sep_S2c_markov_exact_collapse
#print axioms sep_thm4_trivial_F0_tight
#print axioms sep_thm4_one_sided_unbounded

-- Phase 2 Impossibility Theorems (Theorems 2A & 2B)
#print axioms canonicalTreeProcess_bounded
#print axioms canonicalTreeProcess_natural_rel_eq
#print axioms exists_boundary_point_ker
#print axioms polytope_no_small_checklist_exact
#print axioms walsh_parseval
#print axioms walsh_nonempty_sq_sum_le_quarter
#print axioms walsh_fourier_no_small_checklist_approx
#print axioms walsh_fourier_no_small_checklist_eps

-- Phase 2 Positive Theory Theorems (OP1 & OP2)
#print axioms supermartingale_total_condVar_le_sq
#print axioms martingaleOfTerminal_isMartingale
#print axioms martingale_terminal_pairing
#print axioms martingale_support_upper
#print axioms martingale_support_attained
#print axioms ttv_martingale_boosting_dichotomy
#print axioms dense_martingale_weak_duality
#print axioms dense_martingale_strong_duality
#print axioms example_B_blowup

-- Phase 2 OP3 Exact Linear Growth Rate Theorems (Theorems P2-1 & P2-2)
#print axioms snellMidpointPinned_isMartingale
#print axioms op3_snell_midpoint_dinf_upper
#print axioms op3_snell_midpoint_dinf_upper_gamma
#print axioms op3_snell_midpoint_dinf_pinned_upper
#print axioms op3_caterpillar_osc_lower
#print axioms op3_caterpillar_triv_lower
