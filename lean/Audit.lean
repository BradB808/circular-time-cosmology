import CircularTime

/-! Axiom audit of EVERY theorem in the library: each must depend only on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) — in particular never on `sorryAx`.
Regenerate with `lake env lean Audit.lean > AXIOM_AUDIT.txt`. -/

-- Geometry: 10 theorems
#print axioms CircularTime.Geometry.a2H_eq
#print axioms CircularTime.Geometry.integrand_measurable
#print axioms CircularTime.Geometry.conformal_period_tail_finite
#print axioms CircularTime.Geometry.conformal_period_tail_infinite
#print axioms CircularTime.Geometry.conformal_period_head_finite
#print axioms CircularTime.Geometry.tail_integrable_iff
#print axioms CircularTime.Geometry.deSitter_conformal
#print axioms CircularTime.Geometry.reciprocal_linear
#print axioms CircularTime.Geometry.linear_scale_is_radiation
#print axioms CircularTime.Geometry.proper_time_diverges

-- VacuumStress: 16 theorems
#print axioms CircularTime.Vacuum.trace_zero
#print axioms CircularTime.Vacuum.trace_zero_products
#print axioms CircularTime.Vacuum.zeta4_int
#print axioms CircularTime.Vacuum.zeta2_int
#print axioms CircularTime.Vacuum.unified_image_sum
#print axioms CircularTime.Vacuum.unified_phi_sq
#print axioms CircularTime.Vacuum.cylinder_energy_density
#print axioms CircularTime.Vacuum.cylinder_pressure
#print axioms CircularTime.Vacuum.cylinder_phi_sq
#print axioms CircularTime.Vacuum.cylinder_radiation_form
#print axioms CircularTime.Vacuum.thermal_energy_density
#print axioms CircularTime.Vacuum.thermal_pressure
#print axioms CircularTime.Vacuum.thermal_phi_sq
#print axioms CircularTime.Vacuum.casimir_energy_density
#print axioms CircularTime.Vacuum.casimir_zz
#print axioms CircularTime.Vacuum.casimir_xx

-- PointSplit: 5 theorems
#print axioms CircularTime.PointSplit.inner_deriv
#print axioms CircularTime.PointSplit.outer_deriv
#print axioms CircularTime.PointSplit.pointsplit_eq_theta
#print axioms CircularTime.PointSplit.box_inv_Q_eq_zero
#print axioms CircularTime.PointSplit.stress_xi_independent

-- StateTheorem: 18 theorems
#print axioms CircularTime.State.image_sum_eq_shell_sum
#print axioms CircularTime.State.image_sum_nonneg
#print axioms CircularTime.State.image_sum_nonneg_scaled
#print axioms CircularTime.State.image_strictly_timelike
#print axioms CircularTime.State.image_strictly_timelike_sharp
#print axioms CircularTime.State.self_image_timelike
#print axioms CircularTime.State.null_images_at_most_two
#print axioms CircularTime.State.image_gap
#print axioms CircularTime.State.image_gap_far
#print axioms CircularTime.State.wightman_images_summable
#print axioms CircularTime.State.image_terms_vanish
#print axioms CircularTime.State.image_sum_eq_local
#print axioms CircularTime.State.image_term_rescale
#print axioms CircularTime.State.image_sum_physical
#print axioms CircularTime.State.image_sum_physical_nonneg
#print axioms CircularTime.State.wightman_images_uniform_bound
#print axioms CircularTime.State.image_terms_vanish_sharp
#print axioms CircularTime.State.image_sum_eq_local_sharp

-- Seam: 29 theorems
#print axioms CircularTime.Seam.deviation_identity
#print axioms CircularTime.Seam.yB_pos
#print axioms CircularTime.Seam.hasDerivAt_yB
#print axioms CircularTime.Seam.bounce_density
#print axioms CircularTime.Seam.bounce_friedmann
#print axioms CircularTime.Seam.hasDerivAt_bounce_scale
#print axioms CircularTime.Seam.velocity_law
#print axioms CircularTime.Seam.HB_eq
#print axioms CircularTime.Seam.bounce_Hdot
#print axioms CircularTime.Seam.superinflation_iff
#print axioms CircularTime.Seam.Hdot_general
#print axioms CircularTime.Seam.seam_potential
#print axioms CircularTime.Seam.seam_halfwidth
#print axioms CircularTime.Seam.aeonMap_invariant
#print axioms CircularTime.Seam.aeonMap_fixed_iff
#print axioms CircularTime.Seam.aeonMap_fixed_iff_rpow
#print axioms CircularTime.Seam.aeonMap_from_reciprocal
#print axioms CircularTime.Seam.aeonMap_drift
#print axioms CircularTime.Seam.alpha_eq_one
#print axioms CircularTime.Seam.dilation_free_without_A3
#print axioms CircularTime.Seam.late_time_rate_pos_iff
#print axioms CircularTime.Seam.poch_ratio
#print axioms CircularTime.Seam.primitive_coeff
#print axioms CircularTime.Seam.hasDerivAt_primitive
#print axioms CircularTime.Seam.F_coeff_one
#print axioms CircularTime.Seam.F_coeff_two
#print axioms CircularTime.Seam.inverse_series
#print axioms CircularTime.Seam.deviation_law_classical
#print axioms CircularTime.Seam.C4_eq_neg_quarter_beta

-- Perturbations: 23 theorems
#print axioms CircularTime.Perturbations.hasDerivAt_hf
#print axioms CircularTime.Perturbations.hasDerivAt_hf'
#print axioms CircularTime.Perturbations.frozen_solves
#print axioms CircularTime.Perturbations.hasDerivAt_hd
#print axioms CircularTime.Perturbations.hasDerivAt_hd'
#print axioms CircularTime.Perturbations.decaying_solves
#print axioms CircularTime.Perturbations.frozen_solves_deriv
#print axioms CircularTime.Perturbations.frozen_data_at_zero
#print axioms CircularTime.Perturbations.decaying_data_at_zero
#print axioms CircularTime.Perturbations.frozen_tendsto_one
#print axioms CircularTime.Perturbations.hasDerivAt_j0k
#print axioms CircularTime.Perturbations.j0k_deriv_eq
#print axioms CircularTime.Perturbations.hasDerivAt_j0k'
#print axioms CircularTime.Perturbations.j0_solves
#print axioms CircularTime.Perturbations.j0_tendsto_one
#print axioms CircularTime.Perturbations.j0k_eq_sinc
#print axioms CircularTime.Perturbations.frobenius_deSitter
#print axioms CircularTime.Perturbations.frobenius_radiation
#print axioms CircularTime.Perturbations.frobenius_MP
#print axioms CircularTime.Perturbations.frobenius_TT
#print axioms CircularTime.Perturbations.exponent_difference_invariant
#print axioms CircularTime.Perturbations.sqrt33_ne_three
#print axioms CircularTime.Perturbations.MP_difference

-- Data: 7 theorems
#print axioms CircularTime.Data.GA_condition_alpha_one
#print axioms CircularTime.Data.unit_transfer_on_support
#print axioms CircularTime.Data.exact_selfSimilarity_excluded
#print axioms CircularTime.Data.crossover_cannot_rescue
#print axioms CircularTime.Data.compensation_requires_amplification
#print axioms CircularTime.Data.inherited_spectrum_fades
#print axioms CircularTime.Data.tensor_corollary

-- Recurrence: 45 theorems
#print axioms CircularTime.Recurrence.fixed_point_iff
#print axioms CircularTime.Recurrence.iterate_closed_form
#print axioms CircularTime.Recurrence.iterate_tendsto
#print axioms CircularTime.Recurrence.shift_mul
#print axioms CircularTime.Recurrence.shift_add
#print axioms CircularTime.Recurrence.bounded_sub
#print axioms CircularTime.Recurrence.eternal_zero_of_abs_lt_one
#print axioms CircularTime.Recurrence.eternal_zero_of_one_lt_abs
#print axioms CircularTime.Recurrence.eternal_eq_fixed
#print axioms CircularTime.Recurrence.eternal_contracting
#print axioms CircularTime.Recurrence.nat_mul_bounded
#print axioms CircularTime.Recurrence.eternal_unit
#print axioms CircularTime.Recurrence.eternal_amplifying
#print axioms CircularTime.Recurrence.eternal_deterministic_trivial
#print axioms CircularTime.Recurrence.periodic_loop
#print axioms CircularTime.Recurrence.periodic_loop_unit
#print axioms CircularTime.Recurrence.stationary_ge_fresh
#print axioms CircularTime.Recurrence.fresh_fraction
#print axioms CircularTime.Recurrence.attenuator_fixed_point
#print axioms CircularTime.Recurrence.required_noise
#print axioms CircularTime.Recurrence.quantum_excludes_exact
#print axioms CircularTime.Recurrence.lap_variance
#print axioms CircularTime.Recurrence.lap_covariance
#print axioms CircularTime.Recurrence.lap_correlation
#print axioms CircularTime.Recurrence.imprint_correlation
#print axioms CircularTime.Recurrence.single_valued_circle
#print axioms CircularTime.Recurrence.field_iterate
#print axioms CircularTime.Recurrence.norm_sq_sum_orthogonal
#print axioms CircularTime.Recurrence.periodic_field_closed_form
#print axioms CircularTime.Recurrence.periodic_classical_variance
#print axioms CircularTime.Recurrence.outer_mul_outer
#print axioms CircularTime.Recurrence.conj_conj
#print axioms CircularTime.Recurrence.rank_one_fixed_point
#print axioms CircularTime.Recurrence.rank_one_fixed_point_unique
#print axioms CircularTime.Recurrence.rank_one_eternal
#print axioms CircularTime.Recurrence.outer_transpose_mulVec
#print axioms CircularTime.Recurrence.conj_quadratic
#print axioms CircularTime.Recurrence.line_fixed
#print axioms CircularTime.Recurrence.fixed_state_unique
#print axioms CircularTime.Recurrence.no_fixed_state
#print axioms CircularTime.Recurrence.gaussian_char_continuous
#print axioms CircularTime.Recurrence.gaussian_char_fixed
#print axioms CircularTime.Recurrence.fixed_state_exists
#print axioms CircularTime.Recurrence.hw_projection
#print axioms CircularTime.Recurrence.noise_every_quadrature

-- Dilation: 49 theorems
#print axioms CircularTime.Dilation.check_radiation_eq_late
#print axioms CircularTime.Dilation.dilation_law
#print axioms CircularTime.Dilation.dilation_eq_one_iff
#print axioms CircularTime.Dilation.dilation_gt_one
#print axioms CircularTime.Dilation.conversion_floor
#print axioms CircularTime.Dilation.dilation_floor
#print axioms CircularTime.Dilation.w_dual_term
#print axioms CircularTime.Dilation.w_dual_exponent
#print axioms CircularTime.Dilation.w_dual_involution
#print axioms CircularTime.Dilation.bang_radiation_iff
#print axioms CircularTime.Dilation.decay_radiation_hasDerivAt
#print axioms CircularTime.Dilation.decay_radiation_zero
#print axioms CircularTime.Dilation.slow_decay_unbounded
#print axioms CircularTime.Dilation.fast_decay_tendsto
#print axioms CircularTime.Dilation.check_friedmann_iff
#print axioms CircularTime.Dilation.metric_on_uniform_density
#print axioms CircularTime.Dilation.zeta_check
#print axioms CircularTime.Dilation.zeta_frame_invariant
#print axioms CircularTime.Dilation.reciprocal_iff
#print axioms CircularTime.Dilation.reciprocal_frame_density
#print axioms CircularTime.Dilation.dilated_iterate
#print axioms CircularTime.Dilation.dilated_deterministic_trivial
#print axioms CircularTime.Dilation.dilated_chain_unique
#print axioms CircularTime.Dilation.dilated_chain_tsum
#print axioms CircularTime.Dilation.red_tilt_excludes
#print axioms CircularTime.Dilation.dilated_required_noise
#print axioms CircularTime.Dilation.thermal_entropy_dilation
#print axioms CircularTime.Dilation.entropy_recurs
#print axioms CircularTime.Dilation.arriving_entropy_le_thermal
#print axioms CircularTime.Dilation.ancestral_entropy_pos
#print axioms CircularTime.Dilation.ancestral_entropy_strictMono
#print axioms CircularTime.Dilation.ancestral_entropy_tendsto_zero
#print axioms CircularTime.Dilation.reheated_radiation
#print axioms CircularTime.Dilation.total_dilation
#print axioms CircularTime.Dilation.tod_continuation_term
#print axioms CircularTime.Dilation.dust_image_negative
#print axioms CircularTime.Dilation.simple_zero_iff
#print axioms CircularTime.Dilation.conformal_factor_deriv
#print axioms CircularTime.Dilation.second_law_floor
#print axioms CircularTime.Dilation.inheritance_bound
#print axioms CircularTime.Dilation.blue_source_plateau
#print axioms CircularTime.Dilation.anomalyPrimitive_hasDerivAt
#print axioms CircularTime.Dilation.anomaly_integral
#print axioms CircularTime.Dilation.bounce_hubble_cubed_integral
#print axioms CircularTime.Dilation.anomaly_push
#print axioms CircularTime.Dilation.dilated_eternal_iterate
#print axioms CircularTime.Dilation.dilated_eternal_stationary
#print axioms CircularTime.Dilation.ancestral_entropy_tendsto_atTop
#print axioms CircularTime.Dilation.bounce_hubble_odd

-- InflationStart: 21 theorems
#print axioms CircularTime.InflationStart.curvature_locking
#print axioms CircularTime.InflationStart.Fsol_hasDerivAt
#print axioms CircularTime.InflationStart.Fdot_hasDerivAt
#print axioms CircularTime.InflationStart.Hsol_hasDerivAt
#print axioms CircularTime.InflationStart.jordan_exact_solution
#print axioms CircularTime.InflationStart.einstein_turning_point
#print axioms CircularTime.InflationStart.turning_bound
#print axioms CircularTime.InflationStart.published_source_nonpos
#print axioms CircularTime.InflationStart.published_never_rises
#print axioms CircularTime.InflationStart.trace_attractor
#print axioms CircularTime.InflationStart.climb_rate
#print axioms CircularTime.InflationStart.dust_climb_rate
#print axioms CircularTime.InflationStart.kinetic_share_le
#print axioms CircularTime.InflationStart.kinetic_share_dust
#print axioms CircularTime.InflationStart.plasma_hold_bound
#print axioms CircularTime.InflationStart.hot_pull_ratio
#print axioms CircularTime.InflationStart.hot_pull_lt
#print axioms CircularTime.InflationStart.lqc_angle_friedmann
#print axioms CircularTime.InflationStart.lqc_angle_conservation
#print axioms CircularTime.InflationStart.lqc_angle_bounce_rate
#print axioms CircularTime.InflationStart.efolds_strictMonoOn
