import ComplexWeierstrass
import Lean.Util.CollectAxioms
import Lean.Compiler.Old
import Lean.Elab.Command

/-! Audit transitive axiom dependencies of the new code and the ported modules. -/
open Lean Elab Command in
set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut proofs : Nat := 0
  let mut newCount : Nat := 0
  let mut observed : Array Name := #[]
  for (name, info) in env.constants.toList do
    if !(`ComplexWeierstrass).isPrefixOf name && !(`Takagi).isPrefixOf name then continue
    if info.isUnsafe then
      -- The code generator emits a runtime companion for structural recursion.
      -- The safe, kernel-checked parent is included in this same dependency audit.
      match Compiler.isUnsafeRecName? name with
      | some parent =>
        if let some checked := env.find? parent then
          unless checked.isUnsafe do continue
      | none => pure ()
      throwError "unsafe project declaration: {name}"
    -- An opaque theorem can be exposed as an axiom-shaped public interface.
    -- collectAxioms consults the dependency record exported from its checked proof.
    count := count + 1
    if info.isTheorem then proofs := proofs + 1
    if (`ComplexWeierstrass).isPrefixOf name then newCount := newCount + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "unexpected axiom {ax} in {name}"
      unless observed.contains ax do observed := observed.push ax
  if newCount == 0 || count == newCount then throwError "incomplete namespace coverage"
  logInfo m!"Theorem declarations in scope: {proofs}."
  logInfo m!"Checked {count} declarations ({newCount} in ComplexWeierstrass). Transitive axioms: {observed}."

#print axioms ComplexWeierstrass.curve_eq_tsum
#print axioms ComplexWeierstrass.upper_bounds
#print axioms ComplexWeierstrass.graph_endpoint
#print axioms ComplexWeierstrass.graph_lower
#print axioms ComplexWeierstrass.conditional_dimension_sum
#print axioms ComplexWeierstrass.slab_pair
#print axioms ComplexWeierstrass.strict_gain
#print axioms ComplexWeierstrass.critical_escape
#print axioms ComplexWeierstrass.joint_dimension
#print axioms ComplexWeierstrass.curve_covers
#print axioms ComplexWeierstrass.local_upper
#print axioms ComplexWeierstrass.curve_range
#print axioms ComplexWeierstrass.projection_bounds
#print axioms ComplexWeierstrass.graph_endpoint_dimensions
#print axioms ComplexWeierstrass.critical_level_null
#print axioms ComplexWeierstrass.smooth_dimensions
#print axioms ComplexWeierstrass.theoremA_iff_two_inputs
#print axioms ComplexWeierstrass.Critical.sparse
#print axioms ComplexWeierstrass.Critical.contracts
#print axioms ComplexWeierstrass.critical_input
#print axioms ComplexWeierstrass.critical_dimensions
#print axioms ComplexWeierstrass.theoremA_iff_rough_graph
#print axioms ComplexWeierstrass.plus_graph_input
#print axioms ComplexWeierstrass.Slicing.conditional_slices
#print axioms ComplexWeierstrass.Slicing.transverse
#print axioms ComplexWeierstrass.Slicing.select_slice
#print axioms ComplexWeierstrass.Slicing.time_net
#print axioms ComplexWeierstrass.Slicing.FibreCover.time_mass
#print axioms ComplexWeierstrass.compact_section
#print axioms ComplexWeierstrass.theoremB_of_theoremA
#print axioms ComplexWeierstrass.both_iff_rough_graph

#print axioms ComplexWeierstrass.Transfer.count
#print axioms ComplexWeierstrass.Transfer.transfer
#print axioms ComplexWeierstrass.Transfer.scores
#print axioms ComplexWeierstrass.Transfer.main_of_simultaneous
#print axioms ComplexWeierstrass.Pair.pair_concentration
#print axioms ComplexWeierstrass.Pair.band
#print axioms ComplexWeierstrass.Pair.simultaneous
#print axioms ComplexWeierstrass.theoremA_transcendental
#print axioms ComplexWeierstrass.theoremB_transcendental
#print axioms ComplexWeierstrass.both_iff_algebraic

#print axioms ComplexWeierstrass.Transfer.scalar_anchor
#print axioms ComplexWeierstrass.Transfer.scalar_scores
#print axioms ComplexWeierstrass.Transfer.uniform_window
#print axioms ComplexWeierstrass.Transfer.zoom_scale
#print axioms ComplexWeierstrass.Transfer.common_strips
#print axioms ComplexWeierstrass.Transfer.common_measures
#print axioms ComplexWeierstrass.Transfer.StripBound.pair
#print axioms ComplexWeierstrass.Fibres.lift_density
#print axioms ComplexWeierstrass.Fibres.common_input
#print axioms ComplexWeierstrass.Fibres.frostman_mixtures
#print axioms ComplexWeierstrass.Fibres.bilateral_lower
#print axioms ComplexWeierstrass.Fibres.mixture_lower
#print axioms ComplexWeierstrass.Fibres.rate_lower
#print axioms ComplexWeierstrass.Fibres.vertical_dimension

#print axioms ComplexWeierstrass.Transfer.physical_window_stationarity
#print axioms ComplexWeierstrass.Transfer.stationary_decomposition_invariance
#print axioms ComplexWeierstrass.Transfer.stationary_passes
#print axioms ComplexWeierstrass.Transfer.finite_passes
#print axioms Takagi.good_window_progression
#print axioms ComplexWeierstrass.Transfer.chosen_count
#print axioms ComplexWeierstrass.Transfer.stationary_transfer
#print axioms ComplexWeierstrass.Transfer.main_of_stationary
#print axioms ComplexWeierstrass.Transfer.measurable_lower
#print axioms ComplexWeierstrass.Transfer.of_ergodic
#print axioms ComplexWeierstrass.Transfer.main_of_ergodic

#print axioms ComplexWeierstrass.Past.seed
#print axioms ComplexWeierstrass.Past.square_witness
#print axioms ComplexWeierstrass.Past.orthogonal
#print axioms ComplexWeierstrass.Past.variance
#print axioms ComplexWeierstrass.Past.coset
#print axioms ComplexWeierstrass.Past.average_test
#print axioms ComplexWeierstrass.Past.covariance
#print axioms ComplexWeierstrass.Past.diameter
#print axioms ComplexWeierstrass.Past.projected_deriv
#print axioms ComplexWeierstrass.Past.projected_covariance

#print axioms ComplexWeierstrass.Noise.scale.contraction
#print axioms ComplexWeierstrass.Noise.spread.gaussian
#print axioms ComplexWeierstrass.Noise.sum_probe
#print axioms ComplexWeierstrass.Noise.sum_soft
#print axioms ComplexWeierstrass.Noise.normalized_variance
#print axioms ComplexWeierstrass.Noise.relative
#print axioms ComplexWeierstrass.Noise.one_step
#print axioms ComplexWeierstrass.Noise.iterate
#print axioms ComplexWeierstrass.Noise.moment
#print axioms ComplexWeierstrass.Past.past_branching
#print axioms ComplexWeierstrass.Past.derivative_moment

#print axioms ComplexWeierstrass.Noise.gaussian_moment
#print axioms ComplexWeierstrass.Shear.far_estimate
#print axioms ComplexWeierstrass.Shear.rates
#print axioms ComplexWeierstrass.Shear.disintegrate_collision
#print axioms ComplexWeierstrass.Shear.averaged_rate
#print axioms ComplexWeierstrass.Shear.retained
#print axioms ComplexWeierstrass.Shear.cell_bound
#print axioms ComplexWeierstrass.Shear.gain_of_mean
#print axioms ComplexWeierstrass.Shear.gain
#print axioms ComplexWeierstrass.Shear.past_gain

#print axioms ComplexWeierstrass.Return.info_bounded
#print axioms ComplexWeierstrass.Return.density_fixed
#print axioms ComplexWeierstrass.Return.moving_centre
#print axioms ComplexWeierstrass.Return.ae_step
#print axioms ComplexWeierstrass.Return.zoom_mass
#print axioms ComplexWeierstrass.Return.telescope
#print axioms ComplexWeierstrass.Return.weighted_rate
#print axioms ComplexWeierstrass.Return.weighted_image
#print axioms ComplexWeierstrass.Return.exact_height
#print axioms ComplexWeierstrass.Return.origin_rate
#print axioms ComplexWeierstrass.Return.exact_origin

#print axioms ComplexWeierstrass.Return.rate_upper
#print axioms ComplexWeierstrass.Return.height_test
#print axioms ComplexWeierstrass.Return.exponent_bounds
#print axioms ComplexWeierstrass.Return.rate_iff_ergodic
#print axioms ComplexWeierstrass.Return.main_of_rate

#print axioms ComplexWeierstrass.Return.moving_limit
#print axioms ComplexWeierstrass.Return.iterated_zoom
#print axioms ComplexWeierstrass.Return.rectangle_zoom
#print axioms ComplexWeierstrass.Return.moving_rate
#print axioms ComplexWeierstrass.Return.rectangle_rate
#print axioms ComplexWeierstrass.Return.graph_rect
#print axioms ComplexWeierstrass.Return.graph_rate
#print axioms ComplexWeierstrass.Return.exact_graph

#print axioms ComplexWeierstrass.Noise.uniform_gaussian
#print axioms ComplexWeierstrass.Shear.single_scale
#print axioms ComplexWeierstrass.Past.vector_bounds
#print axioms ComplexWeierstrass.Past.vector_deriv
#print axioms ComplexWeierstrass.Past.taylor
#print axioms ComplexWeierstrass.Past.delayed_error
#print axioms ComplexWeierstrass.Past.match_bound
#print axioms ComplexWeierstrass.Past.nearPairs_measurable
#print axioms ComplexWeierstrass.Past.finite_gain

#print axioms ComplexWeierstrass.Past.large_ball_cover
#print axioms ComplexWeierstrass.Past.cover_pairs
#print axioms ComplexWeierstrass.Past.mass_forces_pairs
#print axioms ComplexWeierstrass.Past.local_pairs
#print axioms ComplexWeierstrass.Past.perturbation_size
#print axioms ComplexWeierstrass.Past.coarse_fine
#print axioms ComplexWeierstrass.Past.mass_gain

#print axioms ComplexWeierstrass.Past.atom_kernel
#print axioms ComplexWeierstrass.Past.rounded_kernel
#print axioms ComplexWeierstrass.Past.from_cover
#print axioms ComplexWeierstrass.Past.cover_gain
#print axioms ComplexWeierstrass.Past.time_cover
#print axioms ComplexWeierstrass.Past.coarse_time
#print axioms ComplexWeierstrass.Past.fine_box
#print axioms ComplexWeierstrass.Past.many_hits
#print axioms ComplexWeierstrass.Past.rectangle_gain
#print axioms ComplexWeierstrass.Past.select_cell
#print axioms ComplexWeierstrass.Past.finite_obstruction

#print axioms ComplexWeierstrass.Return.Decay.ball
#print axioms ComplexWeierstrass.Return.rectangle_decay
#print axioms ComplexWeierstrass.Past.shift_select
#print axioms ComplexWeierstrass.Past.select_checks
#print axioms ComplexWeierstrass.Past.dimension_tests
#print axioms ComplexWeierstrass.Past.no_drop
#print axioms ComplexWeierstrass.Past.nonunit_exponent
#print axioms ComplexWeierstrass.integral_inverse_of_p_one
#print axioms ComplexWeierstrass.rational_inverse_not_integral
#print axioms ComplexWeierstrass.graph_nonunit
#print axioms ComplexWeierstrass.graph_of_inverse
#print axioms ComplexWeierstrass.theoremA_of_inverse
#print axioms ComplexWeierstrass.theoremB_of_inverse
#print axioms ComplexWeierstrass.theoremA_rational
#print axioms ComplexWeierstrass.theoremB_rational
#print axioms ComplexWeierstrass.both_iff_reciprocal

#print axioms ComplexWeierstrass.Conjugate.one_iff
#print axioms ComplexWeierstrass.Conjugate.transverse
#print axioms ComplexWeierstrass.Conjugate.exists_transverse
#print axioms ComplexWeierstrass.Conjugate.orbit_preserving
#print axioms ComplexWeierstrass.Conjugate.shift_parameter
#print axioms ComplexWeierstrass.Past.past_perturbation
#print axioms ComplexWeierstrass.Past.exponent_of_perturbation

#print axioms ComplexWeierstrass.Conjugate.scalar_witness
#print axioms ComplexWeierstrass.Conjugate.slope_spread
#print axioms ComplexWeierstrass.Conjugate.branches
#print axioms ComplexWeierstrass.Conjugate.moments
#print axioms ComplexWeierstrass.Conjugate.delayed_error
#print axioms ComplexWeierstrass.Conjugate.perturbation
#print axioms ComplexWeierstrass.Conjugate.graph_fast
#print axioms ComplexWeierstrass.Conjugate.fast_of_low
#print axioms ComplexWeierstrass.both_iff_slow
#print axioms ComplexWeierstrass.theoremA_covered
#print axioms ComplexWeierstrass.theoremB_covered
#print axioms ComplexWeierstrass.theoremA_quadratic
#print axioms ComplexWeierstrass.theoremB_quadratic
#print axioms ComplexWeierstrass.theoremA_golden
#print axioms ComplexWeierstrass.theoremB_golden

#print axioms ComplexWeierstrass.Response.strip_window
#print axioms ComplexWeierstrass.Response.separated
#print axioms ComplexWeierstrass.Response.pair_bound
#print axioms ComplexWeierstrass.Response.gain_rates
#print axioms ComplexWeierstrass.Response.recover
#print axioms ComplexWeierstrass.Response.uniform_error
#print axioms ComplexWeierstrass.Response.columns_lower
#print axioms ComplexWeierstrass.Response.columns_covered
#print axioms ComplexWeierstrass.Response.cluster_mass
#print axioms ComplexWeierstrass.Response.tube_law
#print axioms ComplexWeierstrass.Response.columns_scale
#print axioms ComplexWeierstrass.Response.separated_tubes

#print axioms ComplexWeierstrass.Response.power_error

#print axioms ComplexWeierstrass.Response.sample_pairs
#print axioms ComplexWeierstrass.Response.valueAt_zoom
#print axioms ComplexWeierstrass.Response.approximation
#print axioms ComplexWeierstrass.Response.compare_pairs
#print axioms ComplexWeierstrass.Response.obstruction
#print axioms ComplexWeierstrass.Response.caps_inside
#print axioms ComplexWeierstrass.Response.large_caps
#print axioms ComplexWeierstrass.Response.fine_mass
#print axioms ComplexWeierstrass.Response.ready_mass
#print axioms ComplexWeierstrass.Response.choose
#print axioms ComplexWeierstrass.Response.favourable
#print axioms ComplexWeierstrass.Response.enough
#print axioms ComplexWeierstrass.Response.mass_step
#print axioms ComplexWeierstrass.Response.exponent_step
#print axioms ComplexWeierstrass.Response.graph_step
#print axioms ComplexWeierstrass.Response.iterate_step
#print axioms ComplexWeierstrass.Response.distinct_graph
#print axioms ComplexWeierstrass.Response.nonresonant_graph
#print axioms ComplexWeierstrass.Response.resonance
#print axioms ComplexWeierstrass.Response.finite_exceptional
#print axioms ComplexWeierstrass.Response.countable_exceptions
#print axioms ComplexWeierstrass.Response.both_iff_single
#print axioms ComplexWeierstrass.Response.theoremA_verified
#print axioms ComplexWeierstrass.Response.theoremB_verified
#print axioms ComplexWeierstrass.Response.statements_iff
#print axioms ComplexWeierstrass.Response.finite_per_base
#print axioms ComplexWeierstrass.Response.both_outside_countable

#print axioms ComplexWeierstrass.Boundary.linear_error
#print axioms ComplexWeierstrass.Boundary.term_control
#print axioms ComplexWeierstrass.Boundary.approximate
#print axioms ComplexWeierstrass.Boundary.normalized_band
#print axioms ComplexWeierstrass.Boundary.good_mass
#print axioms ComplexWeierstrass.Boundary.direction
#print axioms ComplexWeierstrass.Boundary.sigma_bounds
#print axioms ComplexWeierstrass.Boundary.scale_selection
#print axioms ComplexWeierstrass.Boundary.vector_bounds
#print axioms ComplexWeierstrass.Boundary.critical_shear

#print axioms ComplexWeierstrass.Boundary.frequency_of_rate
#print axioms ComplexWeierstrass.Boundary.frequent_ratios
#print axioms ComplexWeierstrass.Boundary.prefix_limit
#print axioms ComplexWeierstrass.Boundary.window_estimate
#print axioms ComplexWeierstrass.Boundary.relative_cell
#print axioms ComplexWeierstrass.Boundary.time_tests
#print axioms ComplexWeierstrass.Boundary.changed_mass
#print axioms ComplexWeierstrass.Boundary.choice
#print axioms ComplexWeierstrass.Boundary.frozen
#print axioms ComplexWeierstrass.Boundary.condition
#print axioms ComplexWeierstrass.Boundary.many_hits
#print axioms ComplexWeierstrass.Boundary.obstruction
#print axioms ComplexWeierstrass.Boundary.finite_step
#print axioms ComplexWeierstrass.Boundary.inner_scales
#print axioms ComplexWeierstrass.Boundary.gap_at_infinity
#print axioms ComplexWeierstrass.Boundary.no_drop
#print axioms ComplexWeierstrass.Boundary.sharp_exponent
#print axioms ComplexWeierstrass.Boundary.graph
#print axioms ComplexWeierstrass.Boundary.jump_boundary
#print axioms ComplexWeierstrass.Boundary.single
#print axioms ComplexWeierstrass.main_results
#print axioms ComplexWeierstrass.theoremA
#print axioms ComplexWeierstrass.theoremB
#print axioms ComplexWeierstrass.quarter_counterexample

-- Check that the proof terms have the original types with no extra inputs.
example : ComplexWeierstrass.TheoremA := ComplexWeierstrass.theoremA
example : ComplexWeierstrass.TheoremB := ComplexWeierstrass.theoremB

#print ComplexWeierstrass.TheoremA
#print ComplexWeierstrass.TheoremB
#print ComplexWeierstrass.RoughGraphInput
#print ComplexWeierstrass.CriticalImageInput
#print ComplexWeierstrass.AlgebraicGraphInput
#print ComplexWeierstrass.Transfer.AlgebraicErgodicInput
#print ComplexWeierstrass.Transfer.ErgodicHeight

#print ComplexWeierstrass.ReciprocalGraphInput

#print ComplexWeierstrass.Response.SingleBoundary
#print ComplexWeierstrass.Response.ResultA
#print ComplexWeierstrass.Response.ResultB
#print ComplexWeierstrass.Response.Verified
