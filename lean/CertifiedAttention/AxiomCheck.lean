module

public import CertifiedAttention.Barrier
public import CertifiedAttention.Projected
public import CertifiedAttention.FirstOrder
public import CertifiedAttention.ProductGrid

/-!
# Theorems 1–12 · dependency audit

This file checks every named theorem, including supporting inequalities. Run `lake env lean
CertifiedAttention/AxiomCheck.lean` to display its dependency report independently of Lake
build caching.
-/

-- Potential: Theorem 1 · Eqs. (1)–(4)
#print axioms CertifiedAttention.mass_pos
#print axioms CertifiedAttention.prob_pos
#print axioms CertifiedAttention.sum_prob
#print axioms CertifiedAttention.potential_zero
#print axioms CertifiedAttention.potential_deriv
#print axioms CertifiedAttention.mean_as_ratio
#print axioms CertifiedAttention.partition_mass
#print axioms CertifiedAttention.partition_weights
#print axioms CertifiedAttention.partition_mean
#print axioms CertifiedAttention.participation_identity
#print axioms CertifiedAttention.share_sq_le
#print axioms CertifiedAttention.participation_le_card
#print axioms CertifiedAttention.mass_separation

-- Barrier: Theorems 2, 5 and 6 · Eqs. (6), (11)
#print axioms CertifiedAttention.Raw.uniform
#print axioms CertifiedAttention.Raw.changed
#print axioms CertifiedAttention.Raw.key_adversary
#print axioms CertifiedAttention.Raw.value_gap
#print axioms CertifiedAttention.Raw.value_adversary
#print axioms CertifiedAttention.Raw.minimax
#print axioms CertifiedAttention.rotation_energy
#print axioms CertifiedAttention.dirichlet
#print axioms CertifiedAttention.rotary_pythagoras
#print axioms CertifiedAttention.gauge_score
#print axioms CertifiedAttention.nuclear_ratio

-- Geometry: Theorem 3 · Eq. (7)
#print axioms CertifiedAttention.frobSq_sum
#print axioms CertifiedAttention.frobSq_nonneg
#print axioms CertifiedAttention.trace_cauchy
#print axioms CertifiedAttention.frobSq_orthogonal
#print axioms CertifiedAttention.schatten_factor
#print axioms CertifiedAttention.containment_trace
#print axioms CertifiedAttention.ellipsoid_floor
#print axioms CertifiedAttention.Axes.total
#print axioms CertifiedAttention.Axes.centered
#print axioms CertifiedAttention.Axes.covariance
#print axioms CertifiedAttention.Axes.boundary
#print axioms CertifiedAttention.Axes.attainment

-- Bennett: Theorem 4(i–iii) · Eqs. (8)–(9)
#print axioms CertifiedAttention.Bennett.phi_nonneg
#print axioms CertifiedAttention.Bennett.phi_mono
#print axioms CertifiedAttention.Bennett.exp_remainder
#print axioms CertifiedAttention.Bennett.quad_self
#print axioms CertifiedAttention.Bennett.quad_endpoint
#print axioms CertifiedAttention.Bennett.exp_le_quad
#print axioms CertifiedAttention.Bennett.quad_le_exp
#print axioms CertifiedAttention.Bennett.samuelson
#print axioms CertifiedAttention.Bennett.Law.E_mono
#print axioms CertifiedAttention.Bennett.Law.E_quadratic
#print axioms CertifiedAttention.Bennett.Law.E_quad
#print axioms CertifiedAttention.Bennett.Law.one_le_exp
#print axioms CertifiedAttention.Bennett.Law.cgf_nonneg
#print axioms CertifiedAttention.Bennett.Law.zero_variance
#print axioms CertifiedAttention.Bennett.Law.variance_cap
#print axioms CertifiedAttention.Bennett.atoms_cgf
#print axioms CertifiedAttention.Bennett.atoms_exact
#print axioms CertifiedAttention.Bennett.atoms_supported
#print axioms CertifiedAttention.Bennett.bracket
#print axioms CertifiedAttention.Bennett.Law.mgf_bounds
#print axioms CertifiedAttention.Bennett.width
#print axioms CertifiedAttention.Bennett.log_bounds
#print axioms CertifiedAttention.Bennett.sinh_width

-- Sharp: Theorem 4(i–iv) · Eqs. (8)–(10)
#print axioms CertifiedAttention.Bennett.uniform_cgf
#print axioms CertifiedAttention.Bennett.constant_block
#print axioms CertifiedAttention.Bennett.capped_block
#print axioms CertifiedAttention.Bennett.Law.compare
#print axioms CertifiedAttention.Bennett.log_error
#print axioms CertifiedAttention.Bennett.exp_cubic
#print axioms CertifiedAttention.Bennett.Law.cubic
#print axioms CertifiedAttention.Bennett.atoms_third
#print axioms CertifiedAttention.Bennett.cubic_width

-- Tilt: Theorem 7 · Eq. (12)
#print axioms CertifiedAttention.Tilt.mgf_pos
#print axioms CertifiedAttention.Tilt.tilt_pos
#print axioms CertifiedAttention.Tilt.sum_tilt
#print axioms CertifiedAttention.Tilt.derivative
#print axioms CertifiedAttention.Tilt.ess_identity
#print axioms CertifiedAttention.Tilt.ess_le_one
#print axioms CertifiedAttention.Tilt.doubling_gap
#print axioms CertifiedAttention.Tilt.kl_identity
#print axioms CertifiedAttention.Tilt.kl_nonneg

-- TiltCalculus: Theorem 7 · Eq. (12)
#print axioms CertifiedAttention.Tilt.has_derivative
#print axioms CertifiedAttention.Tilt.tilt_derivative
#print axioms CertifiedAttention.Tilt.second_derivative
#print axioms CertifiedAttention.Tilt.convex
#print axioms CertifiedAttention.Tilt.continuous_slope
#print axioms CertifiedAttention.Tilt.continuous_variance
#print axioms CertifiedAttention.Tilt.ess_integral
#print axioms CertifiedAttention.Tilt.kl_integral

-- ValueEscape: Theorems 8–9 · Eqs. (13)–(14)
#print axioms CertifiedAttention.OLS.normal
#print axioms CertifiedAttention.OLS.residual_orthogonal
#print axioms CertifiedAttention.OLS.pythagoras
#print axioms CertifiedAttention.OLS.simultaneous
#print axioms CertifiedAttention.OLS.metric_optimal
#print axioms CertifiedAttention.Values.row_expansion
#print axioms CertifiedAttention.Values.flat_kernel
#print axioms CertifiedAttention.Values.segment
#print axioms CertifiedAttention.Values.projected_certificate
#print axioms CertifiedAttention.Values.projected_max
#print axioms CertifiedAttention.Values.linear_error

-- Projected: Theorems 8–9 · Eq. (14) and Algorithm 1
#print axioms CertifiedAttention.OLS.projector_kernel
#print axioms CertifiedAttention.OLS.gram_split
#print axioms CertifiedAttention.OLS.gram_optimal
#print axioms CertifiedAttention.OLS.gram_projector
#print axioms CertifiedAttention.OLS.op_mul
#print axioms CertifiedAttention.OLS.op_transpose
#print axioms CertifiedAttention.OLS.spectral_optimal
#print axioms CertifiedAttention.OLS.design_projection
#print axioms CertifiedAttention.OLS.projected_error
#print axioms CertifiedAttention.OLS.projected_spectral
#print axioms CertifiedAttention.OLS.projected_segments
#print axioms CertifiedAttention.OLS.projected_energy
#print axioms CertifiedAttention.OLS.gram_energy
#print axioms CertifiedAttention.OLS.scan_moment
#print axioms CertifiedAttention.Values.projection_split
#print axioms CertifiedAttention.Values.flat_split
#print axioms CertifiedAttention.Values.nested
#print axioms CertifiedAttention.Values.nested_strict
#print axioms CertifiedAttention.Values.curvature
#print axioms CertifiedAttention.Values.leading_iff
#print axioms CertifiedAttention.Values.leading_orthogonal
#print axioms CertifiedAttention.Values.rank_one_sharp
#print axioms CertifiedAttention.OLS.projected_chain
#print axioms CertifiedAttention.OLS.projected_sharp_iff
#print axioms CertifiedAttention.OLS.eviction_example

-- Normalization: Theorem 10(i) · Eq. (15)
#print axioms CertifiedAttention.RMS.tangent_perp
#print axioms CertifiedAttention.RMS.jacobian
#print axioms CertifiedAttention.RMS.projected_jacobian
#print axioms CertifiedAttention.RMS.radial_annihilation
#print axioms CertifiedAttention.RMS.tangent_bound
#print axioms CertifiedAttention.RMS.gain_bound

-- Allocation: Theorem 10(ii–iii) · Eqs. (16)–(17)
#print axioms CertifiedAttention.fractional_optimal
#print axioms CertifiedAttention.threshold
#print axioms CertifiedAttention.threshold_budget
#print axioms CertifiedAttention.bary_balance
#print axioms CertifiedAttention.Joint.normalizer
#print axioms CertifiedAttention.Joint.absolute_change
#print axioms CertifiedAttention.Joint.softmax_shift
#print axioms CertifiedAttention.Joint.decomposition
#print axioms CertifiedAttention.Joint.triangle

-- Frontier: Theorem 11(ii–iii) · Eq. (22)
#print axioms CertifiedAttention.Frontier.share_mono
#print axioms CertifiedAttention.Frontier.share_unit
#print axioms CertifiedAttention.Frontier.delta_bounds
#print axioms CertifiedAttention.Frontier.equalize
#print axioms CertifiedAttention.Frontier.minimax_optimal
#print axioms CertifiedAttention.Frontier.minimax_safety
#print axioms CertifiedAttention.Frontier.minimax_gap
#print axioms CertifiedAttention.Frontier.local_share_bound
#print axioms CertifiedAttention.Frontier.split_total
#print axioms CertifiedAttention.Frontier.others_nonneg
#print axioms CertifiedAttention.Frontier.others_mono
#print axioms CertifiedAttention.Frontier.mass_brackets
#print axioms CertifiedAttention.Frontier.node_bound
#print axioms CertifiedAttention.Frontier.certificate

-- Moments: Theorem 11(i) · Eqs. (19)–(20)
#print axioms CertifiedAttention.Node.avg_mono
#print axioms CertifiedAttention.Node.avg_nonneg
#print axioms CertifiedAttention.Node.avg_add
#print axioms CertifiedAttention.Node.avg_sub
#print axioms CertifiedAttention.Node.avg_mul
#print axioms CertifiedAttention.Node.rms_sq
#print axioms CertifiedAttention.Node.avg_const
#print axioms CertifiedAttention.Node.avg_le
#print axioms CertifiedAttention.Node.le_avg
#print axioms CertifiedAttention.Node.rms_bound
#print axioms CertifiedAttention.Node.variance
#print axioms CertifiedAttention.Node.variance_nonneg
#print axioms CertifiedAttention.Node.boltz_pos
#print axioms CertifiedAttention.Node.exp_kappa
#print axioms CertifiedAttention.Node.boltz_sq
#print axioms CertifiedAttention.Node.cv_sq
#print axioms CertifiedAttention.Node.cv_rms
#print axioms CertifiedAttention.Node.chi_identity
#print axioms CertifiedAttention.Node.chi_card
#print axioms CertifiedAttention.Node.chi_sinh
#print axioms CertifiedAttention.Node.chi_cgf

-- Closure: Theorem 11(i) · Eqs. (20)–(21a)
#print axioms CertifiedAttention.Node.sigma_nonneg
#print axioms CertifiedAttention.Node.response_sum
#print axioms CertifiedAttention.Node.response_shift
#print axioms CertifiedAttention.Node.response_add
#print axioms CertifiedAttention.Node.op_le_frobenius
#print axioms CertifiedAttention.Node.sigma_le_rms
#print axioms CertifiedAttention.Node.response_bound
#print axioms CertifiedAttention.Node.mean_offset
#print axioms CertifiedAttention.Node.zero_order
#print axioms CertifiedAttention.Node.zero_certificate
#print axioms CertifiedAttention.Node.centered_remainder
#print axioms CertifiedAttention.Node.split_offset
#print axioms CertifiedAttention.Node.midpoint_gap
#print axioms CertifiedAttention.Node.first_certificate
#print axioms CertifiedAttention.Node.xi_average
#print axioms CertifiedAttention.Node.radius_from_bound
#print axioms CertifiedAttention.Node.positive_response
#print axioms CertifiedAttention.Node.positive_remainder
#print axioms CertifiedAttention.Node.radius_exact
#print axioms CertifiedAttention.Node.radius_bracket
#print axioms CertifiedAttention.Node.constant_response
#print axioms CertifiedAttention.Node.mixed_translation
#print axioms CertifiedAttention.Node.raw_remainder
#print axioms CertifiedAttention.Node.raw_radius_exact
#print axioms CertifiedAttention.Node.affine_gap

-- Constants: Theorem 12(a.i) · Eqs. (9), (23)
#print axioms CertifiedAttention.Small.cubic
#print axioms CertifiedAttention.Small.sinh_bound
#print axioms CertifiedAttention.Small.exp_width
#print axioms CertifiedAttention.Small.remainder
#print axioms CertifiedAttention.Small.inverse_gap
#print axioms CertifiedAttention.Small.spread_coeff
#print axioms CertifiedAttention.Small.cosh_lower

-- NodeBounds: Theorem 12(a.i) · Eq. (23)
#print axioms CertifiedAttention.Node.avg_inner_zero
#print axioms CertifiedAttention.Node.pairwise_variance
#print axioms CertifiedAttention.Node.directional_spread
#print axioms CertifiedAttention.Node.sigma_bounded
#print axioms CertifiedAttention.Node.sigma_diameter
#print axioms CertifiedAttention.Node.sigma_lipschitz
#print axioms CertifiedAttention.Node.xi_endpoints
#print axioms CertifiedAttention.Node.zero_cost
#print axioms CertifiedAttention.Node.spread_cost
#print axioms CertifiedAttention.Node.first_cost

-- Rates: Theorem 12(a) · Eqs. (23)–(25)
#print axioms CertifiedAttention.Frontier.bary_radius
#print axioms CertifiedAttention.Frontier.shifted_diameter
#print axioms CertifiedAttention.Frontier.mass_prices
#print axioms CertifiedAttention.Frontier.aggregate
#print axioms CertifiedAttention.Frontier.order_zero
#print axioms CertifiedAttention.Frontier.order_one
#print axioms CertifiedAttention.Frontier.order_spread
#print axioms CertifiedAttention.Frontier.bounded_rate
#print axioms CertifiedAttention.Frontier.lipschitz_rate
#print axioms CertifiedAttention.Frontier.depth_sufficient
#print axioms CertifiedAttention.Frontier.balanced_depth

-- Pruning: Theorem 12(b.i–ii) · Algorithm 2 and Eq. (27)
#print axioms CertifiedAttention.Frontier.Prune.weight_nonneg
#print axioms CertifiedAttention.Frontier.Prune.output_bound
#print axioms CertifiedAttention.Frontier.Prune.pruned_share
#print axioms CertifiedAttention.Frontier.Prune.all_cold
#print axioms CertifiedAttention.Frontier.Prune.pruning_threshold
#print axioms CertifiedAttention.Frontier.Prune.selected
#print axioms CertifiedAttention.Frontier.Prune.opened_row
#print axioms CertifiedAttention.Frontier.shell_rows
#print axioms CertifiedAttention.Frontier.cap_rows

-- Necessity: Theorem 12(b.iii) · Eq. (29)
#print axioms CertifiedAttention.Frontier.chi_mixing
#print axioms CertifiedAttention.Frontier.mix_identity
#print axioms CertifiedAttention.Frontier.node_floor
#print axioms CertifiedAttention.Frontier.necessity
#print axioms CertifiedAttention.Frontier.rows_required

-- Grid: Theorem 12(b.iv) · Eq. (30)
#print axioms CertifiedAttention.Grid.avg_equiv
#print axioms CertifiedAttention.Grid.avg_product
#print axioms CertifiedAttention.Grid.independent_variance
#print axioms CertifiedAttention.Grid.coord_rev
#print axioms CertifiedAttention.Grid.score_flip
#print axioms CertifiedAttention.Grid.centered
#print axioms CertifiedAttention.Grid.coord_variance
#print axioms CertifiedAttention.Grid.score_cons
#print axioms CertifiedAttention.Grid.score_variance
#print axioms CertifiedAttention.Grid.leaf_variance
#print axioms CertifiedAttention.Grid.leaf_lower

-- Symmetry: Theorem 12(b.iv) · Eqs. (29)–(30)
#print axioms CertifiedAttention.Grid.cosh_mean
#print axioms CertifiedAttention.Grid.min_fraction
#print axioms CertifiedAttention.Grid.symmetric_chi_sq
#print axioms CertifiedAttention.Grid.symmetric_chi
#print axioms CertifiedAttention.Grid.lattice_chi
#print axioms CertifiedAttention.Grid.signed_spread

-- Crossover: Theorem 12(b.iv) · Eq. (31)
#print axioms CertifiedAttention.Grid.cubeRoot_pow
#print axioms CertifiedAttention.Grid.lower_price
#print axioms CertifiedAttention.Grid.half_mass
#print axioms CertifiedAttention.Grid.lattice_necessity
#print axioms CertifiedAttention.Grid.dyadic
#print axioms CertifiedAttention.Grid.upper_resolution
#print axioms CertifiedAttention.Grid.resolved_bounds
#print axioms CertifiedAttention.Grid.upper_certificate
#print axioms CertifiedAttention.Grid.evaluation_count
#print axioms CertifiedAttention.Grid.small_base
#print axioms CertifiedAttention.Grid.base_ratio

-- FirstOrder: Theorem 12(b.v) · Eqs. (21), (23), (30)
#print axioms CertifiedAttention.Grid.box_spread
#print axioms CertifiedAttention.Grid.box_cap
#print axioms CertifiedAttention.Grid.first_mass
#print axioms CertifiedAttention.Grid.first_floor
#print axioms CertifiedAttention.Grid.first_price
#print axioms CertifiedAttention.Grid.first_necessity
#print axioms CertifiedAttention.Grid.first_resolved

-- SinhRatio: product-lattice corollary to Theorem 12 · Eq. (31a)
#print axioms CertifiedAttention.Grid.sinh_slope_pos
#print axioms CertifiedAttention.Grid.sinh_gap_pos
#print axioms CertifiedAttention.Grid.sinh_gap_increasing
#print axioms CertifiedAttention.Grid.logRatio_le
#print axioms CertifiedAttention.Grid.uniform_telescope
#print axioms CertifiedAttention.Grid.uniform_cgf
#print axioms CertifiedAttention.Grid.uniform_subgaussian
#print axioms CertifiedAttention.Grid.product_mgf
#print axioms CertifiedAttention.Grid.product_cgf
#print axioms CertifiedAttention.Grid.product_subgaussian

-- ProductGrid: product-lattice corollary to Theorem 12 · Eqs. (21a), (31a)
#print axioms CertifiedAttention.Frontier.exact_mass
#print axioms CertifiedAttention.Frontier.exact_share_bound
#print axioms CertifiedAttention.Grid.cube_mass
#print axioms CertifiedAttention.Grid.translated_mass
#print axioms CertifiedAttention.Grid.translated_share
#print axioms CertifiedAttention.Grid.translated_mean
#print axioms CertifiedAttention.Grid.mixed_action
#print axioms CertifiedAttention.Grid.balanced_estimate
#print axioms CertifiedAttention.Grid.product_error
#print axioms CertifiedAttention.Grid.cube_half_variance
#print axioms CertifiedAttention.Grid.finite_grid_gain
#print axioms CertifiedAttention.Grid.product_price
#print axioms CertifiedAttention.Grid.product_resolution
#print axioms CertifiedAttention.Grid.product_zero_read
#print axioms CertifiedAttention.Grid.product_ball_overlap
