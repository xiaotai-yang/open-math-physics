import ThermalSeparability

/-!
Read the main types first, then the definitions and intermediate
declarations in manuscript order. Each axiom line is computed by
Lean from the kernel environment. Verify.lean also enforces the
allowed axiom list for every declaration in this project.
-/
open ThermalSeparability

-- Main theorems in the original physical variables
#check Interaction.matrix
#print axioms Interaction.matrix
#check distance_minimum
#print axioms distance_minimum
#print axioms distance_iff
#check separation
#print axioms separation
#check canonical
#print axioms canonical
#check Interaction.fully_separable
#print axioms Interaction.fully_separable
#print axioms exact_zero
#print axioms sufficient_distance

-- The dimensionless forms and the functions they bound
#print SeparationLaw
#print LowTemperatureLaw
#print CanonicalLaw
#print InformationIncreaseLaw
#print StripInformationLaw
#print Approx
#print Separable
#print fixedComparisons
#print sepDistance
#print pptDistance
#print area
#print ratio
#check thermal_separation
#print axioms thermal_separation
#check canonical_comparison
#print axioms canonical_comparison
#check scalar_boundary
#print axioms scalar_boundary
#check low_temperature
#print axioms low_temperature
#check information_distance
#print axioms information_distance
#print axioms ppt_minimum
#print axioms ppt_distance_iff
#check information_increase
#print axioms information_increase
#check strip_information
#print axioms strip_information
#check strip_any
#print axioms strip_any

-- Geometry, real time and the two bounds at time zero
#check geometry
#print axioms geometry
#print axioms Locality.physical_product
#print axioms Locality.columns
#print axioms Analysis.cost_limit
#print axioms conditional_profile
#print axioms rotated_bound
#print axioms time_zero
#check kms_time_zero
#print axioms kms_time_zero
#check lattice_inputs
#print axioms lattice_inputs
#print axioms volume_decay
#check universal_comparison
#print axioms universal_comparison
#check direct_regimes
#print axioms direct_regimes
#check scalar_comparison
#print axioms scalar_comparison
#print axioms scalar_volume

-- Information and repeated tests
#print axioms Analysis.forecast
#print axioms Predict.forecast_pair
#print axioms channel_output
#print axioms via_info
#print axioms Receivers.finite_score
#print axioms Receivers.alternative
#check Receivers.monogamy
#print axioms Receivers.monogamy
#check Receivers.indexed
#print axioms Receivers.indexed
#check Receivers.pairs
#print axioms Receivers.pairs
#check Receivers.indexed_channels
#print axioms Receivers.indexed_channels
#check Repetition.pressure
#print axioms Repetition.pressure
#check Transfer.local_pressure
#print axioms Transfer.local_pressure
#print axioms compact_sep
#print axioms minimax
#check repair
#print axioms repair

-- Moving the thermal power and extracting the entropy difference
#print axioms Powers.fee_deriv
#print axioms Powers.minimum
#check Powers.Best.fitted
#print axioms Powers.Best.fitted
#check Powers.integrate
#print axioms Powers.integrate
#print axioms Powers.two_powers
#print axioms Powers.charge.price
#check Strip.Along.thermal
#print axioms Strip.Along.thermal
#check Powers.spread
#print axioms Powers.spread
#print axioms Typical.eventually_ready
#print axioms Typical.Reading.lower
#check Typical.compare
#print axioms Typical.compare
#print axioms Powers.Site.entropy
#print axioms Typical.output_big
#print axioms Typical.first
#print axioms Typical.entropy_difference
#print axioms Strip.recursive_bound

-- Canonical comparison, including the full purification
#print axioms Rotation.combined_hs
#print axioms Rotation.profile
#print axioms Rotation.reset_balanced
#print axioms Rotation.initial_average
#check Analysis.glue
#print axioms Analysis.glue
#check Columns.short_bound
#print axioms Columns.short_bound
#print axioms Columns.short_average
#print axioms Analysis.edge_limit
#print axioms Analysis.variance_bound
#print axioms Columns.approximation
#print axioms Columns.path_error
#check Columns.integrated
#print axioms Columns.integrated
#print axioms Rotation.drive_entropy
#print axioms Rotation.drive_error
#print axioms Rotation.canonical_drop
#print axioms Rotation.bound
#print axioms Canonical.medium
#print axioms vector_recovery
#check memory_recovery
#print axioms memory_recovery
#check Recovery.converse
#print axioms Recovery.converse
#check Recovery.full_recovery
#print axioms Recovery.full_recovery
#check strip_recovery
#print axioms strip_recovery
#check spatial_recovery
#print axioms spatial_recovery

-- The two gaps on a strip
#check Recovery.Emitters.center_test
#print axioms Recovery.Emitters.center_test
#print axioms Analysis.strip_test
#print axioms Analysis.blurred
#print axioms SignedTests.to_comparison
#print axioms Columns.Tests.signed_tests
#print axioms Signals.local_reset
#print axioms Signals.Device.projects
#print axioms Columns.scaled_approx
#check Signals.Device.ppt
#print axioms Signals.Device.ppt
#check Signals.Device.signed
#print axioms Signals.Device.signed
#print axioms Signals.center_loss
#print axioms Signals.factors
#print axioms Signals.short
#print axioms Signals.exchange
#check Signals.both
#print axioms Signals.both
#check strip_marginals
#print axioms strip_marginals
#print axioms Signed.transfer
#print axioms signed_approx
#check conversion
#print axioms conversion
#print axioms Bridge.external_reference
#print axioms Bridge.purifies
#print axioms Bridge.other_reference
#print axioms Bridge.original
#print axioms Bridge.combine
#print axioms Bridge.zone
#check strip_separation
#print axioms strip_separation

-- A small physical end
#print axioms Recovery.wide_ppt
#print axioms Small.dominate
#print axioms Small.normalize
#print axioms Small.convert_pair
#print axioms Small.rectangular
#print axioms Small.compress
#print axioms Analysis.small_test
#print axioms Small.estimate
#print axioms Small.local_estimate
#print axioms Small.locality
#check Small.small_reference
#print axioms Small.small_reference
#print axioms Small.remote
#print axioms Small.outside
#check small_separation
#print axioms small_separation

-- Full separability and assembly at every temperature
#check Hot.induction_bound
#print axioms Hot.induction_bound
#check high_temperature
#print axioms high_temperature
#print axioms high_temperature_palette
#print axioms high_temperature_range
#print axioms draft_cutoff
#print axioms FullySeparable.restrict
#print axioms hot_exact
#print axioms cap_power
#check all_temperatures
#print axioms all_temperatures
#check of_polynomial
#print axioms of_polynomial
#check separation_polynomial
#print axioms separation_polynomial

-- Two-qubit obstruction to extending the exact bound through one
#check Bell.probability
#print axioms Bell.probability
#print axioms Bell.bond_norm
#print axioms Bell.lower
#check Bell.entangled
#print axioms Bell.entangled
#print axioms Bell.at_one
