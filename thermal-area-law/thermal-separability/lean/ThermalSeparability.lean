import ThermalSeparability.Theorems
import ThermalSeparability.Recovery.Spatial
import ThermalSeparability.Separable.PPTDistance
import ThermalSeparability.Signals.Marginal
import ThermalSeparability.Small.Reference
import ThermalSeparability.Bell

/-!
# Thermal separability with a boundary prefactor

The two main results in the original physical variables are
`ThermalSeparability.separation` and `ThermalSeparability.canonical`.
The dimensionless formulations are `thermal_separation` and
`canonical_comparison`. See `Theorems.lean` for the public statements,
`Verify.lean` for the library-wide dependency check, and `Audit.lean`
for the signatures of intermediate results.
-/
