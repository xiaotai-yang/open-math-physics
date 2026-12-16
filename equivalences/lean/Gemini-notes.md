# What the three supplied Lean projects contribute

The comparison below concerns the three archives dated 2026-12-15.
They were inspected as sources. Only the adapted files in this package
were built here. No claim about a fresh build of the three original
projects is needed for the results in `Gibbs`.

## CkgGap

Three matrix files from `CkgGap/Core` have been ported to Lean 4.29.1.
They supply trace norms, Schatten inequalities, entropy and matrix
analysis. See `Gibbs/Reference/NOTICE.md` and the original license.
`Gibbs/Interfaces` connects these to our density matrices and observables.

The gap reduction in the supplied project assumes `InteriorTileEstimate`
and `ThermalPreparation` in its specialized exchange model. These are
substantial hypotheses. That reduction cannot directly prove the gap or
the converse implication for a general noncommuting family.

## BoundaryThermalization

`Forward/DynToSpatial.lean` proves the forward chain
`CondD → CondC → CondB → CondA` under its stated closure hypothesis.
Its separation of the dynamical steps from restriction closure is useful.
Here `MLSI.boundary` applies to the original family.
`local_rapid_boundary` uses rapid mixing on the restrictions.

The accompanying objections to a general conditional log bound and to
recovery in a large bath matter. The present package proves the versions
it needs separately. Inspect `Bounds.conditioning`, `Recovery.lattice_window`
and `Bounds.bath_recovery`, including their geometry and constants.
The window proof bounds the relevant actions on the canonical vectors.
It does not take a volume-independent operator norm bound for the full
imaginary-time change of Hamiltonian as an input.

## PlanarGibbs

The entropy production, current, clustering, extraction and local unitary
results are useful starting points for the planar argument. In particular
`CKGClustering.exp_cov_clustering_psi` and `TruncatedHJW.exists_local_unitary_gate`
are relevant to the preparation steps. This package uses a separate
proof of `Alignment.local_unitary` for an arbitrary represented matrix
algebra. The supplied root omits the unfinished strip exchange file.
The complete route from a general planar gap to a boundary test is not
available by importing that root.

## Source identification

| Archive | MD5 for identifying the supplied copy |
| --- | --- |
| `ckg_gap_lean_20261215.tar.gz` | `57f54d23313e118752520dc2e5126c2c` |
| `BoundaryThermalization_lean_20261215.tar.gz` | `cdf307738566410b37b1c0ff1cea6a62` |
| `PlanarGibbs-lean4-20261215.tar.gz` | `684f71aea3a3ecf1f870e49a77a83eab` |
