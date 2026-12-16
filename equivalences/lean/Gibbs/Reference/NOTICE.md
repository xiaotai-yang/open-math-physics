# Provenance of the matrix library

`MatrixAnalysis.lean`, `Schatten.lean` and `Entropy.lean` are adapted from the
matching files in `CkgGap/Core/` in the user-provided archive
`ckg_gap_lean_20261215.tar.gz` (MD5 `57f54d23313e118752520dc2e5126c2c`).
The original copyright and Apache 2.0 notices remain in each file.
A copy of the license is included here.

Codex adapted the imports, declarations, computability annotations, proofs and
typeclass parameters for Lean and mathlib 4.29.1 and resolved linter warnings.
The declarations retain the original namespace. The Gibbs interfaces are
separate files in `Gibbs/Interfaces/` and connect the state and entropy
conventions used here to the matrix library.

This port imports no lattice-gap estimates from CkgGap. Its use does not assume
the interior-tile or thermal-preparation hypotheses of that project's main
reduction theorem. The build checks the adapted sources in this package only.
