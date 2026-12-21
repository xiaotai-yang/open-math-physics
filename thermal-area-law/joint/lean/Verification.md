# Verification record

The target is the numbered statements of the supplied short TeX manuscript, using the longer manuscript for the matching lower bounds. The [numbered Lean statements](JointAreaLaws/Manuscript.lean) use physical units. The [proof map](README.md) describes the mathematical conventions and the two simulation input formats.

## Verification logs

The [original log](verification-original.txt) covers the three-theorem edition. The [combined log](verification-revised.txt) covers the version with thermal separability, including theorem 4. A second run on 21 December 2026 compiled `RevisedDraft.lean` with the existing compiled dependencies and repeated the axiom audit and kernel replay. It reproduced the combined counts of 1,136 modules and 22,762 declarations, including 16,299 theorem constants. The checked Lean sources are unchanged. Paths to the Gibbs library have been adjusted for this repository.

## Manuscript versions

The following SHA-256 digests identify the original inputs before the public edition updated links and clarified the scope of formal verification. The archives contain Lean source and build materials. They do not redistribute the drafts.

| Input | SHA-256 |
|---|---|
| Initial short TeX | `524da706e84929ce56e2b0a04bccb882242f89915858b6b0b5b6b41047f03314` |
| Longer PDF with lower bounds | `16832a67ee257a88584a7832ba84b814f5bfd739f9c5428018a6fa455d53b7da` |
| Later short TeX with thermal separability | `b038edc90876376db152510625215f689f899dc10932a8aa12ae375a66c92552` |

The three theorem, two proposition and four corollary environments in the initial version recur verbatim in the later TeX. The later version adds a fourth theorem. The original build has no dependency on the separability project.

## Original library

Checked on 2026-12-21 UTC with Lean 4.29.1 and Mathlib v4.29.1.

| Check | Result |
|---|---|
| Lake build | Passed, 3,856 jobs including external dependencies |
| Axiom traversal | Passed for 840 JointAreaLaws modules and 18 Gibbs modules |
| Checked declarations | 18,410 roots and 76,275 distinct constants in their dependency graphs |
| Allowed axioms actually used | `propext`, `Quot.sound`, `Classical.choice` |
| Named theorem checks | All 40 passed, including every numbered result, the simultaneous lower bound and `JointAreaLaws.paper` |
| Kernel replay | Passed for 858 modules and 18,381 declarations, including 12,873 theorem constants |

The declaration counts include generated results. The 29 declarations excluded from kernel replay were generated `._unsafe_rec` implementation helpers. [Replay.lean](Replay.lean) checks their kind and rejects other unexpected partial or unsafe declarations. The axiom check covers all roots. It rejects custom axioms and proof placeholders.

The same audit and replay passed in a directory extracted from the source archive. That check began with only the downloaded external packages cached. It compiled the area law and local Gibbs sources, then compiled the added physical statements and energy-shift result against those freshly built dependencies. All 40 named results and all axiom and replay counts agreed with the workspace run. The archive could be repacked byte for byte.

The SHA-256 of the original edition's sorted Lean checksum lines is `fd55cefa382947421ffe92ce0544f40f7a32dc3686a26d85692903a8f72a85ef`. It covers the Lean sources, including both verification programs. To compare that digest, run `grep '\.lean$' SHA256SUMS | shasum -a 256` in the extracted original edition.

### Why the input convention matters

[EnergyOutput.lean](JointAreaLaws/EnergyOutput.lean) contains a separate positive result and a limitation for Corollary 2. `Input.heat_with_origin` includes an input existence proof, the tensor error bounds and the exact scalar correction for every energy origin. `Box.Local.no_uniform_logZ_budget` proves that if the constant part of the energy is unrestricted, any machine with a fixed bit budget fails on some shift, even if it can use any input string and any fixed real-valued decoder of its output string. The shifted Hamiltonian has the same Gibbs state and the same terms on every nonempty support.

## Reproduction

Run the following from an extracted source directory with Elan and Python 3 installed.

```sh
shasum -a 256 -c SHA256SUMS
python3 verify.py --fetch
```

With the pinned dependencies already available, `python3 verify.py` suffices. The script validates the local import graph, builds the package, runs [Audit.lean](Audit.lean), and replays declarations using Lean's kernel in dependency order. Replay starts with external imports only. It uses the same kernel as the compiler.

The checks establish the Lean propositions. The choice of physical definitions, input precision, energy origin for log Z, and representation of exactly normalized tensors are documented in [the conventions](README.md#conventions). Formalization of the simulation algorithms establishes mathematical existence and operation counts. There is no stand-alone numerical simulator.
