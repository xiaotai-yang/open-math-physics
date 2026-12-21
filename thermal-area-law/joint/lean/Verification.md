# Verification record

This project covers the numbered statements of the supplied short TeX manuscript, using the longer manuscript for the matching lower bounds. It also proves the [distillation example](Distillation.md) and the entanglement bounds from the discussion after Corollary 1. The [numbered Lean statements](JointAreaLaws/Manuscript.lean) use physical units. The [proof map](README.md) describes the mathematical conventions and the two simulation input formats.

## Manuscript versions

These SHA-256 digests identify the original source documents before the public edition updated the proof links and the discussion after Corollary 1. The archives contain Lean source and build materials. They do not redistribute the drafts.

| Input | SHA-256 |
|---|---|
| Initial short TeX | `524da706e84929ce56e2b0a04bccb882242f89915858b6b0b5b6b41047f03314` |
| Longer PDF with lower bounds | `16832a67ee257a88584a7832ba84b814f5bfd739f9c5428018a6fa455d53b7da` |
| Later short TeX with thermal separability | `b038edc90876376db152510625215f689f899dc10932a8aa12ae375a66c92552` |

The three theorem, two proposition and four corollary environments in the initial version recur verbatim in the later TeX. The later version adds a fourth theorem. The original build has no dependency on the separability project.

## Checks for the distillation extension

Verified on 2026-12-21 UTC using Lean 4.29.1 and Mathlib v4.29.1. The full project retains the original entry point `JointAreaLaws.paper`. The additional main theorem is [`JointAreaLaws.distillable_entanglement`](JointAreaLaws/Distillable.lean). Its protocol proof yields rates in nats per copy. The same example gives a logarithmic negativity lower bound. [The proof guide](Distillation.md) records the explicit constants, the weaker draft exponent, and the use of the winding chain.

| Check | Distillation alone | Manuscript with distillation |
|---|---:|---:|
| Successful Lake jobs, including dependencies | 3,252 | 3,917 |
| JointAreaLaws modules | 241 | 901 |
| Additional local Gibbs modules | 18 | 18 |
| Declaration roots in the axiom audit | 6,030 | 19,454 |
| Distinct constants in their dependency graphs | 62,438 | 77,393 |
| Required theorem names checked | 26 | 63 |
| Modules replayed by the kernel | 259 | 919 |
| Declarations replayed | 6,025 | 19,425 |
| Theorem constants replayed, including generated ones | 4,555 | 13,631 |
| Generated implementation helpers excluded by the replay rule | 5 | 29 |

The combined later edition also passed with 4,218 Lake jobs and 68 named results. It includes 262 additional modules for thermal separability and its interface, with 34 local Gibbs modules in total. The audit reached 85,964 distinct constants from 23,837 local roots. Kernel replay checked 23,806 declarations across 1,197 modules, including 17,057 theorem constants, and excluded 31 generated implementation helpers. This build reused the main project's compilation cache for unchanged modules. Every local proof was included in the replay.

All three [axiom audits](Audit.lean) found exactly `propext`, `Quot.sound` and `Classical.choice`. Each traversal includes all local declaration roots and their transitive dependencies. All reject custom axioms and proof placeholders. The [kernel replay](Replay.lean) excludes only generated `._unsafe_rec` helpers of the expected kind. It rejects other unexpected partial or unsafe declarations. Replay uses Lean's kernel with external imports already loaded.

The standalone archive was extracted with no project or Gibbs build artifacts. Only pinned external dependencies were cached. Every one of its local modules was rebuilt from source. All 274 file checksums matched and packaging the extracted directory reproduced the archive byte for byte. The printed theorem statements and the axiom lists for both main entanglement results were checked in this directory. The standalone and manuscript editions share the identical Lean sources for every proof they have in common.

The SHA-256 digests of the sorted Lean checksum lines, including the verification programs, are

| Edition | SHA-256 |
|---|---|
| Distillation alone | `b2cb4b1ab36731c9015c7d446b643b0e9da6b828de0976022985a4e7caf5344c` |
| Manuscript with distillation | `fde2a8514846f65b0fad10b5f7ea4ca386f392dd94f05c99a5296c214803d9a4` |
| Manuscript with distillation and separability | `4ef63af455286ba9d6eeaf2b18da883a885dc0b520bb3323f28943a4ff05940b` |

Run `grep '\.lean$' SHA256SUMS | shasum -a 256` in the corresponding extracted directory to reproduce the digest.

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
