# Open Mathematical Physics

Two collections on quantum Gibbs sampling at fixed positive temperature. Start with the tables, then follow a row to its assumptions and proof.

| Collection | Results | Evidence |
| --- | --- | --- |
| [1 · Equivalences and restrictions](equivalences/README.md) | [Implication and inheritance tables](equivalences/gibbs-two-tables.pdf) · [Verification status](equivalences/gibbs-verification-status.pdf) | [Proofs](equivalences/gibbs-two-tables-proofs.pdf) · [LaTeX](equivalences/source/) · [Lean project](equivalences/lean/) |
| [2 · Mixing times by model](mixing-times/README.md) | [One-page table](mixing-times/Mixing-by-model-table.pdf) · [Definitions and regimes](mixing-times/Mixing-by-model.pdf) | [Proof index](mixing-times/proofs/README.md) · [Dilution estimates](mixing-times/dilution/) · [LaTeX](mixing-times/proofs/Source/) |

**Equivalences.** Which dynamical and spatial properties imply one another? Which survive cutting down to an open subcube? The qubit formalization covers 31 positive cells and six refutations. Six proposed refutations await verification and five cells remain open in this collection.

**Mixing times.** How does the time to reach equilibrium scale with system size? The tables distinguish matching orders, one-sided bounds and conditional estimates. These are analytical drafts for independent review. Lean coverage applies only to the first collection.

## Contribute a check

[Open a discussion](https://github.com/xiaotai-yang/open-math-physics/discussions) for a short calculation, [report a gap](https://github.com/xiaotai-yang/open-math-physics/issues/new/choose) or [submit a note](CONTRIBUTING.md) from your fork. Identify the exact cell, model or lemma you checked. A precise obstruction is welcome.

You can use your own AI assistant. No shared credentials or model subscription are required by this repository. Give your assistant the [agent instructions](AGENTS.md) and a focused task.

> Read AGENTS.md and the equivalence tables. Focus on row 5 in dimensions at least three. Trace how the local proof uses open restrictions and isolate the first step that would require a new argument for the global case. Cite the exact theorem and draft a note for me to review before posting.
