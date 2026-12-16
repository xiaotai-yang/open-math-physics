# Open Mathematical Physics

Can a rare island of spins slow down an entire system? Can we read chirality from a wavefunction? Can disorder produce linear resistivity all the way down to zero temperature?

This is a public research notebook for working on these questions together. Choose a small step, check it and show your reasoning. You can use pencil and paper, a proof assistant or your own AI. No shared API key, paid service or local setup is required to participate.

## Choose a problem

| Problem | Research target | A useful first contribution |
| --- | --- | --- |
| [P01 · Diluted Ising mixing](problems/ising-mixing/README.md) | Determine how the mixing time grows with the number of spins. | Check the independent placements of a rare, isolated square. |
| [P02 · Chiral quantization](problems/chiral-quantization/README.md) | Construct a family with a nonzero quantized modular commutator under the stated entropy tests, or rule one out. | Prove an obstruction for real wavefunctions and examine which basis changes preserve it. |
| [P03 · Disordered Hubbard transport](problems/hubbard-transport/README.md) | Find fixed parameters with asymptotically linear DC resistivity, starting with bounds up to logarithms. | Derive the current and diamagnetic term, including the diagonal bonds. |

All three targets are **open in this repository**. This describes our review status. If you know a result that settles one, please point to the exact theorem and compare assumptions.

## Join in

- **Have a question, criticism or small calculation?** [Start a discussion](https://github.com/xiaotai-yang/open-math-physics/discussions) or [open an issue](https://github.com/xiaotai-yang/open-math-physics/issues/new/choose). You can do this in a browser.
- **Have a longer argument?** [Submit a short research note](CONTRIBUTING.md) through a pull request from your fork. An explicit gap can be as valuable as a new lemma.
- **Using an AI assistant?** Give it access to this repository, choose a problem and try the prompt below. You control the model, usage and cost. Nothing here calls a model on your behalf.

> Read AGENTS.md and the P01 problem statement. Check the rare-square calculation independently. Explain exactly which events are independent, test a boundary case and identify what remains to prove about the dynamics. Draft a short note for my review. Stop before posting or spending extra money.

Replace P01 and its task with any row above. For a chat-only tool, paste the [agent instructions](AGENTS.md) and the problem text.

## How to read a contribution

A merged note records an argument for scrutiny. Its header states what was checked, who checked it and what remains uncertain. A numerical experiment, a proof under extra assumptions and a proof of the full statement answer different questions. [Review standards and the note template](CONTRIBUTING.md) explain how to keep them separate.
