# Contributing

Anyone with a GitHub account can participate. No invitation or AI subscription required.

## Pick the smallest useful step

1. Choose an [equivalence cell](equivalences/README.md) or [mixing regime](mixing-times/README.md). Search existing discussions, issues and pull requests for the claim or model.
2. Post short observations in [Discussions](https://github.com/xiaotai-yang/open-math-physics/discussions). For a precise flaw or task, [open an issue](https://github.com/xiaotai-yang/open-math-physics/issues/new/choose). Include the exact equation or claim. There is no need to reserve a problem.
3. For a sustained argument, fork the repository, create a branch and add a Markdown file under `equivalences/notes/` or `mixing-times/notes/`. GitHub's **Add file → Create new file** works from a browser. Copy the template below. Link it from the collection page under a heading called **Contributions**. Open a pull request against `main` with a title such as `[Mixing] Check the critical dilution upper bound`. See [GitHub's fork guide](https://docs.github.com/en/get-started/exploring-projects-on-github/contributing-to-a-project).
4. Read your submission before posting. Share only work you are entitled to publish. Credit prior work, including earlier attempts you build on. Keep personal details, private correspondence, chat logs and account information out of submissions.

## Note template

```markdown
# Short descriptive title

- Table, row, model and target step
- Author or handle
- Type (proof attempt, counterexample, obstruction, computation, exposition or review)
- Review status (start with unreviewed)
- AI assistance (none, or tool and its role if known)

## Claim and assumptions

State all extra hypotheses, quantifiers, conventions and order of limits.

## Argument

Show each decisive step. Give precise sources or reproducible commands.

## Checks and limitations

Record what you checked, what could fail and the smallest next question.
```

## Review and credit

- Start each claim as **unreviewed**. A contributor may challenge it by citing a specific failed step, with a calculation or reference. Preserve the original credit when correcting a note.
- For **independently reviewed**, link a public review identifying the reviewer, the exact claim, the revision and the checks performed. A second answer from a model alone does not establish this status.
- For **formally checked**, include the exact theorem, assumptions, toolchain, reproducible command and any remaining axioms. Explain how the formal statement matches the physical question. Scope this label to the checked statement. This repository keeps formal sources in [equivalences/lean](equivalences/lean/). Mixing-time contributions here are analytical drafts and reviews.
- For computations, include parameters, relevant versions, seeds where applicable, expected output and error estimates. Keep large datasets and generated build products outside the repository.
- Maintainers update problem status after reviewing evidence. A merged contribution can still have an open gap. Keep disagreements about the mathematics specific and respectful.

Model names, dates and approximate usage can help others compare methods. Reporting cost is optional. Never include credentials or billing records.
