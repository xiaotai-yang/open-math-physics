# Contributing

Anyone with a GitHub account can participate. No invitation or AI subscription required.

## Pick the smallest useful step

1. Choose an [equivalence cell](equivalences/README.md), [mixing regime](mixing-times/README.md), [area-law claim](thermal-area-law/README.md) or [2D circuit question](2d-gibbs/README.md). Search existing discussions, issues and pull requests for the claim or model.
2. Post short observations in [Discussions](https://github.com/xiaotai-yang/open-math-physics/discussions). For a precise flaw or task, [open an issue](https://github.com/xiaotai-yang/open-math-physics/issues/new/choose). Include the exact equation or claim. There is no need to reserve a problem.
3. Read your submission before posting. Share only work you are entitled to publish. Credit prior work, including earlier attempts you build on. Keep personal details, private correspondence, chat logs and account information out of submissions.

## Publish a new note without review

1. Choose [equivalence notes](equivalences/notes/), [mixing notes](mixing-times/notes/), [area-law notes](thermal-area-law/notes/) or [2D Gibbs notes](2d-gibbs/notes/). Use **Add file → Create new file** on GitHub, or work in [your fork](https://docs.github.com/en/get-started/exploring-projects-on-github/contributing-to-a-project).
2. Add a new Markdown file directly in that folder. For example, use `mixing-times/notes/critical-dilution-check.md`. Start the filename with a lowercase English letter or digit and use lowercase English letters, digits and hyphens before `.md`. Use the template below.
3. Open a ready-for-review pull request against `main`. Include only **new notes**. The directory lists them automatically, so leave the README unchanged.
4. As the pull request author, post a new conversation comment containing exactly `/merge`. The [publishing workflow](.github/workflows/publish-notes.yml) checks the changed paths and file types, then squash-merges the checked revision. It does not evaluate the mathematics or require a reviewer.

If the pull request stays open, check [workflow runs](https://github.com/xiaotai-yang/open-math-physics/actions/workflows/publish-notes.yml), fix any conflicts or ineligible changes and post a fresh comment. Editing a comment does not trigger publication.

For edits to existing notes, tables, proofs, formal sources or repository files, open a regular pull request for a maintainer. To correct a published note without editing it, add a new note with a link to the original.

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
