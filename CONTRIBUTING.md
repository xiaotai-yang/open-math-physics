# Contributing

Anyone with a GitHub account can participate—no invitation or AI subscription is required. There is no need to reserve a problem before working on it.

## Ways to contribute at a glance

| Goal | Where to go | Requires maintainer review? |
| --- | --- | --- |
| Share a quick calculation, intuition, or question | [GitHub Discussions](https://github.com/xiaotai-yang/open-math-physics/discussions) | No |
| Report a specific flaw, gap, or scoped task | [Open an Issue](https://github.com/xiaotai-yang/open-math-physics/issues/new/choose) | No |
| Publish a standalone new research note | New `.md` file in `<collection>/notes/` + `/merge` PR | **No** (auto-merged as *unreviewed*) |
| Edit existing notes, tables, proofs, Lean code, or docs | Regular pull request against `main` | **Yes** |

---

## Pick the smallest useful step

1. Choose an [equivalence cell](equivalences/README.md), [mixing regime](mixing-times/README.md), [area-law claim](thermal-area-law/README.md), or [2D circuit question](2d-gibbs/README.md). Search existing discussions, issues, and pull requests first to see what others have tried.
2. Cite the exact table row, model, theorem, or equation you checked. A clean counterexample, a verified special case, or the exact first step where a draft proof breaks down is just as helpful as a complete proof.
3. Read your entire submission before posting:
   - Share only work you are entitled to publish.
   - Credit prior work, including earlier drafts or notes you build on.
   - Keep personal details, private correspondence, raw chat logs, credentials, and account/billing records out of submissions.

---

## Publish a new note without review

You can self-publish a new Markdown research note in four steps:

1. **Choose the right folder:**
   - [equivalences/notes/](equivalences/notes/)
   - [mixing-times/notes/](mixing-times/notes/)
   - [thermal-area-law/notes/](thermal-area-law/notes/)
   - [2d-gibbs/notes/](2d-gibbs/notes/)

   Use **Add file → Create new file** directly on GitHub, or work in [your fork](https://docs.github.com/en/get-started/exploring-projects-on-github/contributing-to-a-project).

2. **Follow the filename rules:**
   - Place the file directly inside `<collection>/notes/` (no subdirectories).
   - Start with a lowercase English letter or digit, and use only lowercase English letters, digits, and hyphens before `.md` (pattern: `[a-z0-9][a-z0-9-]*\.md`).
   - Example: `mixing-times/notes/critical-dilution-check.md`.
   - Use the [note template](#note-template) below.

3. **Open a ready-for-review pull request against `main`:**
   - Include **only new note files**. Do not modify any existing files—even the folder's `README.md` (GitHub lists files in the directory automatically).

4. **Trigger publication with `/merge`:**
   - As the pull request author, post a **new** conversation comment containing **exactly** `/merge`.
   - The [publishing workflow](.github/workflows/publish-notes.yml) verifies the changed paths and file modes, then squash-merges the checked revision. It does **not** evaluate the mathematics or wait for a reviewer.

> [!TIP]
> **If your PR stays open:** Check the [workflow runs](https://github.com/xiaotai-yang/open-math-physics/actions/workflows/publish-notes.yml) to see why it did not merge (for example, a filename mismatch, a merge conflict, or an accidental edit to an existing file). Fix the issue and post a **fresh** `/merge` comment—editing an earlier comment does not re-trigger the workflow.

**Need to edit an existing file?** Open a regular pull request for maintainer review. To correct or respond to an already published note without modifying it, simply publish a new note linking back to the original.

---

## Note template

```markdown
# Short descriptive title

- **Target:** Table, row, model, and target step
- **Author:** Name or GitHub handle
- **Type:** proof attempt | counterexample | obstruction | computation | exposition | review
- **Review status:** unreviewed
- **AI assistance:** none, or tool/model and its role if known

## Claim and assumptions

State all extra hypotheses, quantifiers, conventions, and order of limits.

## Argument

Show each decisive step. Give precise sources or reproducible commands.

## Checks and limitations

Record what you checked, what could fail, and the smallest next question.
```

---

## Review status and credit

A merged note is not an endorsed proof—a contribution can be merged while still containing open gaps. Keep mathematical disagreements specific, evidence-based, and respectful.

| Status | Requirements |
| --- | --- |
| **Unreviewed** | Default for every newly submitted note. Anyone may challenge a claim by citing a specific failed step with a calculation or reference; preserve original credit when correcting a note. |
| **Independently reviewed** | Must link to a public review naming the reviewer, exact claim, git revision, and checks performed. A second answer from an AI model alone does not establish independent review. |
| **Formally checked** | Must state the exact theorem, assumptions, toolchain, reproducible build/audit command, and any axioms used, and explain how the formal statement matches the physical question. Scope this label strictly to the checked statement. Formal Lean sources live in [equivalences/lean/](equivalences/lean/); mixing-time, area-law, and 2D circuit contributions are analytical drafts and reviews. |

### Computations and AI attribution

- **Numerical or symbolic computations:** Report all parameters, software versions, random seeds (where applicable), expected output, and error estimates. Keep large datasets and generated build products outside the repository.
- **AI usage:** Recording model names, dates, and approximate usage can help others compare methods (reporting cost is optional). Never include API keys, credentials, or billing records.
- **Status updates:** Maintainers update problem-status tables after reviewing public evidence.
