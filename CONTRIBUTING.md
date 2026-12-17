# Contributing

Anyone with a GitHub account can participate—no invitation or AI subscription is required. There is no need to reserve a problem before working on it.

## Ways to contribute at a glance

| Goal | Where to go | Requires maintainer review? |
| --- | --- | --- |
| Share a quick calculation, intuition, or question | [GitHub Discussions](https://github.com/xiaotai-yang/open-math-physics/discussions) | No |
| Report a specific flaw, gap, or scoped task | [Open an Issue](https://github.com/xiaotai-yang/open-math-physics/issues/new/choose) | No |
| Add or edit a research note, proof, or table | Pull request + `/merge` | **No** |
| Edit eligible Gibbs Lean proofs | Pull request + `/merge` | **No** after the automatic build and audit pass |
| Edit the [mixing-time Lean project](mixing-times/lean/) | Regular pull request | **Yes** |
| Change workflows, scripts, verification tools, or site-wide instructions | Regular pull request | **Yes** |

---

## Pick the smallest useful step

1. Choose an [equivalence cell](equivalences/README.md), [mixing regime](mixing-times/README.md), [area-law claim](thermal-area-law/README.md), or [2D circuit question](2d-gibbs/README.md). Search existing discussions, issues, and pull requests first to see what others have tried.
2. Cite the exact table row, model, theorem, or equation you checked. A clean counterexample, a verified special case, or the exact first step where a draft proof breaks down is just as helpful as a complete proof.
3. Read your entire submission before posting:
   - Share only work you are entitled to publish.
   - Credit prior work, including earlier drafts or notes you build on.
   - Keep personal details, private correspondence, raw chat logs, credentials, and account/billing records out of submissions.

---

## Publish research

1. Work in [your fork](https://docs.github.com/en/get-started/exploring-projects-on-github/contributing-to-a-project) or use GitHub’s file editor. Describe the claim you changed and link your evidence. Preserve credit for earlier work.
2. Open a pull request against `main`. Mark it ready for review when you are ready to publish.
3. As the pull request author, post a new conversation comment containing exactly `/merge`. The [workflow](.github/workflows/publish-notes.yml) checks the proposed merge and squash-merges eligible changes without waiting for a reviewer.

### Eligible files

The four collections are [equivalences](equivalences/), [mixing times](mixing-times/), [thermal area laws](thermal-area-law/), and [2D Gibbs states](2d-gibbs/).

- **Proofs and tables** can be added or edited in the collections, including their `README.md` tables. Supported formats are `.md`, `.tex`, `.typ`, `.pdf`, `.tsv`, `.csv`, and `.xlsx`. Use letters, digits, underscores, and hyphens for directory and file names. File names may also contain periods. Keep source files and their rendered versions consistent.
- **Notes** go directly in a collection’s `notes/` folder. Use a lowercase filename such as `critical-dilution-check.md` and the [template below](#note-template). You may also correct existing notes and their index.
- **Lean proofs eligible for automatic publication** belong in `equivalences/lean/Gibbs.lean` or `equivalences/lean/Gibbs/**/*.lean`. Import each new module directly or indirectly from `Gibbs.lean`. Any Lean edit requires verification of the entire pull request before it can merge.
- **Maintainer review** applies to all other changes, including deletions, renames, executable files, scripts, workflows, the top-level README, contribution rules, and everything else in the Lean project. This keeps the toolchain, dependency pins, audit, and archived verification records separate from community edits.

### Lean verification

The workflow builds the proposed merge in isolation with the pinned toolchain. It runs `lake build Gibbs` and `lake env lean Audit.lean`, checks module coverage, and requires the listed theorems to pass the transitive axiom audit. Only `propext`, `Quot.sound`, and `Classical.choice` are allowed. See the [local build instructions](equivalences/lean/README.md#reproduce-the-checks).

A passing run checks the formal statements as submitted. Explain any change to a theorem’s hypotheses or conclusion in your pull request. The [audit report](equivalences/lean/Verification.txt) and [checksums](equivalences/lean/SHA256SUMS) describe the Lean sources for the 43 verified results. Run `lake env lean CheckTables.lean` from [the Lean project](equivalences/lean/) to check each table statement. Use the workflow run for evidence about later revisions.

### If your pull request stays open

Check the [workflow runs](https://github.com/xiaotai-yang/open-math-physics/actions/workflows/publish-notes.yml). A failed, cancelled, or incomplete Lean check blocks publication. If the proposed merge changed during verification, resolve any conflicts and post a fresh `/merge` comment. Editing a previous comment does not start a new run.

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

Self-published changes are unreviewed and can contain errors. Keep mathematical disagreements specific, evidence-based, and respectful.

| Status | Requirements |
| --- | --- |
| **Unreviewed** | Default for every self-published change. Anyone may challenge a claim by citing a specific failed step with a calculation or reference; preserve original credit when correcting a note. |
| **Independently reviewed** | Must link to a public review naming the reviewer, exact claim, git revision, and checks performed. A second answer from an AI model alone does not establish independent review. |
| **Formally checked** | Must state the exact theorem, assumptions, toolchain, reproducible build/audit command, and any axioms used, and explain how the formal statement matches the physical question. Scope this label strictly to the checked statement. Formal Lean sources live in [equivalences/lean/](equivalences/lean/) and [mixing-times/lean/](mixing-times/lean/). See the [list of checked mixing laws](mixing-times/README.md#four-mixing-laws-checked-in-lean) for the precise scope. |

### Computations and AI attribution

- **Numerical or symbolic computations:** Report all parameters, software versions, random seeds (where applicable), expected output, and error estimates. Keep large datasets and generated build products outside the repository.
- **AI usage:** Recording model names, dates, and approximate usage can help others compare methods (reporting cost is optional). Never include API keys, credentials, or billing records.
- **Status updates:** Anyone can update research tables. Link the public evidence for each status change, and distinguish proposed results from independently reviewed or formally checked claims.
