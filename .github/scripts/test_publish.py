import unittest
from unittest.mock import patch

import publish

OLD = ("100644", "blob", "old")
NEW = ("100644", "blob", "new")
PROOF = "mixing-times/proofs/README.md"
LEAN = "equivalences/lean/Gibbs/Tables/Core.lean"


class PolicyTests(unittest.TestCase):
    def test_public_research(self):
        for path in (PROOF, "2d-gibbs/notes/partial-result.md", "thermal-area-law/square-root.tex",
                     "equivalences/README.md", "equivalences/gibbs-verification-status.xlsx",
                     "mixing-times/proofs/Roots.tsv", "2d-gibbs/thermal-circuits.pdf",
                     "mixing-times/proofs/Earlier-inputs/Mixed-sign-Heisenberg.typ"):
            with self.subTest(path=path):
                self.assertFalse(publish.validate({}, {path: NEW}))
                self.assertFalse(publish.validate({path: OLD}, {path: NEW}))

    def test_lean_required_even_in_mixed_pull_requests(self):
        for path in (LEAN, "equivalences/lean/Gibbs.lean", "equivalences/lean/Gibbs/New.lean"):
            self.assertTrue(publish.validate({PROOF: OLD}, {PROOF: NEW, path: NEW}))

    def test_protected_edits(self):
        for path in ("README.md", "CONTRIBUTING.md", ".github/workflows/publish-notes.yml",
                     "equivalences/lean/Audit.lean", "equivalences/lean/lakefile.toml",
                     "equivalences/lean/lean-toolchain", "equivalences/lean/lake-manifest.json",
                     "equivalences/lean/Verification.txt", "equivalences/lean/Gibbs/Reference/NOTICE.md",
                     "equivalences/source/check_exchange.py", "mixing-times/proofs/Source/make.sh",
                     "2d-gibbs/notes/other/x.md", "mixing-times/proofs/.github/x.md",
                     "equivalences/lean/Gibbs/../Audit.lean", "thermal-area-law/test.lean"):
            with self.subTest(path=path), self.assertRaises(SystemExit):
                publish.validate({path: OLD}, {PROOF: NEW, path: NEW})

    def test_modes_and_deletions(self):
        for change in ({}, {PROOF: OLD}, {PROOF: ("120000", "blob", "x")},
                       {PROOF: ("100755", "blob", "x")}, {PROOF: ("160000", "commit", "x")}):
            with self.assertRaises(SystemExit):
                publish.validate({PROOF: OLD}, change)


class MergeTests(unittest.TestCase):
    def setUp(self):
        self.event = {"issue": {"number": 1, "pull_request": {"url": "pr"}},
                      "comment": {"user": {"id": 7}, "body": "/merge"}}
        self.pr = {"base": {"ref": "main", "sha": "base"}, "head": {"sha": "head"},
                   "user": {"id": 7}, "state": "open", "draft": False,
                   "mergeable": True, "merge_commit_sha": "candidate"}
        self.commit = {"parents": [self.pr["base"], self.pr["head"]],
                       "sha": "candidate", "tree": {"sha": "tree"}}
        self.path = PROOF
        self.writes = []
        patcher = patch.object(publish, "api", self.api)
        patcher.start()
        self.addCleanup(patcher.stop)

    def api(self, path, body=None):
        if body is not None:
            self.writes.append((path, body["sha"]))
            return {"merged": True, "sha": "ok"}
        if path == "pulls/1":
            return self.pr
        if path == "git/commits/candidate":
            return self.commit
        self.assertIn(path, ("git/trees/base?recursive=1", "git/trees/candidate?recursive=1"))
        return {"truncated": False, "tree": [{"path": self.path, "mode": "100644",
                "type": "blob", "sha": path}]}

    def test_squash_only_checked_head(self):
        publish.publish(self.event, "head", "tree", "skipped")
        self.path = LEAN
        publish.publish(self.event, "head", "tree", "success")
        self.assertEqual(self.writes, [("pulls/1/merge", "head")] * 2)

    def test_invalid_checks_and_stale_revisions(self):
        self.path = LEAN
        for check in ("skipped", "failure", "cancelled", ""):
            with self.assertRaises(SystemExit):
                publish.publish(self.event, "head", "tree", check)
        for head, tree in (("earlier", "tree"), ("head", "outdated")):
            with self.assertRaises(SystemExit):
                publish.publish(self.event, head, tree, "success")
        self.assertFalse(self.writes)

    def test_wrong_author_or_ineligible_pr(self):
        for change in ({"user": {"id": 8}}, {"draft": True}, {"state": "closed"},
                       {"base": {"ref": "elsewhere"}}, {"mergeable": False}):
            with patch.dict(self.pr, change), self.assertRaises(SystemExit):
                publish.publish(self.event, "head", "tree", "skipped")
        self.assertFalse(self.writes)


if __name__ == "__main__":
    unittest.main()
