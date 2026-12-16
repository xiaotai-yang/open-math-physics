"""Inspect the proposed merge using GitHub metadata only. Run from the default branch."""
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

COLLECTIONS = {"2d-gibbs", "equivalences", "mixing-times", "thermal-area-law"}
LEAN = "equivalences/lean/"
PROOF = re.compile(r"(?:[A-Za-z0-9_-]+/)*[A-Za-z0-9_-][A-Za-z0-9_.-]*\.(?:tex|typ|pdf|tsv|csv|xlsx|md)")
MODULE = re.compile(r"Gibbs(?:/[A-Za-z_][A-Za-z0-9_]*)*\.lean")


def api(path, body=None):
    args = ["gh", "api", "repos/" + os.environ["GITHUB_REPOSITORY"] + "/" + path]
    if body is not None:
        args += ["--method", "PUT", "--input", "-"]
    return json.loads(subprocess.check_output(
        args, input=json.dumps(body).encode() if body is not None else None))


def leaves(sha):
    result = api("git/trees/" + sha + "?recursive=1")
    if result["truncated"]:
        raise SystemExit("Cannot verify a partial tree.")
    return {e["path"]: (e["mode"], e["type"], e["sha"])
            for e in result["tree"] if e["type"] != "tree"}


def validate(before, after):
    changed = {path for path in before.keys() | after.keys()
               if before.get(path) != after.get(path)}
    if not changed:
        raise SystemExit("No research changes found.")
    lean = False
    for path in sorted(changed):
        if path not in after or after[path][:2] != ("100644", "blob"):
            raise SystemExit("Only additions and edits to regular files qualify.")
        collection, _, name = path.partition("/")
        if path.startswith(LEAN):
            if not MODULE.fullmatch(path[len(LEAN):]):
                raise SystemExit("Only Gibbs proof modules qualify in the Lean project.")
            lean = True
        elif collection not in COLLECTIONS or not PROOF.fullmatch(name):
            raise SystemExit(f"Outside the research file policy: {path!r}")
        elif name.startswith("notes/") and not (
            re.fullmatch(r"notes/[a-z0-9][a-z0-9-]*\.md", name) or name == "notes/README.md"
        ):
            raise SystemExit("Use a lowercase Markdown slug directly under notes/.")
    return lean


def inspect(event):
    target = "pulls/" + str(event["issue"]["number"])
    for _ in range(10):
        pr = api(target)
        if (not event["issue"].get("pull_request") or
                event["comment"]["user"]["id"] != pr["user"]["id"] or
                event["comment"]["body"] != "/merge" or pr["state"] != "open" or
                pr["draft"] or pr["base"]["ref"] != "main"):
            raise SystemExit("Only the author of a ready PR to main may publish.")
        if pr["mergeable"] is False:
            raise SystemExit("Resolve merge conflicts and comment /merge again.")
        if pr["mergeable"] and pr["merge_commit_sha"]:
            merge = api("git/commits/" + pr["merge_commit_sha"])
            if [p["sha"] for p in merge["parents"]] == [pr["base"]["sha"], pr["head"]["sha"]]:
                break
        time.sleep(3)
    else:
        raise SystemExit("GitHub has no current test merge. Retry /merge.")
    before = leaves(pr["base"]["sha"])
    after = leaves(merge["sha"])
    lean = validate(before, after)
    return {"head": pr["head"]["sha"], "merge": merge["sha"],
            "tree": merge["tree"]["sha"], "lean": str(lean).lower()}


def publish(event, expected_head, expected_tree, check):
    current = inspect(event)
    if current["head"] != expected_head or current["tree"] != expected_tree:
        raise SystemExit("The PR or main changed. Comment /merge to check the new revision.")
    if check != ("success" if current["lean"] == "true" else "skipped"):
        raise SystemExit("Required verification did not pass.")
    number = event["issue"]["number"]
    result = api(f"pulls/{number}/merge", {
        "merge_method": "squash", "sha": expected_head,
        "commit_title": f"Community research contribution (#{number})",
        "commit_message": "Self-published by the pull request author without peer review."
    })
    if not result["merged"]:
        raise SystemExit("Merge failed. Resolve conflicts and retry /merge.")
    print("Published", result["sha"])


if __name__ == "__main__":
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    if sys.argv[1:] == ["inspect"]:
        result = inspect(event)
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            for key, value in result.items():
                print(f"{key}={value}", file=out)
    elif sys.argv[1] == "publish":
        publish(event, *sys.argv[2:])
    else:
        raise SystemExit("Expected inspect or publish")
