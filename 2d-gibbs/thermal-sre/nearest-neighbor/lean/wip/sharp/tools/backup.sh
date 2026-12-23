#!/bin/bash
# save all uncommitted Lean files, the design notes, the drafts and the tools on the branch claude/gibbs-depth-wip (folder wip/sharp), without touching the working copy
cd /home/user/open-math-physics || exit 1
P=2d-gibbs/thermal-sre/nearest-neighbor/lean; B=claude/gibbs-depth-wip; S=/tmp/claude-0/s/988028553496/scratchpad
git fetch -q origin $B; export GIT_INDEX_FILE=$(mktemp -u /tmp/idx.XXXX); git read-tree FETCH_HEAD
git rm -rq --cached --ignore-unmatch $P/wip/sharp >/dev/null 2>&1
add() { [ -f "$1" ] || { echo "missing: $1"; return; }; h=$(git hash-object -w "$1"); git update-index --add --cacheinfo 100644,$h,"$2"; }
for f in $(env -u GIT_INDEX_FILE git status --short -uall $P/GibbsDepth | awk '{print $2}') "$@"; do add "$f" "$P/wip/sharp/lean/$(basename $f)"; done
for f in $S/sharp/*.md $S/SHARP2.md $S/SHARP_T1.md; do add "$f" "$P/wip/sharp/notes/$(basename $f)"; done
for f in $S/opb/corr/*.lean $S/opb/corr/build.sh; do add "$f" "$P/wip/sharp/drafts/opb/$(basename $f)"; done
for f in $S/ser/T9_tested.lean $S/ser/depth_bound_draft.lean.txt; do add "$f" "$P/wip/sharp/drafts/ser/$(basename $f)"; done
add $S/rec/GateRecords_draft.lean $P/wip/sharp/drafts/rec/GateRecords_draft.lean
add $S/geo2/NEXT_exists_program.md $P/wip/sharp/drafts/geo/NEXT_exists_program.md
add $S/chg/chain.lean $P/wip/sharp/drafts/chg/chain.lean
for f in $S/sharp/rgn/new/RgnList.lean $S/sharp/rgn/sand.sh $S/sharp/rgn/sl.sh; do add "$f" "$P/wip/sharp/drafts/rgn/$(basename $f)"; done
add $S/sharp/suz/trunc_proofs_draft.lean $P/wip/sharp/drafts/suz/trunc_proofs_draft.lean
add $S/sharp/cls/Demo.lean $P/wip/sharp/drafts/cls/Demo.lean
for f in /opt/lean/*.sh; do add "$f" "$P/wip/sharp/tools/$(basename $f)"; done
T=$(git write-tree); rm -f $GIT_INDEX_FILE; unset GIT_INDEX_FILE
if [ "$T" = "$(git rev-parse FETCH_HEAD^{tree})" ]; then echo "nothing new"; exit 0; fi
C=$(git commit-tree $T -p FETCH_HEAD -F - <<'M'
Save unfinished work on the sharp depth, the design notes and a guide for resuming

Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01ADyDfAo8J2x4yQL8kWRs5x
M
)
git push -q origin $C:refs/heads/$B && echo "saved: $(git ls-tree -r --name-only $C $P/wip/sharp | wc -l) files, commit ${C:0:7}"
