#!/bin/bash
# usage: commit.sh message-file Name1 Name2 ... : commit GibbsDepth.lean and the given modules and push
cd /home/user/open-math-physics || exit 1
P=2d-gibbs/thermal-sre/nearest-neighbor/lean; m=$1; shift
git add $P/GibbsDepth.lean; for f in "$@"; do git add $P/GibbsDepth/$f.lean || exit 1; done
# every imported module must be tracked
for i in $(grep -oE '^import GibbsDepth\.[A-Za-z0-9]+' $P/GibbsDepth.lean | sed 's/import GibbsDepth\.//'); do git ls-files --error-unmatch $P/GibbsDepth/$i.lean >/dev/null 2>&1 || { echo "UNTRACKED IMPORT $i"; exit 1; }; git diff --quiet -- $P/GibbsDepth/$i.lean || echo "note: $i has uncommitted changes"; done
git commit -q -F "$m" && for t in 1 2 3 4; do git push -q origin claude/gibbs-depth-lean && break; sleep $((2**t)); done; git log --oneline -1; git status -sb | head -1
