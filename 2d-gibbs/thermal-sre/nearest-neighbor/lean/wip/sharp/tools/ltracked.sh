#!/bin/bash
# Every imported module of the two Lean projects must be tracked by git.
cd /home/user/open-math-physics/2d-gibbs
bad=0
for d in local-expectations/lean thermal-sre/nearest-neighbor/lean; do
  for f in $(git ls-files "$d/*.lean"); do
    for m in $(grep -h '^import \(LocalExpectations\|GibbsDepth\)\.' "$f" | awk '{print $2}'); do
      p="$(echo $m | tr . /).lean"
      case $m in LocalExpectations.*) q="local-expectations/lean/$p";; *) q="thermal-sre/nearest-neighbor/lean/$p";; esac
      git ls-files --error-unmatch "$q" >/dev/null 2>&1 || { echo "untracked: $m (imported by $f)"; bad=1; }
    done
  done
done
[ $bad = 0 ] && echo "all imported modules are tracked"
exit $bad
