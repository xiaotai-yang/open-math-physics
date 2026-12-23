#!/bin/bash
# usage: add.sh Name1 Name2 ... : check new files of the library, scan for gaps, add the imports, run the audit
source /opt/lean/env.sh
cd /home/user/open-math-physics/2d-gibbs/thermal-sre/nearest-neighbor/lean || exit 1
for f in "$@"; do
  LINES_MAX=5 /opt/lean/chk.sh GibbsDepth/$f.lean | tee /tmp/add.out; grep -q '^OK .* 0 sorry' /tmp/add.out || { echo "NOT ADDED: $f"; exit 1; }
  if grep -nE '\bsorry\b|^axiom|native_decide|implemented_by|\bunsafe\b|set_option maxHeartbeats 0' GibbsDepth/$f.lean; then echo "SUSPICIOUS: $f"; exit 1; fi
  for i in $(grep -oE '^import GibbsDepth\.[A-Za-z0-9]+' GibbsDepth/$f.lean | sed 's/import //'); do grep -q "^import $i$" GibbsDepth.lean || echo "$@" | tr ' ' '\n' | grep -qx "${i#GibbsDepth.}" || { echo "MISSING IMPORT $i of $f"; exit 1; }; done
  grep -q "^import GibbsDepth.$f$" GibbsDepth.lean || echo "import GibbsDepth.$f" >> GibbsDepth.lean
done
LINES_MAX=20 /opt/lean/integrate.sh
