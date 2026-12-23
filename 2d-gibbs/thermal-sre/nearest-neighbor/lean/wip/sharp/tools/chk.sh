#!/bin/bash
# usage: chk.sh File.lean ... : compile and print only errors (trimmed)
source /opt/lean/env.sh
cd /home/user/open-math-physics/2d-gibbs/thermal-sre/nearest-neighbor/lean
for f in "$@"; do
  m=$(echo "${f%.lean}" | tr / .)
  out=$(lake build "$m" 2>&1)
  if echo "$out" | grep -q 'Build completed successfully'; then echo "OK $f $(echo "$out" | grep -c "declaration uses 'sorry'\|declaration uses .sorry.") sorry"; else echo "FAIL $f"; echo "$out" | grep -vE '^(trace|warning|⚠|✔|ℹ)' | awk '/error/{p=1} p' | cut -c1-240 | head -${LINES_MAX:-60}; fi
done
