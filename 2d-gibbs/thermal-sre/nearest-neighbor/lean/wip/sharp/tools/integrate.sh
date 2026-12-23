#!/bin/bash
# usage: integrate.sh : check the root file and run the audit; exit status 0 only if both succeed
source /opt/lean/env.sh
cd /home/user/open-math-physics/2d-gibbs/thermal-sre/nearest-neighbor/lean || exit 1
out=$(LINES_MAX=${LINES_MAX:-30} /opt/lean/chk.sh GibbsDepth.lean); echo "$out"
echo "$out" | grep -q '^OK GibbsDepth.lean 0 sorry' || { echo "ROOT FAILED"; exit 1; }
aud=$(lake env lean Audit.lean 2>&1 | tail -1); echo "$aud"
echo "$aud" | grep -q 'Axiom dependencies are \[propext, Quot.sound, Classical.choice\]' || { echo "AUDIT FAILED"; exit 1; }
