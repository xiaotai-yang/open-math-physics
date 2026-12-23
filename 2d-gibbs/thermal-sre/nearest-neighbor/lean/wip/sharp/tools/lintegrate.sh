#!/bin/bash
# usage: lintegrate.sh : check the root file of LocalExpectations and run the audit; exit status 0 only if both succeed
source /opt/lean/env.sh
cd /home/user/open-math-physics/2d-gibbs/local-expectations/lean || exit 1
out=$(LINES_MAX=${LINES_MAX:-30} /opt/lean/lchk.sh LocalExpectations.lean); echo "$out"
echo "$out" | grep -q '^OK LocalExpectations.lean 0 sorry' || { echo "ROOT FAILED"; exit 1; }
aud=$(lake env lean Audit.lean 2>&1 | tail -1); echo "$aud"
echo "$aud" | grep -q 'Axiom dependencies are \[propext' || { echo "AUDIT FAILED"; exit 1; }
