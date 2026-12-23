#!/bin/bash
# check a scratch file against the sandbox oleans; prints the errors (from the first one on)
source /opt/lean/env.sh
P=/home/user/open-math-physics/2d-gibbs/thermal-sre/nearest-neighbor/lean
S=/tmp/claude-0/s/988028553496/scratchpad/sharp/rgn/sand
cd $P
LP=$(lake env printenv LEAN_PATH)
START=$(date +%s)
OUT=$(LEAN_PATH=$S:$(echo $LP | tr ':' '\n' | grep -v "nearest-neighbor/lean/.lake/build" | tr '\n' ':') timeout ${TMO:-1500} lean -DautoImplicit=false "$@" 2>&1)
END=$(date +%s)
echo "$OUT" | grep -q "error" && { echo "ERRORS ($((END-START))s)"; echo "$OUT" | awk '/error/{p=1} p' | head -${HL:-80} | cut -c1-${CW:-240}; } || echo "NO ERRORS ($((END-START))s, $(echo "$OUT" | grep -c "declaration uses") sorry)"
[ -n "$SHOWALL" ] && echo "$OUT" | head -${HL:-80} | cut -c1-${CW:-240}
