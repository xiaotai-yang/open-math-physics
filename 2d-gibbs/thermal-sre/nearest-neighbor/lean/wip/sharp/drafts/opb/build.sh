#!/bin/bash
# concatenate the GW1 part of GateWords (without layer 2 and the sorried theorem) with my body files
P=/home/user/open-math-physics/2d-gibbs/thermal-sre/nearest-neighbor/lean
S=/tmp/claude-0/s/988028553496/scratchpad/opb/corr
G=$P/GibbsDepth/GateWords.lean
python3 - "$G" "$S" "$@" <<'PY'
import sys,re
g,s=sys.argv[1],sys.argv[2]; bodies=sys.argv[3:]
t=open(g).read()
i0=t.index("noncomputable section")
i1=t.index("end TermLabels")+len("end TermLabels\n")
i2=t.index("/-! ### The change of a correction -/")
i3=t.index("/-- **The correction as a sum over configurations (GW1).**")
t=t[i0:i1]+"\n"+t[i2:i3]+"end Scales\n\nend GibbsDepth\n"
# imports
t=re.sub(r"^import .*\n","",t,flags=re.M)
t=t.rstrip()
assert t.endswith("end GibbsDepth")
t=t[:-len("end GibbsDepth")]
out="import GibbsDepth.LegWords\nimport GibbsDepth.ThermalList\nimport GibbsDepth.StepWords\nimport GibbsDepth.GateSums\n"+t
for f in bodies: out+="\n"+open(s+"/"+f).read()
out+="\nend GibbsDepth\n"
open(s+"/all.lean","w").write(out)
PY
source /opt/lean/env.sh; cd $P; lake env lean $S/all.lean 2>&1 | grep -v "^warning\|linter\|^$\|Hint\|Note" | head -${LINES_MAX:-60}
