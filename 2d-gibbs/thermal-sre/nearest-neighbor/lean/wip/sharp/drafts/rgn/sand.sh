#!/bin/bash
# compile modules rgn/new/<M>.lean into the sandbox as GibbsDepth.<M>, in the given order
source /opt/lean/env.sh
P=/home/user/open-math-physics/2d-gibbs/thermal-sre/nearest-neighbor/lean
S=/tmp/claude-0/s/988028553496/scratchpad/sharp/rgn/sand
N=/tmp/claude-0/s/988028553496/scratchpad/sharp/rgn/new
cd $P
LP=$(lake env printenv LEAN_PATH)
mkdir -p $S/GibbsDepth
if [ "$1" = "init" ]; then
  rm -rf $S/GibbsDepth; mkdir -p $S/GibbsDepth
  for f in $P/.lake/build/lib/lean/GibbsDepth/*.olean; do ln -s $f $S/GibbsDepth/; done
  shift
fi
for m in "$@"; do
  rm -f $S/GibbsDepth/$m.olean
  mkdir -p $S/src/GibbsDepth; cp $N/$m.lean $S/src/GibbsDepth/$m.lean
  START=$(date +%s)
  LEAN_PATH=$S:$(echo $LP | tr ':' '\n' | grep -v "nearest-neighbor/lean/.lake/build" | tr '\n' ':') \
    timeout ${TMO:-1500} lean -DautoImplicit=false --root=$S/src -o $S/GibbsDepth/$m.olean $S/src/GibbsDepth/$m.lean > $S/$m.log 2>&1
  END=$(date +%s)
  if grep -q "error" $S/$m.log || [ ! -f $S/GibbsDepth/$m.olean ]; then echo "FAIL $m ($((END-START))s)"; grep -A${LINES_MAX:-12} "error" $S/$m.log | head -${LINES_MAX2:-80} | cut -c1-${CW:-260}; exit 1; else echo "OK $m $((END-START))s, $(grep -c "declaration uses" $S/$m.log) sorry, $(grep -c warning $S/$m.log) warnings"; fi
done
