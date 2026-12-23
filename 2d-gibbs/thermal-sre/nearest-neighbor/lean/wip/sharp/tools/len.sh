#!/bin/bash
# usage: len.sh file ... : lines with more than 110 characters
python3 - "$@" <<'PY'
import sys
for f in sys.argv[1:]:
    for i,l in enumerate(open(f,encoding='utf8').read().split('\n'),1):
        if len(l)>110: print(f"{f}:{i}: {len(l)}")
        if l!=l.rstrip(): print(f"{f}:{i}: trailing blank")
PY
