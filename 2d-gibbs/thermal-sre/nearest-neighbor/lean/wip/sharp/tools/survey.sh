#!/bin/bash
# survey of the working files: lines, sorries, time of the last change
cd /home/user/open-math-physics/2d-gibbs/thermal-sre/nearest-neighbor/lean
date +%H:%M; uptime | sed 's/.*load/load/'; free -g | sed -n 2p
for g in $(git status --short . | awk '{print $2}' | sed 's/.*GibbsDepth\//GibbsDepth\//' | grep '^GibbsDepth/.*lean$'); do printf "%s %5s lines %3s sorry  %s\n" "$(date -r $g +%H:%M)" "$(wc -l < $g)" "$(grep -c '\bsorry\b' $g)" "$g"; done | sort
ls -la --time-style=+%H:%M /tmp/claude-0/s/988028553496/scratchpad/sharp/*.md | awk '{print $6,$5,$7}' | sed 's/.*scratchpad.sharp.//;s/^/  /' | tr '\n' ' '; echo
