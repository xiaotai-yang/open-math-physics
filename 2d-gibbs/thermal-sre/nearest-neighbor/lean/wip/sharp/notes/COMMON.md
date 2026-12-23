# Rules for the helpers of phase T1 (sharp depth)
Read in this order: ../HELPERS.md (setup, rules: all of them apply), ../SHARP_T1.md (master document), then your brief.
- Project dir: /home/user/open-math-physics/2d-gibbs/thermal-sre/nearest-neighbor/lean. Everything in GibbsDepth/ is proved and may be imported.
- Edit ONLY your own files. New files are not imported by GibbsDepth.lean until the coordinator integrates them. Never commit or push.
- STATEMENTS FIRST: write your definitions and main statements (with `sorry`) as a compiling Lean file within your first hour, check that they are
  strong enough for the step that uses them and true (test edge cases, small parameters, constants), and put them with a short explanation into
  /tmp/claude-0/s/988028553496/scratchpad/sharp/<YOUR NAME>.md. Then prove. Remove every `sorry` before you report.
- You own the design of your part. If the master document is wrong or a simpler way exists, take the better way, say so in your notes, and tell the
  helpers who depend on it (SendMessage by name). Do not ask the coordinator for routine decisions.
- Constants: what matters is WHICH parameters a constant depends on. Prefer explicit polynomial bounds ("PolyBound", "exists C K") to explicit numbers.
- One Lean process at a time per helper (4 cores, 15 GB for everybody). Split files above ~1500 lines. Avoid `maxHeartbeats` above 1000000.
- Keep files general and short. Reuse the library: grep before you prove.
- Final report: the main statements verbatim, files, line counts, axioms check, deviations, open points. Be exact about what is not done.
Addresses: AGENTS.md in this directory.
Helpers: TOP (updates, final theorem), FMT (format of sparse expansions, projection formula), GEO (geometry and preparation of the key), CLS (classical
tools, sorting), CUT (label cut, interpreter), SUZ (product formula), LEG (interval and leg expansions), COD (exact codes), GRD (graded blocks and
transport), CHG (lead of the change of scale with circuits).
