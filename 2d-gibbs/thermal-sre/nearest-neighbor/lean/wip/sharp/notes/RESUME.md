# How to resume the sharp depth (paused on 23 December 2026)

GOAL. Theorem 1 of the paper: depth C E / log(2 + E), E = log(2L/eps), for E <= L^2 / [1 + log(2 + L)]^p. In `main`: the weaker
theorem `polylog_depth` (depth a power of E, E <= L^c0), and everything below that is marked PROVED.

WHAT IS PROVED ABOUT THE SHARP DEPTH: reductions. `sharp_large_depth_of_inputs` (FastUpdates.lean): the sharp depth for all tori with
L >= C0 E / log(2 + E), from `CircuitAmplitudes` and `FastPhases`. `slack_depth_of_inputs` (SmallTorus.lean): the sharp depth for
E <= L^(2 - kappa), every kappa > 0, from the five inputs `CircuitScalesStatement`, `FastPhases`, `ExecTheorem`,
`SerialPreparationStatement`, `TorusExpansions`. Nothing is an axiom; every input is an explicit hypothesis.

OPEN STATEMENTS (each has a definition in Lean, and a notes file with the paper proof, the state and the next step):
1. `CircuitScalesStatement`, from three open statements (chain checked in drafts/chg/chain.lean):
   a. `GradedTransportStatement` (GradedTransport.lean): GRD.md (last section first), PAR.md, TV.md. The riskiest part is (d).
   b. `RoomStatement` (ScaleCircuits.lean): ROOM.md; all pieces are proved, the assembly `room` is missing.
   c. `PhysicalFramesStatement` (ScaleCircuits.lean): PHY.md; the algebra is proved, the geometry is missing.
2. `ThermalExpansions` (SparseInputs.lean), which gives `FastPhases`: LEG.md section 9 (design), OPB.md, SUZ.md, REC.md, CHN.md; the last
   step to `FastPhases` is `fastPhases_of`, FMT.md.
3. `ExecTheorem` (ExecStatement.lean), from `Exec.RegionCircuitsPoly` (ExecCells.lean): GEO.md (assembly), CUT.md section 3.3 (steps A to F of
   the region circuits), CLS.md section 6 (classical data).
4. `SerialPreparationStatement` (SerialUpdate.lean): SER.md; the executor is proved, a depth bound and the application of
   `exists_update_approx` are missing (drafts/ser). Probably the shortest open item.
5. `TorusExpansions` (SmallInputs.lean): SMALL.md, FMT.md; the version of 2. for a whole small torus.
6. Phase X, L^(2 - kappa) <= E <= L^2/(log L)^p: only designs, XW.md (last section) and PHASEX.md. Needed for the full range of Theorem 1.

FILES. `lean/`: the unfinished Lean files at the pause (they belong into GibbsDepth/ next to the files of `main`). GateWords.lean has 1 sorry,
FarLetters.lean 11, RegionClassical.lean 5, RegionNumbers.lean 6. `notes/`: the notes, COMMON.md has the working rules. `drafts/`: scratch
files that the notes refer to. `tools/`: the scripts that checked, integrated and audited the files (paths of the old container).
