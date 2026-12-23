# How to resume the sharp depth (paused on 23 December 2026)

GOAL. Theorem 1 of the paper: depth C E / log(2 + E), E = log(2L/eps), for E <= L^2 / [1 + log(2 + L)]^p. In `main`: the weaker
theorem `polylog_depth` (depth a power of E, E <= L^c0), and everything below that is marked PROVED.

WHAT IS PROVED ABOUT THE SHARP DEPTH: reductions, all in SharpReduction.lean. `sharp_large_depth_of_open`: the sharp depth on large
tori from four open statements. `slack_depth_of_open`: the sharp depth for E <= L^(2 - kappa), every kappa > 0, from seven open
statements. Nothing is an axiom; every open statement is an explicit hypothesis. The table in the README (section "What is left for
Theorem 1") says what is proved towards each of them. All finished files are in the library; only the four files in `lean/` are not.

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
   `exists_update_approx` are missing (drafts/ser). Probably the shortest open item. The theorem should be called `serial_preparation`.
5. `TorusExpansions` (SmallInputs.lean): SMALL.md, FMT.md; the version of 2. for a whole small torus.
6. Phase X, L^(2 - kappa) <= E <= L^2/(log L)^p: only designs, XW.md (last section) and PHASEX.md. Needed for the full range of Theorem 1.

FILES. `lean/`: the four files that are not finished; they belong into GibbsDepth/ next to the other files. GateWords.lean has 1 sorry,
FarLetters.lean 11, RegionClassical.lean 5, RegionNumbers.lean 6. `notes/`: the notes, COMMON.md has the working rules. `drafts/`: scratch
files that the notes refer to. `tools/`: the scripts that checked, integrated and audited the files (paths of the old container).
The older files next to this folder belong to an earlier stage and are not needed.
