# Addresses for SendMessage (use the id in `to`)
TOP  a49074ced2110dd46
FMT  adcd54b7182d4ab92
GEO  aa848950407a9694a
CLS  a241c6f7e0cc6768b
CUT  ae811e3cc16c4149b
SUZ  afae8395d6a768a3b
LEG  ab0859511d134e34e
COD  a4b2b457568eb302f
GRD  ac94473005b6a85ae
CHG  a82ac83b0a014fdd0
Keep messages short: what you need or offer, the exact statement, the file. Read the other helper's notes sharp/<NAME>.md first.
PHY  a4fd86a05321f20ca   (physical circuits for ideal unitaries, part C of CHG.md)
ROOM a9a029c17a450fc78   (room-making with exact blocks, part A of CHG.md)
Status 12:00: SUZ and GEO are finished with their first tasks and integrated (imports are in GibbsDepth.lean). GEO now assembles EXEC with CUT.
VIS  a212680c18d2bc328   (StagesStatement, part H3 of CHG)
OPB  ae9f97a0c2115aca7   (OperatorBlocks, Part A of LEG)
CHN  a8c7a962713144599   (ChainBlocks, Part C of LEG)
Status 12:06: IntervalDyson, DriftDyson, FrameSteps, ResidualBlocks, KeyPreparation, ExecGeometry(Aux) are integrated.
SER  a32cb38a154626931   (serial global update for small tori, SerialUpdate.lean)
Status 12:15: CLS is finished (ClassicalCircuits, Fast, Digits, SortingNetwork, Scans, Tables, Groups, Join, Blocks are being integrated).
GMB  af8c08988d344796d   (GramBlocksStatement, GramBlocks.lean, for CHG)
PAR  a5a5fc5df3f3a20f9   (parallel global update for small tori, ParallelUpdate.lean)
Status 12:25: TOP is finished: SharpLargeTheorem and ReachAbove (all L >= C0 reach) from the inputs (a), (b).
ITR  a90ee12ea33fe0110   (iteration x -> l1 -> l: CircuitStepStatement -> CircuitScalesStatement, ScaleIteration.lean)
Status 12:30: TOP works on sharp/SMALL.md (all tori with power slack); SUZ takes over StepWords from LEG.
REC  a5443aca23c5e2900   (records of the thermal gates, GW2 of LEG, GateRecords.lean)
PV   a426409836ac41a65   (one visit on a patch, PatchVisit*.lean; leads PAR and COD for its parts)
TV   af5ce4fb8a88d036f   (visits on the torus: PatchVisitStatement -> VisitsStatement, CircuitVisitsTorus.lean)
Status 12:55: PAR's ParallelUpdate is integrated; PAR now proves the exact average for PV (PatchVisitAverage.lean); COD the blocks of the columns (PatchVisitBlocks.lean).
MACHINE: 4 cores for everybody, load is about 10. One Lean process per helper; no full rebuilds; work in small files; think on paper before you compile.
RGN  a00d50b22574239d2   (takes over CLS's RegionClassical.lean and RegionNumbers.lean)
Status 13:30: R1 of LEG is FALSE (nuF complex). Resolution: only FAR letters are conjugated, NEAR letters join the dense factors (see LEG.md, coordinator's message).
PAR now does R1 and R3 of the graded transport; GRD R2 and R4; SUZ the far-letter estimates (FarLetters.lean) for LEG.
REX  ac87fe6936f548eaf   (region executor after CUT: RegionCircuitsPoly, steps A-F of CUT.md §3.3)
Status 13:37: CUT, CLS, TOP, VIS, TV, GMB finished their tasks; COD free. Integrated: up to CircuitVisitsTorus, GramBlocks, StepWords (266 modules).
