# SMALL: Theorem 1 with power slack, E <= L^(2 - kappa), including small tori  (brief of the coordinator, 23 Dec)
Read SHARP2.md, last section ("Design for the small tori"), and the partial file sharp/wip/BelowThreshold.lean (`slackBelow_of_main`, compiles).
GOAL. SlackDepthTheorem q r0 : for every kappa > 0 there is C > 0 such that for all L, J, beta, eps, H with 0 <= beta, 0 < eps < 1/2 and
budget L eps <= L^(2 - kappa):  minDepth eps (H.gibbs beta) = D with D <= exp (exp (C (1 + beta J)^3)) + C reach L eps.
REGIMES (m y = exp (y^3), a0 from ReachAbove):
 R0  budget <= L^c0: polylog_ensemble / SharpLargeTheorem.
 R1  log budget >= m^a0, C0 reach <= L: ReachAbove (proved by TOP from the inputs (a), (b)).
 T2a log budget >= m^a0, reach > L / C0, budget <= L^(2-kappa): PARALLEL global update, depth C reach (reach >= L / C0, so C L is allowed).
 T3a log budget < m^a0, L^c0 < budget <= L^(2-kappa), L >= m^k0 (else exact synthesis on the torus): SERIAL global update, depth poly(E, L) exp (poly m).
INPUTS (statements exist, proofs in progress):
 (a') CircuitScalesStatement q r0 (CircuitResolution.lean, CHG): resolution with circuits at any length l, start length x, depth factor F = e^(O(x^2)).
      T2a: x = (log E)^(1/8), l = E^gamma. T3a: x = poly(m) with log log l <= x / C2; if x^p2 > E^gamma then take l = poly(m) and exact synthesis at l.
 (c)  ThermalExpansions q r0 (SparseInputs.lean, LEG): all thermal corrections of lengths in [E^gamma, E] on the whole torus (q^a >= L allowed) in one Expansion.
      Corrections longer than ~ C E / log E can be dropped (norm bound e^(-c r log r)), or do not exist because r <= L.
 (d)  PAR: ParallelUpdate.lean (global update from a RegionProgram on the whole torus) and the executor on the whole torus (GEO, CUT: ExecTheorem for Z = univ, blanks
      <= kappa' L^2, touched sites <= m poly(S)).
 (e)  SER: SerialUpdate.lean (global update from a PathSum on the whole torus, separate depth T and work S).
 (f)  FMT's calculus (SparseCalculus.lean): the product (U X)^* gprod(thermal ++ weak) (U X) - 1 on the whole torus as ONE path sum (`run`), up to e^(-aE); U = frame
      circuit, X = shift of the letters, so that the base word is 0. In T3a the weak gates have SeriesBlocks with depth F l^p and work l^p.
ASSEMBLY per branch z: the exact vector is M_z U_z |w_z>, M_z = thermal * weak = 1 + small; update of U_z |w_z> by `exists_update_approx` (KnownWord.lean);
the positive resolution gives the exact ensemble (`exactEnsemble_of_branches` or similar). Then the cases.
