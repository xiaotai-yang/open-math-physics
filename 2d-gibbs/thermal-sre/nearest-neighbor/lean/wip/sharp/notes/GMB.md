# GMB: GramBlocksStatement (Lemma 23 + Lemma 33 with blocks), for CHG

Files: GibbsDepth/GramBlocksAux.lean (series, Lemma 33 with projections, compression, cost bookkeeping),
       GibbsDepth/GramBlocks.lean (`theorem gramBlocks (q) [NeZero q] (hq : 2 ≤ q) : GramBlocksStatement q`).

## Statement (12:30, agreed with CHG, now in ColumnEncoders.lean)
Three corrections to the first version (sent to CHG 12:25, all accepted):
1. work C (w + #Sout + log(N+2) + 1): B, W act off Sout for every content of Sout, the compression to blank Sout needs
   a blank copy of Sout. Without #Sout the statement would let dirty spins replace blank spins (G using the blank Sin as work
   after a swap), which is open (catalytic computation).
2. depth contains w (HasBlock.sum costs a factor |V| + w).
3. depth linear in d: C (w + N + |V| + 1)^C (d + 1) (CHG's format F*T).
CHG also took the stronger order: B, Bi, W from norm hypotheses only, then the blocks for every Delta', delta, N.

## Construction (all exact objects are power series in exact data)
P = letterProj Sin 0, Pi = letterProj Sout 0, L = L0 + EL, M = M0 + EM.
ELp = L0†EL + EL†L0 + EL†EL (= L†L - P), EMp likewise, Delta = ELp - EMp.
S(a, X) = sum_k choose(a,k) X^k (binomial series, |choose(a,k)| <= 1 for |a| <= 1), S(a,X) S(b,X) = S(a+b,X) (Vandermonde).
GLm = S(-1/2, ELp), A = L GLm (A†A = P), Y1 = Cf†EL GLm (= Cf†A, small), Ki1 = P S(-1, -Y1) (inverse of P - Cf†A on ran P),
U1 = 1 - (A - Cf) Ki1 (A - Cf)† (Lemma 33 with a projection P in place of 1: U1 A = Cf, unitary).
GMi = S(-1, EMp), D = M GMi (M†D = P), X = D Delta D†, Qh = S(1/2, X), Qmh = S(-1/2, X).
Bp = Qh M GLm (Bp†Bp = P since M†(1+X)M = L†L), Y2 = Bp†Cf = GLm (EM†Cf + M†(Qh-1)Cf) (small), Ki2 = P S(-1,-Y2),
U2 = 1 - (Cf - Bp) Ki2 (Cf - Bp)† (U2 Cf = Bp). W0 = U2 U1: W0 L = Qh M.
cmp Y = extendOp e ((addWord e 0)† Y (addWord e 0)), e : Sout^c -> V. B = cmp Qmh, Bi = cmp Qh, W = cmp W0.
Blocks: truncated series (HasBlock.powerSum), products with reuse, sums; error <= C0 (delta + 2^-N) by Lipschitz bounds of
the truncated series; W by HasBlock.amplify of cmp of the approximation of W0.
Cost bookkeeping: depth s^(16 + j c) (d+1), work w + (1 + 2j) l, s = |V| + w + N + 6, l = log2(N+2) + 3, c = 21 + 8 clog2(144 q^2),
j = level (B - 1 at level 8, W0 at level 18).

## Status
DONE. `theorem gramBlocks (q : ℕ) [NeZero q] (hq : 2 ≤ q) : GramBlocksStatement q` (GramBlocks.lean, 977 lines;
GramBlocksAux.lean, 788 lines). Both build with chk.sh, 0 sorry, axioms propext, Classical.choice, Quot.sound.
Checked against the final statement in ColumnEncoders.lean (with PV's approximate blocks EL', EM').
Constant C = Cst q = 5e7 * 6^(16 + 18 c), c = cst q = 21 + 8 clog2(144 q^2) (also the exponent, as the statement
uses one C). `Disjoint Sin Sout` unused. B, Bi, W need only C >= 1000; ||B-1|| + ||Bi-1|| <= 64 ||Delta||.
Not imported by GibbsDepth.lean yet. Imports: GramBlocksAux <- ColumnEncoders, Mathlib.RingTheory.Binomial.
