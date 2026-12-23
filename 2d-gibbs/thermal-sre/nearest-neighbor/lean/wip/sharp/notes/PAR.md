# PAR: parallel global update on a torus without free sites (T2a)
STATUS: EVERYTHING BELOW IS PROVED, no sorry, axioms propext / Classical.choice / Quot.sound. Import `GibbsDepth.ParallelUpdate`.
Files: GibbsDepth/SparsePrograms.lean (31 lines, only the definition `RegionProgram.Sparse`, also imported by ExecStatement.lean),
GibbsDepth/ParallelUpdateAux.lean (587, tools), GibbsDepth/ParallelUpdate.lean (418, main theorems).

## 1. Statements
```lean
structure RegionProgram.Sparse (P : RegionProgram L q Z c R s d T) (r : ℕ) (a : ℝ) : Prop where
  diam : ∀ ρ ∈ P.rounds.flatten, DiamLE (P.Q ρ) r
  comm : ∀ κ, P.p κ ≠ 0 → ∀ ρ ∈ P.rounds.flatten, ∀ ρ' ∈ P.rounds.flatten,
    Commute (embed (P.Q ρ) (P.G ρ κ)) (embed (P.Q ρ') (P.G ρ' κ))
  touched : ∀ κ, P.p κ ≠ 0 → ∃ A : Finset (Site L), (#A : ℝ) ≤ a ∧ ∀ ρ ∈ P.rounds.flatten, SupportedOn A (embed (P.Q ρ) (P.G ρ κ))

theorem exists_parallel_circuits : ∃ α κ : ℝ, 0 < α ∧ 0 < κ ∧ ∀ (q) [NeZero q], ∃ C : ℕ, ∀ {L} [NeZero L] {Z c R s d T k} (P : RegionProgram L q Z c R s d T),
  0 < s → s ≤ L → R ≤ k * (L / s) ^ 2 → P.Sparse (L / 4) (α * L ^ 2) → T ≤ κ * L ^ 2 →
  ∃ (C₁ W : Op (Site L) q) (Y : Finset (Site L)), κ * L ^ 2 ≤ #Y ∧ HasDepth (C * L) C₁ ∧ HasDepth (C * ((k * c + 1) * (L + 1 + d * s))) W ∧
    letterProj Y 0 *ᵥ (W *ᵥ Pi.single 0 1) = C₁ *ᵥ (P.op *ᵥ Pi.single 0 1)

exists_parallel_preparation (hq : 2 ≤ q) : same hypotheses, 0 < a ≤ 5/4, 3/4 ≤ ‖v‖, ‖a • P.op |0> - v‖ ≤ δ  ⟹  a circuit V of depth C ((k c + 1) (L + 1 + d s))
  and a phase θ with ‖V|0> - θ v/‖v‖‖ ≤ C e^(-κ L²) + C δ.
exists_parallel_update (hq : 2 ≤ q) : the same for v = M F|0>, F a circuit of depth d₀, ‖a • P.op - F† M F‖ ≤ δ; depth d₀ + C(...). The conclusion has the form
  of the hypothesis of `CircuitSum.exactEnsemble`.
```
Use with ExecTheorem: R = C L²/s², so take k = 4 C, by `ParallelUpdate.regions_le : 0 < s → s ≤ n → C * n^2 / s^2 ≤ 4 * C * (n / s)^2`.
`Sparse` is monotone in r and a (not stated as a lemma; two lines).
Differences from the brief: any data set Z; diameter ≤ L/4 is enough; `comm` and `touched` only for keys with p κ ≠ 0; a round may have R ≤ k (L/s)² regions
(they are split into k rounds); 0 < s ≤ L is needed. Small L (L ≤ 3) is included.
NOT covered: products of programs (`RegionProgram.mul`) in general, since the operators of the two factors need not commute for a fixed key. One run of the
executor is one program. A product would need one more pair of stages for every factor (compress B2, move the registers back, undo C₁ on B1).

## 2. Proof on paper
Notation: |0> = word 0, Π_S = letterProj S 0, D(κ) = ∏_ρ embed (Q ρ) (G ρ κ), so P.op = ∑ p(κ) D(κ).
Boxes B1, B2 of side N = L/4 (floor) at distance > L/4 in the first coordinate: no region meets both. Lists: l₁ = regions that do not meet B2, l₂ = the others
(they do not meet B1). By `comm`, D(κ) = D₂(κ) D₁(κ).
C₁ = Lemma 40 on B1, with the clean set Y ⊆ B1, #Y ≥ κ₀ N². A ⊆ B2 with #A = T, A₁ ⊆ Y with #A₁ = T, π = permutation of the sites that exchanges A₁ and A.
REGISTERS STAY FIXED. Instead of moving the registers from A to A₁ in the middle, move the data: pulling π to the left end, the registers (key, copies, blanks of all
regions) stay in A all the time, stage B acts on the moved data π(Q ρ), ρ ∈ l₂, and π is applied at the very end. π(Q ρ) ∩ A = ∅ since Q ρ ∩ A₁ = ∅.
STEP 1 (`ParallelUpdate.exec_fixed`, generalization of `exec_block`): for places r ρ : Q ρ ↪ sites off A and a fixed circuit V off A there is a circuit W' with
   Π_A W' Π_A = (∑ p(κ) [∏_{l₂} r(G ρ κ)] V [∏_{l₁} r(G ρ κ)]) Π_A,  depth execDepth c n s d d + depth V.
   Proof as for exec_block: prepare the key and its copies in A, run l₁, V, l₂, undo. Blanks: `blank_list_prod` for the list l₂ ++ [V] ++ l₁, key: `select_element`.
   Used with V = C₁, r ρ = inclusion for l₁, π ∘ inclusion for l₂.
STEP 2 (`RegionProgram.exists_run`). W = π† W'. Π_Y W|0> = Π_Y π† Π_A W' Π_A |0> = Π_Y ∑ p(κ) D₂(κ) π† C₁ D₁(κ)|0>.
   C₁ D₁(κ)|0> is zero on A (everything acts off B2) and on Y (Lemma 40, D₁(κ) touches ≤ α L² sites), so π† does nothing. D₂(κ) commutes with C₁, so the sum is
   C₁ P.op|0>, which is zero on Y by Lemma 40.
SMALL L (L ≤ 3): α L² < 1 and κ L² < 1, so T = 0 and all operators are numbers: the same lemma with A = ∅, Y = all sites, V = 1, π = 1.

# PART 2: the exact average of one visit, for PV. File GibbsDepth/PatchVisitAverage.lean (655 lines, namespace GibbsDepth.VisitAverage)
STATUS: PROVED, no sorry, axioms propext / Classical.choice / Quot.sound. Imports PatchVisitDefs (PV) and KeyPreparation.
CHANGES IN STATEMENTS OF OTHERS that this needed (all done by the owners):
 (1) PatchVisitStatement: `log (1/σ') ≤ X^(1/10)` (hypothesis hb of `product_laws`: ∑ (lawConst q/σ')^|S α| b α ≤ 1/10).
 (2) PatchVisitStatement: `#I ≤ C X²` (hypothesis θ #I ≤ 1/10 of `product_laws`, θ = q^(-m) ≤ X^(-3)).
 (3) GradedTransportStatement (c''): the old labels in Tl i avoid U, i.e. C_t(z, w) does not depend on w at U. (c) fixes only the mean over the labels at U.
 Independence of the NEW labels at U is not needed.
## Main statements
 exists_exact_average (q) (C : ℝ) : ∃ X₀, ∀ {patch data}, X₀ ≤ X → [patch data (U', v, c, τ') extend the region data (U, w, c₀, nextCenter)] →
   [#I ≤ C X², X³ ≤ q^m, c₀ Hermitian with trace 1 and near the noisy letters, 0 < σ ≤ 1, 0 < σ' ≤ X^(-20) σ, log (1/σ') ≤ X^(1/10)] →
   [(b), (c), (c'), (c'') of GradedTransportStatement, literally] →
   ∃ g, (∀ a', 0 ≤ g a') ∧ ∀ Mg s vo vn A {G G' B W}, (∀ a' s' l y, ‖A a' s' l y‖^2 = (evalP N (Cc (shortLabel Mg a' (seedOf y) s') (shortLabel Mg a (digits l) s)) 1).re) →
     (∀ a' s' k, G * cols I (charCol I vo (A a' s') k) = B a' s' k * W a' s' k * (G' * cols I (vn a' s'))) →
     ∀ ω, SupportedOn Iᶜ ω → G * (embed I (codeDensity vo) * ω) * Gᴴ = ∑ e, (g e.1 / (#shifts * #Word S q)) • (B W G' (embed I (codeDensity (vn e.1 e.2.1)) * ω) G'ᴴ Wᴴ Bᴴ)
 exists_weights : the weights g alone;  sum_charCol, conj_codeDensity_eq_sum : the character average and the combination for any amplitudes;
 nextCenter_posSemidef : the new centers are positive.
 Example of the call, from `GradedTransportStatement q` to the formula of PatchVisitStatement: sharp/par/test_avg.lean.
## Proof on paper
A. WEIGHTS. L = Fin q × Fin q. Data at t = 1: Ω(z) = gdens(new, z) + ∑ W α z * prodDens (I \ S α) (gsite new z); ∑_w plaw(a₀,w) C(z,w) gdens(old, w) = Ω(z).
  τ^ x = 1/q on U, τ' x off U. Apply `product_laws` on ALL of I with the centers τ^ and the same W, S, b: f(z) = ∑_a' g(a') plaw(a',z) with
  ∑_z f(z) Ω^(z) = prodDens I τ^, where Ω^ is Ω with 1/q + σ' H_z in place of 1/q on U. (No splitting of the label functions, no condition on z at U.)
  Test operator M_w = ⊗ (1 on U and off I, dualMat (c₀ x) σ (w x) on I \ U), F(A) = Tr(M_w A):
   F(Ω^(z)) = F(Ω(z)) (only the traces on U are seen, `trace_productOp_mul_congr`);
   F(Ω(z)) = ∑_w' plaw(a₀,w') C(z,w') F(gdens(old,w')) = C(z,w) κ, κ = ∑_w' plaw(a₀,w') F(gdens(old,w')), since F(gdens(old,w')) = 0 unless w' = w off U, and (3);
   κ = F(prodDens I τ^) = q^|V \ I| ∏_(I \ U) labelLaw(a₀ x)(w x) ≠ 0.
  So ∑_z f(z) C(z,w) = 1 for every w, and `average_shortLabel_shift` turns ∑_z plaw(a',z) into the mean over the shifts s', for every seed l'.
B. COLUMNS. φ_(k)(y) = N^(-1/2) ∑_l χ_k(l) A(l,y) v(l,y), N = q^|S|, χ_k = seedPhase k: ∑_k |φ_k(y)><φ_k(y)| = ∑_l |A(l,y)|² |v(l,y)><v(l,y)| (`sum_seedPhase`).
  (`CircuitVisits.average_columns_char` is the case A = √C, real. PV's amplitudes are complex roots, so the version for any A is used.)
C. COMBINATION. With |A|² = C(z'(y), z(l)) and A: ∑_(a',s',k) g(a')/#shifts ∑_y |φ(y)><φ(y)| = ∑_L |v L><v L|. Then `conj_nested`, `conj_term` with p = g(a')/(#shifts N).

# Part 3 (PAR, for PV): GibbsDepth/PatchVisitData.lean. DONE
Namespace GibbsDepth.VisitData. `gradedData_visit` (X >= 2 q^3), `gradedDens_old`, `gradedDens_new`, `exists_patch_data`,
`spread_le_one`, `exists_nextCenter` (nextCenter = c0 + sigma H, H Hermitian, traceless, norm <= 1), `norm_sub_letter_le`.
0 sorry, standard axioms. Test: sharp/par/test_data.lean (GradedTransportStatement accepts the data).

# Part 4 (PAR): R1 values at t, R3 coordinates of GradedTransportStatement (interface fixed with GRD)
Interface: GRD owns GradedTransportHist.lean (newCoef, xiS, keptS, omegaPre, omegaS, PatchHyp; (I1) omega_identity; (I2) exists_clusters:
coeff n B(z) = sum_alpha W alpha z n, W on S alpha subset I \ U, #S <= X^(1/2)/4, W = 0 for n < 2#S+1 and n >= n0). Final: Omegac = coeff of omegaS,
N = n0 + 3#I + 1, a = 1/(20C). GRD: (b), (d), assembly. PAR: (a), (c), (c'), (c''), (e).
Files: GradedTransportDual.lean (imports GradedTransport only), GradedTransportValues.lean (imports Hist, Dual).

One site x in I \ U, label b, law l_b, kappa_b = d_b(P), D_b = dual matrix of c0 + sigma H:
  T_x(b;t) = l_b^-1 [ (1 - t^-2) kappa_b 1 + t^-2 D_b ];  T = 1 on U and off I.
  Tr(T_b(t) old_b'(t)) = delta/l_b;  Tr(T_b(t) new_z(t)) = 1 + t corr_b;  sum_b l_b Tr(T_b N) old_b(t) = N (t /= 0).
Functional Lam_w(M) = q^(-#I^c) Tr(prodOp T_w(t) M). Reconstruction: sum_w plaw(w) Lam_w(M) gdens(old,w,t) = M for M supported on I \ U
  (expand M in products on I \ U; at U: Tr 1 * 1/q = 1).
Polynomials: A = functions of the labels, p in A[X], value by eval2 (evaluation at w) t. Junta J k = span of functions of <= k labels off U,
  Junta k * Junta l <= Junta (k+l). Filt k p: coeff n p in Junta (n+k) for all n; multiplicative.
Term t^n W_S Xi_t, W_S = product N_x on S (expansion), n >= 2#S: t^n Lam_w = t^(n-2#S) prod_{x in S} [t^2 Tr(T_x N_x xi_x(t))] prod_{x in I\U\S} (1 + t corr_x):
  bracket = polynomial of degree 5 with coefficients depending on w_x only (Filt 1), 1 + t corr (Filt 0), so Filt #S, degree <= n + 2#S + #I, and
  constant term 0 if n > 2#S. Omega' = (1+B) Xi: p' with constant term 1.
Hermitian part: p = (p' + star p')/2, value (Lam_t(Om'_t) + conj Lam_tbar(Om'_tbar))/2 = Lam_t((Om'_t + Om'_tbar^dagger)/2) as T(tbar)^dagger = T(t).
(c) for t /= 0 by reconstruction, at t = 0 by continuity. (c') coefficients real by construction. (c'') mem_span_set'. (e) constant term.
(a): HasVal phi f (f t = value of the polynomial series phi): rules +, *, adj, pt, list products; gramS -> gramT, xiS -> gdens(newOne), omegaS -> (Om'_t + Om'_tbar^dagger)/2.

# STATE AT THE PAUSE (23 Dec, 13:45 UTC)

## Proved (0 sorry, axioms propext / Classical.choice / Quot.sound)
* Task 1 (parallel update), task 2 (exact average of a visit), part 3 (data of a visit, for PV): complete.
* R3, core: `GradedTransport.exists_coordinates` (GradedTransportCoords.lean). For any finite family of terms W alpha n on S alpha
  (S alpha in I, disjoint from U, #S alpha <= s, W alpha n = 0 for n <= 2 #S alpha) and Om'_t = (1 + sum_{n<n0} t^n sum_alpha W alpha n) * gdens(newOne, z, t):
  exists p : Polynomial (labels -> C) with natDegree p < n0 + 3 #I + 1, Filt (freeSites U I) s p, coeff 0 p = 1, real coefficients,
  p(t)(w) = lam_w,t((Om'_t + (Om'_tbar)^H)/2) for t /= 0, and for ALL t: sum_w plaw(w) p(t)(w) gdens(oldOne, w, t) = (Om'_t + (Om'_tbar)^H)/2.
  This is (c), (c'), (c''), (e) up to the translation below. The value of p is written eval2 (Pi.evalRingHom _ w) t.
* One-site dual matrices for GRD's (d): GradedTransportDual.lean (`dualT`, `testT`, trace identities, norm bound, `exists_corr_le`).

## Open
* R3, translation to the statement (NOT started; needs GRD's (I2) `exists_clusters`). Next concrete step: in GradedTransportValues.lean apply
  exists_coordinates for each z with s = floor(X^(1/2)/4), choose p z, put Cc z w n := (p z).coeff n w.
  evalP N (Cc z w) t = eval2 ... by Polynomial.eval2_eq_sum_range' (N = n0 + 3 #I + 1);  (c'') from exists_sum_of_mem_junta (T i in freeSites,
  #T i <= n + s <= n + X^(3/4));  (e) from coeff 0 p = 1;  (c') is the realness statement.
* R1, values at complex t (NOT started; file GradedTransportValues.lean does not exist). Next concrete step: define
  HasVal phi f := exists N, (forall n >= N, coeff n phi = 0) and forall t, f t = sum_{n<N} t^n coeff n phi, with rules one, add, smul, mul, adj
  (f |-> (f (star t))^H), pt, list products. Then gramS (deg X len) l -> gramT, xiS -> gdens (newOne) (by newCoef and prodDens {x}),
  omegaPre -> Om'_t, omegaS -> (Om'_t + (Om'_tbar)^H)/2 (this links R1 with exists_coordinates), and (a) from GRD's (I1) `omega_identity`:
  R n := coeff n (pt I (omegaS * gramS l) - pt I (xiS * gramS (l.filter not mark))), which vanishes below n0 = floor(a X), a = 1/(20 C).
* Interface with GRD (agreed): GRD owns GradedTransportHist.lean, (I1), (I2), (b), (d), the numbers and the assembly. PAR: (a), (c), (c'), (c''), (e).
* Cosmetic: the header of GradedTransportCoords.lean does not list `exists_coordinates` yet.

## Files owned by PAR (all in GibbsDepth/, all compile, 0 sorry each; last build 13:44)
ParallelUpdate.lean (418 lines), ParallelUpdateAux.lean (587), SparsePrograms.lean (31), PatchVisitAverage.lean (655),
PatchVisitData.lean (359; checked in sharp/par/test_data.lean: GradedTransportStatement accepts its data),
GradedTransportDual.lean (265), GradedTransportCoords.lean (647; extra file, split from Dual so that GRD's import stays stable).
Not existing yet: GradedTransportValues.lean.
Scratch: sharp/par/ (tests, axiom checks; coords_part4.py and Coords_draft.lean are already contained in GradedTransportCoords.lean).
