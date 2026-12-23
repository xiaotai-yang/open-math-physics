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
