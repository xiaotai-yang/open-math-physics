# LEG: interval and leg expansions (P1b, P1c), design of steps and gates (P1d, P1e)

STATUS 12:40. Files (mine): GibbsDepth/IntervalDyson.lean (P1b), GibbsDepth/LegWords.lean (P1c), later StepWords.lean, GateWords.lean.
Imports SUZ's proved files (ResidualGenerator, ResidualBlocks) and KernelMoments. Names below are final unless I send a message.
FMT confirmed (12:35): grouped main records allowed; ini/nxt/fin and ops may compute classical functions of the digits and then apply a
multiplicative amplitude; scalar operations at any site of the box are fine; only b ≤ C₂ log E (C₂ independent of C₃), S ≤ E^κ, ζ ≤ E^(-C₃)
and the error e^(-a₁E) per gate count. The number of records per path is irrelevant.

## 0. Convention (Option B, the one of the master document)
SUZ: exp(i u K') = S(u) W(u), K' = ∑ h + w P, S = G.frame h l u, W = G.drift h l K' u, W' = i (R(u) + w S(u)†PS(u)) W.
Hence  evo K' (-u) Y = W(u)† [ S(u)† Y S(u) ] W(u)   (frame conjugation FIRST, then the drift).
Leg t = σ (k a + v), v ∈ [0,a): with u = -σ a, u' = -σ v
   evo K' t P = Step^k ( W(u')† [S(u')† P S(u')] W(u') ),   Step(Y) = W(u)† [S(u)† Y S(u)] W(u).
* partial frame: S(u')† P S(u') = ∑_l u'^l frameCoeff h l Z P l (Taylor in v; no bare ad_K series at all);
* drift (P1b, backward form): W(u)† Y W(u) = ∑_c (-i)^|c| coef u (time order of c) • nestedComm c Y; the event applied first is the LATEST;
* events e ∈ Ev ι := (ι × ℕ) ⊕ ℕ: residual (i,m) with letter resid h k i m (zero for m < p = 2k+2), insertion m with letter
  w • frameCoeff h l Z P m; degree m. Every letter is Hermitian (w real).
Final word = (left letters) CL(frameCoeff P ord, k) (right letters), CL(X, s) = (S(u)^s)† X S(u)^s; an event of interval i (partial = 0,
full = 1..k) is conjugated by the k - i remaining frame steps. Letters lie in reach^(s+1)(supp) (torus: ball of radius F r₀ (s+2)).

## 1. P1b: IntervalDyson.lean (wip D0–D5 assembled and finished)
General (real Banach space E, letters α countable with degrees): `hasSum_words`: X' = (∑' a, s^deg a • L a) X  ⇒
  X t = ∑_{l : List α} coef deg t l • act L l (X 0),  coef deg t l = t^(|l| + ∑ deg) κ(l.map deg),  κ(m) = ∏_j 1/(j + m₁+…+m_j)
  (`simplexWeight`, ≤ 1/|l|!), with `norm_all_words` (∑ ‖·‖ ≤ exp(∫₀^|t| ∑ ℓ_a s^deg a ds) C).
Matrix instances (letters G : α → Op, G(s) := ∑' s^deg a • G a absolutely summable for every radius):
* `hasSum_leftDyson`:  W' = i G(s) W, W 0 = 1  ⇒ W t = ∑_l (i^|l| coef t l) • (G_{l_n} ⋯ G_{l_1})          (I1)
* `hasSum_rightDyson`: V' = V A(s), V 0 = 1   ⇒ V t = ∑_l coef t l • (A_{l_1} ⋯ A_{l_n})                  (prop, restoration steps)
  and propInv: Y' = -A Y ⇒ Y t = ∑_l ((-1)^|l| coef t l) • (A_{l_n} ⋯ A_{l_1}).
* `hasSum_conj_forward`:  W' = i G W, G(s) Hermitian ⇒ W Y W† = ∑_l (i^|l| coef t l) • nestedComm (l.map G) Y.
* `hasSum_conj_backward`: W' = i G W, G(s) Hermitian ⇒ W† Y W = ∑_l ((-i)^|l| coef t l) • nestedComm (l.map G).reverse Y.
* `nestedComm_eq_sum_sides`: nestedComm [g₁…g_n] O = ∑_{sides} (-1)^#right (∏ left, latest first) O (∏ right, earliest first);
  `nestedComm_eq_zero`: if g_j commutes with the nested commutator of the earlier letters, the result is 0.
Sums over local pieces G_m = ∑_Y G_{m,Y} are just letters (Y, m): everything is stated for any countable letter type.

## 2. P1c: LegWords.lean
Data: `Leg ι` = (sg : Bool, ord : ℕ, part : List (Ev ι × Bool), full : List (List (Ev ι × Bool))), events in order of application, side bit
(true = right). k = full.length. N(ω) = ord + ∑_{e ∈ part} (1 + deg e) is the power of v.
* (EXPANSION) `hasSum_evo_leg`: for v ∈ [0,a): evo (K + wP) (σ(ka+v)) P = ∑_{ω : sg = σ, k} ((σv)^N/N!) • (c ω • word ω), absolutely.
  c ω = N! (-1)^N (-i)^|part| κ(part) ∏_full ((-i)^|c_i| (-σa)^(|c_i|+∑deg) κ(c_i)) (-1)^#right.
* (RULE) support bound B(ω): B₀ = reach Z; a residual event (i,m) is LINKED if reach(supp i) meets the current B, then B ∪= reach(supp i);
  insertions lie inside B; a full interval first does B := reach B. For a skeleton (leg without sides) that is not linked the sum over the
  sides is 0, so the expansion holds with linked legs only (`hasSum_evo_leg_linked`). Torus: residual event number j of interval i lies in
  ball(z, F r₀ (i+1) + (2F+1) r₀ j), and B(ω) ⊆ ball(z, F r₀ (k+1) + (2F+1) r₀ n_res).
* (LOCALITY) `word_congr`: two families h, h' on the same labels that agree on all labels inside reach B(ω) give the same word and letters.
  Torus: the words with F r₀ (k+2) + (2F+1) r₀ n_res < d coincide when the Hamiltonians agree in the d-ball of Z.
* (WEIGHTS) `weight_le`: ∑_{ω : σ, k} |c ω| ∏ ‖letters‖ θ^n_res λ^#ins ≤ ‖P‖ e^{aCb} exp(2(k+1)a (θ B_K (Cba)^p e^{Cba} + λ‖P‖e^{Cba})),
  B_K = ∑_i ‖h_i‖ (positions counted by the total strength, not by the rule; power slack: B_K ≤ C E² b).
* (KERNEL) `hasSum_flowGen_legs`: i • flowGen ν (K+wP) P = ∑_{ω linked} kernelMoment ν a σ k N • (c ω • word ω).
  W0: A(w) = stepGen ν K P w = ∑_n w^n A_n, A_n = -i ∑_{#ins = n} …, ∑_n ‖A_n‖_{ℓ¹} ≤ C ‖P‖ e^{C b log(2+b)},
  ‖A_n‖_{ℓ¹} ≤ C (C b)^n (log(n+2))^n / n! (times the residual weights).

## 3. P1d / P1e: design
Steps: V = prop A 1 = ∑_{atoms ω₁…ω_r} κ(#ins ω₁, …) ∏(-i M c) word ω₁ ⋯ word ω_r (rightDyson with letters = legs, degree = #ins);
V⁻¹ = propInv A 1 the same with (-1)^r and reversed order. MAIN atom: no residual event, k ≤ K₀ = ⌈log(10 C₃ log E)/a⌉, ord ≤ N₀,
insertion orders ≤ m₀, #ins ≤ n_w; MAIN part V_main = Dyson words with ≤ n₀ = C log E/loglog E main atoms: ONE local operator on
ball(z, ρ_main), ρ_main ≤ F r₀ (K₀+2) + … = x^κ' polylog E, ℓ¹-scale λ̄ ≤ exp(e^{C b log(2+b)}) ≤ E^ε (LargeRange.hot: exp(exp(A(1+b)³)) ≤ E).
Gate: corr − 1 = ginv(N) V_old⁻¹ (V_new − V_old) gprod(N); A_old = flowGen ν (K_c + wP) P with K_c = ∑_{commonTerms j Z} (evo_pathHam_eq);
K_c and K_new agree on all labels within d = ⌊r/(200(r₀+1))⌋ r₀ of Z (lt_dist_of_notMem). By LOCALITY,
V_new − V_old = ∑ telescoped Dyson words with ONE marked atom with n_res ≥ (d − F r₀(K_max+2))/((2F+1) r₀); legs with k > K_max are dropped.
Dense structure: main operators of the steps of N, N⁻¹ grouped by level-i blocks with side_i ≈ S^(1/2) ≥ 8 ρ_main (Restoration.exists_height at
level i: heights < 256, equal heights ⇒ disjoint zones ⇒ gprod = ∏_heights ∏_blocks): ≈ 256 C r/side_i records per path; a rare word of a
step splits the segment of its block (paid by its own rare records); a rare word leaving the zone of its block is moved behind the suffix by
conjugation (its cone through the suffix is local by the same chain lemma; the hit steps become dense letters grouped the same way).
Why: the marked atom has only ≈ d/((2F+1)r₀) events, F = 2Λ3^k grows exponentially in the order, an event weighs at best E^(2−γκ'p)
(E² = positions with the ball rule), so its smallness after paying ζ for its own records is E^(−c(p) r), c(p) ≈ (γκ'p − C₃ − 2)/(400 F r₀²);
O(r) separate main records would need E^(+C₃ C r).
Coefficients: rationals 1/x with x ≤ C E (κ, 1/m!) by SUZ's Neumann trick 1/x = y₀ ∑_r (1 − x y₀)^r or 1/x = ∑_b 2^(−b) bit_b(1/x).
Kernel moments M(σ,k,N): transcendental with TWO indices (k ≤ x^κ' log E, N up to ~E/log E, all needed): N ≤ N₀ in the table of the slope's
processor, N > N₀ via a scalar record at a table site (distributed static table, ≈ E^(1+γκ') entries ≤ area of the box).

### 3'. Changes requested by the coordinator (13:30), adopted
* NO `hot` in the steps (needed below the threshold, where only K₀(1+b)³ ≤ log E is known). BINS in w: B = 2^⌈log₂(C(1+b)² log E)⌉ bins,
  V = ∏_β V_β, V_β = prop(A(w_β + ·))(1/B), w_β = β/B. In bin β the family is h_β = h with the term w_β P at the label Z (Terms of strength
  ≤ 2b, its own frame), and the insertions carry w' ∈ [0, 1/B]. LegWords is stated for any family h and insertion strength w, so it is
  used with (h_β, w'). Per bin the ℓ¹-scale is e^{Cb/B}, per step e^{C(1+b)}; V_new − V_old telescopes over the bins. In the bookkeeping a
  step is a pair (Z, β). StepWords is stated for an abstract ordered list of bin steps (family, P, Z, w_β, 1/B).
* NO E² ≤ L (later: E^{1/2} ≤ L, log L ≤ E only). Positions of events are counted by the total strength of the region of the step
  (≤ C b r²), never by L; supports may wrap around the torus (all distances are Site.dist).

## 4. Parameters (T1). x = E^γ, a = 2^(−⌈κ' log₂ x⌉), p = 2k+2 with γκ'p ≥ C₃ + 3 + margin, F = 2Λ3^k, K_max = ⌈log(10 a₁ E)/a⌉.
Per residual event (positions ≤ C E², interval choice ≤ K_max): ≤ C E^(2+γκ') b' a (C b a)^p ≤ E^(−C₃−1).  Gate: e^(−c(p) r log E) ≤ e^(−c r log r).

## 5. PARTS GIVEN AWAY (13:10). Exact statements; names may get a namespace prefix, the content is fixed.
Done already: SUZ: GibbsDepth/FrameSteps.lean (evo_neg_eq_add, supportedOn_conj, conj_congr, eventOp/eventDeg/eventGen), GibbsDepth/DriftDyson.lean
(hasSum_conj_backward/forward, hasSum_mul_right, hasSum_drift_conj, hasSum_evo_neg, norm_drift_words). LEG: GibbsDepth/IntervalDyson.lean (P1b, no sorry).
Large numbers (kernel moments M(σ,k,N), 1/x, 1/m!) = scalar records at table sites (SUZ's proposal, adopted; FMT confirmed scalar ops at any site).

### Part A — FRESH HELPER. GibbsDepth/OperatorBlocks.lean: products of local operators grouped by cones and blocks.
Plain operators (V_main of steps are not invertible), so the gate versions in GateCalculus/Restoration must be redone.
namespace GibbsDepth.OperatorBlocks; variable {V ι κ : Type*} [Fintype V] [DecidableEq V] {q : ℕ}; reached/unreached/reachedRev/unreachedRev of GateCalculus.
```lean
theorem prod_eq_unreached_mul_reached (D : ι → Prop) [DecidablePred D] {S : ι → Finset V} {f : ι → Op V q} {l : List ι}
    (hf : ∀ i ∈ l, SupportedOn (S i) (f i)) (Z : Finset V) :
    (l.map f).prod = ((unreached S D l Z).map f).prod * ((reached S D l Z).map f).prod
theorem mul_prod_eq (D …) (hf …) {Z : Finset V} {X : Op V q} (hX : SupportedOn Z X) :
    X * (l.map f).prod = ((unreached S D l Z).map f).prod * (X * ((reached S D l Z).map f).prod)
theorem prod_mul_eq (D …) (hf …) {Z} {X} (hX : SupportedOn Z X) :
    (l.map f).prod * X = ((reachedRev S D l Z).map f).prod * X * ((unreachedRev S D l Z).map f).prod
theorem supportedOn_mul_reached (…) : SupportedOn (Z ∪ suppUnion S (reached S D l Z)) (X * ((reached S D l Z).map f).prod)
theorem prod_blockLayers [DecidableEq κ] {l : List ι} {f : ι → Op V q} {β : ι → κ} {W : κ → Finset V} {φ : κ → ℕ} {N : ℕ}
    (hf : ∀ i ∈ l, SupportedOn (W (β i)) (f i)) (hφ : ∀ b, φ b < N)
    (h : l.Pairwise fun i j => ¬ Disjoint (W (β i)) (W (β j)) → β i = β j ∨ φ (β i) < φ (β j)) :
    (l.map f).prod = ((List.range N).map fun a =>
      ((Restoration.blocksAt l β φ a).map fun b => ((l.filter fun i => decide (β i = b)).map f).prod).prod).prod
theorem pairwise_disjoint_blocksAt (…same h…) (a : ℕ) : (Restoration.blocksAt l β φ a).Pairwise fun b b' => Disjoint (W b) (W b')
-- the steps of a correction, zones of a level i ≤ j + 1 (Restoration.pairwise_height with lo = i, height_lt: 4·64 = 256)
theorem prod_late_blocks {L r₀ : ℕ} [NeZero L] (G : Scales L r₀) {i j : ℕ} (hi : i ≤ G.p) (hij : i ≤ j + 1)
    {l : List (Finset (Site L))} (hl : l.Sublist (G.late j)) {f : Finset (Site L) → Op (Site L) q}
    (hf : ∀ Y ∈ l, SupportedOn (G.zone i (G.block i Y).2) (f Y)) :
    (l.map f).prod = ((List.range 256).map fun a => ((Restoration.blocksAt l (G.block i) (G.height i i) a).map fun b =>
      ((l.filter fun Y => decide (G.block i Y = b)).map f).prod).prod).prod
-- cones through such steps are local (Restoration.chain_of_terms / cone_subset_of_zone)
theorem reached_subset (same G, i, j, l, hl) (Z : Finset (Site L)) :
    ∀ Y ∈ reached (fun Y => G.zone i (G.block i Y).2) (fun _ => False) l Z, G.zone i (G.block i Y).2 ⊆ thicken Z (768 * G.side i)
-- and the same for reachedRev
```
Use: a rare word X of a step that leaves the zone of its block is moved behind the suffix (mul_prod_eq): the unreached main
operators join the blocks (prod_late_blocks on l₁ ++ unreached, a sublist of late j), X * (reached main operators) is local.

### Part B — SUZ (free now).
B1. Blocks of frame-conjugated letters (the operations CL(y, X, s)), restricted to the cone:
```lean
theorem Terms.hasBlock_conj_iterate (hh : G.Terms h b) (l : Stages Λ) (u : ℝ) (s : ℕ) {A : Finset V} {B : Type} [Fintype B]
    [DecidableEq B] {X : Word B q → Op V q} (hX : ∀ x, SupportedOn A (X x)) {d w : ℕ} {α : ℝ} (hB : HasBlock d w α (choice X)) :
    HasBlock (d + 2 * s * frameDepth q r₀ Λ k) w α (choice fun x => (((G.frame h l u) ^ s)ᴴ * X x * (G.frame h l u) ^ s))
```
   with frameDepth independent of the Hamiltonian, and the version for `restrict (reach^s A)` (only the gates of the cone).
B2. LegWords (c) weights and (d) kernel integral + w-powers: statements follow when LegWords.lean exists.
B3. Scalar table records (M(σ,k,N), 1/x, 1/m!) as operations at table sites — coordinate the exact form with FMT (part D).

### Part C — FRESH HELPER (circuits). GibbsDepth/ChainBlocks.lean: LCU of two-sided chain sums.
All dense operators (main atoms = legs without residual events, V_main = truncated Dyson series of main atoms, groups of main
operators) are chain sums: states are short digit strings, weights are products of transitions of consecutive states (running sums,
interval indices, kernel table entries), the operator is a product of letters on the left and on the right of a middle operator.
```lean
def chainSum {V : Type*} [Fintype V] [DecidableEq V] {q b : ℕ} (T : ℕ) (UL UR : Fin T → Word (Fin b) q → Op V q) (M : Op V q)
    (f : Fin T → Word (Fin b) q → Word (Fin b) q → ℂ) (x₀ : Word (Fin b) q) : Op V q :=
  ∑ x : Fin T → Word (Fin b) q, (∏ t : Fin T, f t (if h : (t : ℕ) = 0 then x₀ else x ⟨t - 1, by omega⟩) (x t)) •
    ((List.ofFn fun t => UL t (x t)).reverse.prod * M * (List.ofFn fun t => UR t (x t)).prod)
/-- the scale: the product over the steps of the largest row sums -/
def chainScale (T : ℕ) (βL βR : Fin T → Word (Fin b) q → ℝ) (βM : ℝ) (f : Fin T → Word (Fin b) q → Word (Fin b) q → ℂ) : ℝ :=
  βM * ∏ t : Fin T, ⨆ y : Word (Fin b) q, ∑ x : Word (Fin b) q, ‖f t y x‖ * βL t x * βR t x
theorem hasBlock_chainSum (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] {T b d w : ℕ}
    {UL UR : Fin T → Word (Fin b) q → Op V q} {M : Op V q} {βL βR : Fin T → Word (Fin b) q → ℝ} {βM : ℝ},
    (∀ t x, 0 < βL t x) → (∀ t x, 0 < βR t x) → 0 < βM →
    (∀ t, HasBlock d w 1 (choice fun x => ((βL t x)⁻¹ : ℂ) • UL t x)) →
    (∀ t, HasBlock d w 1 (choice fun x => ((βR t x)⁻¹ : ℂ) • UR t x)) → HasBlock d w βM M →
    ∀ (f : Fin T → Word (Fin b) q → Word (Fin b) q → ℂ) (x₀ : Word (Fin b) q),
    HasBlock (C * (T + 1) * (d + w + b + Fintype.card V + 1) ^ K * q ^ (K * b)) (w + C * (T + 1) * (b + 1))
      (chainScale T βL βR βM f) (chainSum T UL UR M f x₀)
```
(Hint: per step a controlled state preparation from the previous state with amplitudes √(|f| βL βR / row sum), a diagonal
correction √(row sum / max row sum), `HasBlock.select`, letters on the right before M, on the left after M.)
C2 (corollary): the truncated Dyson series ∑_{r ≤ R} ∑_{ns} κ(ns) A_{ns 1} ⋯ A_{ns r} of A : Fin m → Op (states = running sums ≤ R m)
has a block at scale ∑_{r ≤ R} (∑ α)^r / r! with the same kind of cost.

### Part D — FMT (ask): from an abstract path sum over a finite record type with an order-preserving encoding into digit strings
and with blocks of ini/nxt/fin and processors, to `PathSum (Rec b q)` with `Small` (does SparseCircuits already give this?).

### LEG keeps: LegWords (expansion, rule, locality), StepWords (Dyson over atoms, main/rare split as an abstract step expansion),
GateWords (assembly with the grouping of Part A, weights, records). For later (S = polylog E): all overheads are kept as explicit powers
of (1/a) and log E; the choice a = E^(−γκ') enters only the last theorem.

## 6. StepWords.lean — GIVEN TO SUZ (13:45). Design (B) = interaction picture (agreed with CHN, who proves the blocks)
Status of the inputs: LegWords.lean (LEG, no sorry): legOp/legCoef/legBound, hasSum_evo_legs, legOp_eq_zero, supportedOn_legOp, legOp_congr.
LegWeights.lean (SUZ): stepLeg, hasSum_stepGen_legs, stepGen_eq_gen, summable_stepLeg, stepLeg_weight_le, flowWeight_le.
OperatorBlocks.lean (OPB, no sorry). Bins B ~ C(1+b)² log E (coordinator), τ = 1/B.
Why (B): main atoms are NOT rare (weight ≈ τCb ≈ 1/log E); long all-main Dyson words cannot be one operation, and cutting them needs
offsets of the running sums (∏ 1/(S₀ + c_j), S₀ up to E: no small circuit). In (B) every record is rare or a bounded dense factor.
```lean
-- 6.1 bins (namespace GibbsDepth, matrices n × n)
theorem prop_add (hA : Continuous A) (s t : ℝ) : prop A (s + t) = prop A s * prop (fun r => A (s + r)) t
theorem propInv_add (hA : Continuous A) (s t : ℝ) : propInv A (s + t) = propInv (fun r => A (s + r)) t * propInv A s
theorem prop_one_eq_bins (hA : Continuous A) {B : ℕ} (hB : 0 < B) :
    prop A 1 = ((List.range B).map fun β : ℕ => prop (fun r => A (β / B + r)) (1 / B)).prod
theorem propInv_one_eq_bins (hA : Continuous A) {B : ℕ} (hB : 0 < B) :
    propInv A 1 = ((List.range B).reverse.map fun β : ℕ => propInv (fun r => A (β / B + r)) (1 / B)).prod
-- 6.2 the family of a bin: the term w₀ P at the label z₀ (h z₀ = 0 in the applications)
def binFamily (h : ι → Op V q) (z₀ : ι) (w₀ : ℝ) (P : Op V q) : ι → Op V q := Function.update h z₀ (h z₀ + (w₀ : ℂ) • P)
theorem sum_binFamily : ∑ i, binFamily h z₀ w₀ P i = ∑ i, h i + (w₀ : ℂ) • P
theorem Terms.binFamily (hh : G.Terms h b) (hP : P.IsHermitian) (hPz : SupportedOn (G.supp z₀) P) :
    G.Terms (binFamily h z₀ w₀ P) (b + |w₀| * ‖P‖)
theorem stepGen_shift (ν) (K P) (w₀ w : ℝ) : stepGen ν K P (w₀ + w) = stepGen ν (K + (w₀ : ℂ) • P) P w
-- 6.3 main legs (cut-offs K₀ full steps, N₀ partial order, m₀ insertion order, nw insertions; no residual event)
structure Cuts where (K₀ N₀ m₀ nw N : ℕ)
def mainLegs (c : Cuts) : Finset (Bool × Σ k : ℕ, LegData ι k)          -- with mem_mainLegs ↔ the four conditions
def Dmain (n : ℕ) : Op V q := ∑ p ∈ mainLegs c with legIns p.2.2 = n, G.stepLeg h kS Z P ν a p
-- degree-i parts of the Dyson series of the main generator, forward and inverse (signs, reversed product)
def Ucoef (i : ℕ) : Op V q := ∑ r ∈ range (i+1), ∑ x : Fin r → mainLegs c, if r + ∑ j, legIns (x j).1.2.2 = i then
    (simplexWeight (List.ofFn fun j => legIns (x j).1.2.2) : ℂ) • (List.ofFn fun j => G.stepLeg h kS Z P ν a (x j).1).prod else 0
def Uicoef (i : ℕ) : Op V q := … (-1)^r • (List.ofFn …).reverse.prod …
def Ufun (s : ℝ) := ∑ i ∈ range (c.N+1), (s:ℂ)^i • Ucoef i ;  Uifun (s : ℝ) := ∑ i ∈ range (c.N+1), (s:ℂ)^i • Uicoef i
def Rcoef (i : ℕ) := if c.N ≤ i then ∑ j ∈ range (c.N+1), ∑ n ∈ range (c.nw+1), if j + n = i then Ucoef j * Dmain n else 0 else 0
def Qcoef (i : ℕ) := if c.N < i then -∑ j ∈ range (c.N+1), ∑ l ∈ range (c.N+1), if j + l = i then Ucoef j * Uicoef l else 0 else 0
theorem hasDerivAt_Ufun : HasDerivAt Ufun (Ufun s * Dmainfun s - Rfun s) s       -- Dmainfun s = ∑ n ≤ nw, s^n Dmain n, Rfun likewise
theorem Ufun_mul_Uifun : Ufun s * Uifun s = 1 - Qfun s
-- 6.4 G-letters: (i, p, l, ks) = U_i · stepLeg p · Ũ_l · Q_ks₁ ⋯ Q_ksₘ with p ∉ mainLegs, or (i, l, ks) = R_i · Ũ_l · Q_ks…;
--     degree = i + legIns p + l + ∑ ks (resp. i + l + ∑ ks); i, l ≤ N, ks ∈ (N, 2N]
abbrev GLetter (ι) := (ℕ × (Bool × Σ k : ℕ, LegData ι k) × ℕ × List ℕ) ⊕ (ℕ × ℕ × List ℕ)
def glDeg : GLetter ι → ℕ ;  def glOp : GLetter ι → Op V q        -- 0 if a range condition fails
-- 6.5 THE BIN STEP (radius: (hτ) ∑_{N<i≤2N} τ^i ‖Qcoef i‖ ≤ 1/2 and the G-letter series converges at τ)
theorem Terms.hasSum_bin (…) : HasSum (fun w : List (GLetter ι) => ((IntervalDyson.coef glDeg τ w : ℂ) • (w.map glOp).prod) * Ufun τ)
    (prop (fun r => stepGen ν (∑ i, h i) P r) τ)
theorem Terms.hasSum_binInv (…) : HasSum (fun x : ℕ × List (GLetter ι) => Uifun τ * Qfun τ ^ x.1 *
    (((-1) ^ x.2.length * IntervalDyson.coef glDeg τ x.2 : ℂ) • (x.2.map glOp).reverse.prod)) (propInv (fun r => stepGen ν (∑ i, h i) P r) τ)
-- needs IntervalDyson for a generator that converges only at radius τ (G has the geometric series ∑ Q^p): a version of hasSum_words
-- with Summable at |t| only and the ODE on [-|t|, |t|]  (SUZ may add it to a file of his own, or ask LEG)
-- 6.6 weights: ∑_w |coef| ∏‖glOp‖ θ^(residual events) ≤ exp(τ · W_G(θ)) and the explicit W_G (from stepLeg_weight_le); same for the inverse.
-- 6.7 locality: Dmain, Ucoef, Uicoef, Rcoef, Qcoef depend only on the labels inside (reach)^[K₀+1] Z (the cone of the main legs):
theorem Ucoef_congr (H : ∀ j, G.supp j ⊆ (G.reach (suzuki Λ kS))^[c.K₀+1] Z → h j = h' j) : Ucoef h i = Ucoef h' i   (same for the others)
-- and for a G-letter whose leg p has G.legBound kS Z p.2.2 = some B: glOp h = glOp h' if h = h' inside B ∪ (reach)^[K₀+1] Z.
```

## 7. GateWords — design (decided, simplest correct version) and parts
Target: ThermalExpansions (FMT, SparseInputs.lean; hypotheses now A ≤ E, K₀(1+βJ)³ ≤ log E, box ≤ E², may wrap).
corr j Z: op − 1 = ginv(N) · V_old⁻¹ · (V_new − V_old) · gprod(N)  (Gate.conj, Gate.symm.mul; N = (after (late j) Z).map (stepGate j)).
Every step V = prop (gen) 1 and V⁻¹ = propInv (gen) 1 is cut into B bins (6.1); every bin is Y(τ)·U(τ), its inverse Ũ(τ)·∑_p Q(τ)^p·Y(τ)⁻¹ (6.5).
OLD/NEW: V_old uses the family of commonTerms j Z (evo_pathHam_eq: same flowGen), V_new the family of ham (j+1) Z; they agree on all labels
inside thicken Z d, d = ⌊r/(200(r₀+1))⌋ r₀ (lt_dist_of_notMem); U, Ũ, R, Q of a bin are the SAME for old and new (6.7, F r₀(K₀+2) < d), so
V_new,β − V_old,β = (Y_new,β − Y_old,β) U_β and Y_new − Y_old = ∑_w coef ∑_t (∏_{<t} G_old)(G_new,t − G_old,t)(∏_{>t} G_new);
G_new,t − G_old,t = 0 unless its leg p is LONG: legBound p ⊄ thicken Z d, which forces n_res(p) ≥ (d − F r₀ (k+2))/((2F+1) r₀) or k > d/(2F r₀).
Bins telescope: V_new − V_old = ∑_β (∏_{β'<β} V_new,β') (V_new,β − V_old,β) (∏_{β'>β} V_old,β').

### GW1 (LEG): the gate as an absolutely convergent sum over CONFIGURATIONS (no records yet)
A configuration x of the gate (j, Z): the marked bin β* and in it the G-word w*, the marked letter t and the bit new/old (the marked letter has
a long leg); for every other bin of every step its G-word (forward bins) or (Q-power, G-word) (inverse bins); for every leg in a G-letter the
side of each event (legOp = ∑ sides, nestedComm_eq_sum_sides, sideWord_eq_prod). Its operator is the product, in operator order, of
  part 0: bins of N reversed, inverse: Ũ(τ), Q(τ)^p, letters of Y⁻¹;  part 1: bins of Z reversed, inverse (old);  part 2: the telescoped bins;
  part 3: bins of N forward: letters of Y, U(τ).
```lean
theorem corr_sub_one_hasSum : HasSum (fun x : GateConfig … => gateCoef x • gateWord x) ((G.corr H rapid_F j Z).op - 1)
theorem gate_weight_le : ∑' x, ‖gateCoef x‖ * ∏ ‖letters‖ · θ^(residual events) ≤ exp(C (1+b) r) · ‖marked leg weights‖ ≤ e^(-c r log E)
```
Then the REWRITING of gateWord x into local operations (OPB's mul_prod_split_eq / prod_reverse_split_eq from the rightmost rare word,
prod_late_blocks_of_sorted for the dense U/Ũ of the bins): dense groups = (height, level-i block, segment) of side_i ≈ S^(1/2) (level i with
8 ρ_main ≤ side_i), each rare word followed by the dense factors in its cone (local, ≤ 768 side_i).

### GW2 (fresh helper or OPB, with FMT's encode): records and the path sum
Record type R (finite, LinearOrder = operator order, ↪o Rec b q via FMT's encode; label digits first):
  DENSE(part, height, block, segment): ∏ U(τ) or ∏ Ũ(τ) of the bins of a segment, at the corner site of the block (processor: CHN C5);
  GHEAD(part, step, bin, word position, i): U_i ;  GTAIL(…, l): Ũ_l ;  GQ(…, index, k): Q_k ;  GR(…, i): R_i     (CHN blocks, site of the slope)
  CORE(part, step, bin, position, σ, k, ord): CL(frameCoeff P ord, k) at the slope site (SUZ hasBlock_conj_family);
  EVENT(part, step, bin, position, interval, time rank, side, kind, y, m): CL(letter, k − interval) at the site of y (SUZ, FrameBlocks);
  SCALAR(number, index): f(number, index) • 1 at the table site of the number (SUZ TableRecords): kernel moments M(σ,k,N) with N > N₀,
    simplex factors 1/(j + m₁ + ⋯ + m_j) above a table bound, 1/N! and other rationals with large numbers.
Path order: the records of the marked letter first (they pay: (λ̄/ζ)^(t) ahead for the dense records), then operator order. nxt checks
consecutive indices, running sums, equal fields of records of one letter, the ball rule of the events (event j of interval i within
ball(z, F r₀(i+1) + (2F+1) r₀ j) of the slope; sides are free, so whole side fibres are kept and the non-linked ones cancel), and the label.
Statement: (X.only lead (lab k)).sum ζ = ∑_x gateCoef x • gateWord x up to the dropped configurations (numbers beyond their digits),
weight ≤ e^(-a₁ E); `same`, `rest`, `lab_mono` from the label digits (lab = (j, Z) encoded, increasing along the list l).

### GW3 (CHN after C1–C5): circuits — `PathSum.Small X T S Q loc`
ini/nxt/fin: diagonal blocks of digit checks and small tables (FMT PowBlock rules, CLS ClassicalBlocks); processors per site:
Proc.cases over the record kinds at the site (dense groups, G-factors, cores, events, scalars).

### GW4 (LEG): parameters and the final theorem
γ, κ, C₃, a₁ given. a = x^(-κ'), κ' ≤ κ/10; Suzuki order p with γκ'p ≥ C₃ + 6 (events E^(-C₃-3) with positions and choices);
B = 2^⌈log₂(C(1+b)² log E)⌉; cut-offs K₀ = ⌈log(10 C₃ log E)/a⌉, K_max = ⌈log(10 a₁ E)/a⌉ (longer legs dropped), N, N₀, m₀, nw = O(C₃/(γκ'));
level i: side_i ∈ [8 ρ_main, M · 8 ρ_main]; S = E^κ, T = E^κ. Check: every record ≤ ζ = E^(-C₃) after payments; dense records paid by the
marked letter: E^(-c(p) r) with c(p) = (γκ'p − C₃ − 2)/(400 F r₀²) against E^(C₃ · 256 C r/side_i) · e^(C(1+b) r).

### 7'. Correction of the coordinator (14:00), adopted
* B = 2^⌈κ' log₂ E⌉ bins (a power of E, like 1/a): τ^N = E^(−κ'N), so N, N₀, m₀, nw are CONSTANTS (depending on C₃, γ, κ'). Main atoms weigh
  ≈ τ C b = E^(−κ') C b: still not rare, so the dense U(τ), Ũ(τ) stay. The bin index has κ' log₂ E digits (C₂ ≥ κ' + …, independent of C₃).
  A dense group = the bins of the steps of one block segment: ≤ side_i · B · C factors ≤ S = E^κ for side_i ≤ S^(1/4), κ' ≤ κ/4.
* PAYMENT of one rare G-letter with ONE residual event: it pays for all its records — GHEAD, CORE, its EVENT records, GTAIL, the scalar
  records, the Q's are rare themselves — and for the dense records split off by it (the two segments of its own block and the reached
  dense factors in its cone: ≤ 256 · (C · 768)² records, a constant C_split). So a residual event must weigh ≤ ζ^(C_pay), C_pay = C_split + 12,
  i.e. γκ'p ≥ C_pay C₃ + 3 + 2/(…): a larger CONSTANT Suzuki order. The marked letter pays in addition for the dense records of the gate.

## 8. FINAL DESIGN of GateWords (replaces §7 GW1/GW2 grouping; decided 15:00): INTERACTION PICTURE, NO DENSE BACKGROUND
Why: with the old plan (dense U's of all steps as background records, rare words moved by cones) the records of a path depend on
non-local cones (which blocks a rare word reaches), which nxt (consecutive records only) cannot check, and the norms of dense groups
need near-unitarity anyway. New: the time-ordered bin steps t = (Y, β) of V_new N (Z's B bins first, then the bins of `gateSteps`),
V_t = Y_t U_t (SUZ hasSum_bin), D_{≥t} = U_t U_{t+1} ⋯, Ŷ_t = D_{≥t}⁻¹ Y_t D_{≥t}:   ∏_t (Y_t U_t) = D_{≥0} ∏_t Ŷ_t.
U_t is the same for old and new ⇒ D_{≥0} cancels:
  corr − 1 = (∏_{t rev} (Ŷ_t^old)⁻¹) ∑_{t* bin of Z} (∏_{t<t*} Ŷ_t^new)(Ŷ_{t*}^new − Ŷ_{t*}^old)(∏_{t>t*} Ŷ_t^old),
and in the marked bin the word telescopes once more (old letters before the marked one, new after it).
LEAN (GibbsDepth/GateWords.lean, compiles; one sorry): Scales.GateParams (kS a c B), Scales.gateSteps H hν j Z, Scales.binSteps H hν B j Z,
Scales.binFam H B j Z new t, Scales.binMain H prm j Z new t (Dmain), Scales.binLetter H prm j Z new t (glOp), Scales.binU, Scales.binUinv
(Ũ ∑_m Q^m), Scales.conjAt H hν prm j Z k X = D_{≥k}⁻¹ X D_{≥k};  GateConfig ι n {mark : Fin n, pos : ℕ, new : Bool, inv fwd : Fin n → List
(Leg.GLetter ι)}; gateCoef B x; Scales.fwdOp; Scales.gateWord H hν prm j Z x = ∏_{k rev} conjAt k (∏ rev inv letters) * ∏_k conjAt k (fwdOp k);
THEOREM Scales.corr_sub_one_hasSum (hZ) (hB) (hτ) (ha) (hmain) : HasSum (fun x => gateCoef prm.B x • G.gateWord H hν prm j Z x) (corr − 1).
LAYER 2 (LEG, "rewriting into local operations"): conjAt k is multiplicative, so conjAt k (letter) = ∑_{sides} sign • ∏_{pieces π} conjAt k π,
pieces: U_i, each CL-event, the CL-core, Ũ_l, each Q_k (or R_i, Ũ_l, Q_k). For a piece π on a ball of radius ≤ side_i/8:
  conjAt k π = (∏_{b ∈ E(π), rev} (D_b^{≥k})⁻¹) π (∏_{b ∈ E(π)} D_b^{≥k})   EXACTLY,  E(π) = level-i blocks with zone ⊆ thicken(ball π, 768 side_i)
(cone lemma: unreached blocks act trivially), D_b^{≥k} = product of the dense factors of block b from bin step k on (ONE dense record),
(D_b^{≥k})⁻¹ = ∏_{f rev} Ũ_f ∑_p Q_f^p (dense segments of Ũ's between Q insertions). Every dense record belongs to a piece; a piece pays
2·|E(π)| + (#Q) records; |E(π)| ≤ C_blk = 4 · 1543² (≤ 4 stage values near a point). Records: PIECE, BLOCK, SEG, QINS (+ scalars).
REQUIREMENTS (new): R1 (SUZ/CHN) every stepLeg p is skew-adjoint (ν = nuF real), so D_main(s)ᴴ = −D_main(s), invPart_i = (propPart_i)ᴴ,
‖U(τ)‖, ‖Ũ(τ)‖ ≤ 1 + ε, ‖Q(τ)‖ ≤ 3ε with ε = ∑_{i>N} |τ|^i ‖propPart_i‖ (exact propagator unitary) — without it ‖D_b‖ ≤ e^{C b side_i r₀}.
R2 (coordinator/TOP) ThermalExpansions needs a bound on the base scale, e.g. (G.s : ℝ) ≤ E^(κ/8): inside a level-0 tile the restoration
order is arbitrary (code ties), so blocks must be level-i tiles with 8 F r₀ (K_max+2) ≤ side_i ≤ E^(κ/4); TOP's s ≈ e^{K₀(1+βJ)} = E^{o(1)}.
R3 (GEO?) the stages lev Y of the late-j steps anchored within distance 770 side_i of a point take ≤ 4 values (i ≤ j+1).
R4 (OPB-type) conj lemma: (l.reverse.map g).prod * X * (l.map f).prod = ((l.filter p).reverse.map g).prod * X * ((l.filter p).map f).prod
for f x, g x inverse, on zone(block(π x)), X on W, p ⊇ {x : zone ⊆ thicken W (768 side_i)} (…_of_sorted hypotheses).

## 9. CURRENT DESIGN (15:40; replaces the conjugation of §8): NEAR / FAR letters (coordinator's fix of R1 = false)
R1 is FALSE (nuF complex: the steps are imaginary-time-like, ‖∏ steps‖ ~ e^{C b #steps}); per-piece conjugation is unaffordable.
* NEAR letter: letterRad x + r₀ ≤ side_i/8 (count-based radius: max((K₀+1)F r₀, (k+1)F r₀ + (2F+1) r₀ n_res); its support lies in the zone
  of the level-i block of its step). Near words join the dense factor: U'_t = (1 + N_t) U_t (1 + N_t = propagator of the near letters).
* FAR letter: otherwise (≥ side_i/(16(2F+1)r₀) residual events). Y_t U_t = (1 + F'_t) U'_t, F'_t = Far_t (1 + N_t)⁻¹; interaction picture
  with D' = ∏ U'_t; D' cancels between old and new (near parts of Z's bins equal: zones ≤ 3 side_i ≪ d, needs side_i ≤ d/4: κ_eff < 4γ).
  corr − 1 = (∏_{t rev} ∑_m (−F̂'^old_t)^m) ∑_{t*} (∏_{t<t*} (1+F̂'^new_t)) (F̂'^new_{t*} − F̂'^old_{t*}) (∏_{t>t*} (1+F̂'^old_t)).
LEAN (GateWords.lean, compiles, sorry only in corr_sub_one_hasSum and glOp_eq_sum_sides): Scales.GateParams {kS a c B i}, gateSteps, binSteps,
binFam, nStages, letterRad, IsFar (decidable), binMain, binLetter, farCoef, nearInvCoef, nearProp, nearPropInv, binU (= (1+N) U(1/B)),
binUinv (= Ũ ∑Q^m (1+N)⁻¹), conjAt (by D'_{≥k}); FWord ι = List GLetter × List GLetter (far word, near inverse word); GateConfig ι n {mark,
pos, new, inv : Fin n → List FWord, fwd : Fin n → Option FWord}; Scales.pairCoef, gateCoef, pairOp, stepAt, invOp, fwdOp, gateWord,
corr_sub_one_hasSum (hZ hB hτ ha hfar hnear hmain hzone).
* LAYER 2 (REC's proposals, adopted): ONE DRESSING PER SLOT: conjAt k X = (∏_{b∈E rev} (D'_b^{≥k})⁻¹) X (∏_{b∈E} D'_b^{≥k}) with the STATIC set
  E = blocks (stage, level-i tile) that can contain late steps (tile within r₀ of a stage line) inside thicken(ball(slope of step k, R), 768 side_i),
  R = max letterRad over the far letters of the slot. Strip geometry ⇒ |E| ≤ C (1 + R/side_i), #steps(E) ≤ C M² r₀ (R + side_i): records and
  norms e^{2 C b #steps(E)} are LINEAR in R and paid by the far letter attaining R (b ≤ (log E/K₀)^{1/3} ≪ log E). Blocks ordered by
  (pre_i, tile) (equal pre_i ⇒ disjoint zones; meeting zones ⇒ all steps of the smaller pre_i first), no heights. Inside a dressing block:
  near words of its bins split the U' segments (paid by the near words), Q insertions and near inverse words in the inverse blocks.
* Records (REC): HEADER, PIECE, SEG, QINS, BLOCK, SCALAR; path order = operator order except inside a slot (letters in list order with running
  sums, then the dressing); payment = running credit inside a slot. Validity of block contents is checked by the processors (op = 0).
* R2 DONE (FMT): ThermalExpansions assumes (G.s : ℝ) ≤ E^(κ/8). R3 (≤ 4–5 stages near a point / strip count) → OPB after GW1.

### 9'. Status 16:30 — Layer 2 in Lean (GateWords.lean compiles; only corr_sub_one_hasSum is sorry, OPB)
* LegPieces.lean (SUZ, proved): Leg.GPiece, legEvents, glEvents, sidedEvents, glPieces, TermLabels.pieceOp, glCoefS, Terms.glOp_eq_sum_sides (hh).
* GateWords.lean, proved: supportedOn_{prop,inv,rem,defect}Part; Terms.supportedOn_stepLeg / stepLeg_eq_zero / supportedOn_Dmain (reach^[K₀+1] Z)
  / supportedOn_glOp; Scales.terms_binFam; supportedOn_binLetter (thicken {anchor t.1} (letterRad + r₀)); wordRad, pairRad, invRad, fwdRad;
  stepAt_mem_order; supportedOn_pairOp, supportedOn_invOp, supportedOn_fwdOp; generic reached_filter, conj_eq_conj_reached, conj_eq_conj_filter,
  cons_after_sublist; slotAnchor, dressSteps (static: bin steps from k on with block zone meeting thicken {slotAnchor k} (R + 768 side_i));
  conjAt_eq_dress, conjAt_invOp_eq_dress, conjAt_fwdOp_eq_dress (dressing radius = slot radius + r₀).
* Assigned: OPB corr_sub_one_hasSum (+ long version, markLong), then R3 = strip counts (card_late_near_le, card_blocks_near_le); SUZ FarLetters.lean
  (Grönwall, near inverse, far bounds with dressing exp(Λ'·letterRad)); REC records/path sum (one dressing per slot, (pre_i, tile) order); CHN circuits.
* Needed later (GW4, LEG): parameters (level i with 16 F r₀ (K_max+2) ≤ side_i ≤ E^(κ_eff/4), κ_eff = min(κ, 2γ)/2 etc.), the hypotheses of
  corr_sub_one_hasSum and hU from the parameters, dropped configurations ≤ e^{-a₁E}, cap of the dressing radius by the gate size.

## STATE AT THE PAUSE (LEG)
FILES OWNED (all compile with /opt/lean/chk.sh):
* GibbsDepth/IntervalDyson.lean — 626 lines, 0 sorry (P1b: simplexWeight, coef, hasSum_words, norm_all_words, nestedComm_eq_sum_sides, sideWord_eq_prod …).
* GibbsDepth/LegWords.lean — 561 lines, 0 sorry (P1c: Terms.hasSum_evo_legs, summable_legs, legOp_eq_zero, supportedOn_legOp, legOp_congr).
* GibbsDepth/GateWords.lean — 944 lines, 1 sorry (`Scales.corr_sub_one_hasSum`, being proved by OPB in its own files GateSums.lean /
  GateCorrSum.lean; OPB will delete the sorried copy here). Imports StepWords (SUZ), LegPieces (SUZ), OperatorBlocks (OPB).
* StepWords.lean was handed to SUZ (proved by SUZ, 0 sorry); LegPieces.lean is SUZ's (proved).
PROVED in GateWords.lean: prod_range_sub_prod_range; Scales.corr_op_sub_one; stepFamily/oldFamily/newFamily with terms_*, sum_*,
gen_eq_stepFamily, gen_succ_eq_newFamily, gen_eq_oldFamily, oldFamily_eq_newFamily, legOp_old_eq_new; TermLabels.reach_supp_subset_thicken,
evBound_subset, foldl_evBound_subset, ivBound_subset, foldl_full_subset, legBound_subset_thicken; supportedOn_{prop,inv,rem,defect}Part;
Terms.supportedOn_stepLeg, stepLeg_eq_zero, supportedOn_Dmain, supportedOn_glOp; reached_filter, prod_reverse_mul_prod, prod_mul_prod_reverse,
conj_eq_conj_reached, conj_eq_conj_filter, cons_after_sublist; Scales.terms_binFam, supportedOn_binLetter, le_foldr_max, letterRad_le_wordRad,
nonempty_of_mem_order, stepAt_mem_order, supportedOn_pairOp, conjAt_eq_dress, supportedOn_invOp, supportedOn_fwdOp, conjAt_invOp_eq_dress,
conjAt_fwdOp_eq_dress, exists_level.
DEFINITIONS (design §9, near/far): GateParams {kS a c B i}, gateSteps, binSteps, binFam, nStages, letterRad, IsFar, binMain, binLetter, farCoef,
nearInvCoef, nearProp, nearPropInv, binU (= (1+N)U), binUinv, conjAt, FWord, GateConfig, pairCoef, gateCoef, pairOp, stepAt, invOp, fwdOp,
gateWord, slotAnchor, dressSteps, wordRad, pairRad, invRad, fwdRad.
OPEN, with the next concrete step:
* GW1 (OPB, in progress): corr_sub_one_hasSum + summable_gate + the long-marked-letter version (indicator markLong).
* Layer 2 (LEG): next step = `supportedOn_binU_binUinv` (dense factors in block zones when (K₀+1)F r₀ + r₀ ≤ side_i/8; needs a lemma
  SupportedOn.tsum: use supportedOn_iff_mem_range / embed_restrict with the continuous map embed ∘ restrict, `Matrix.tsum_apply` does not
  exist) and the inverse relations binU * binUinv = 1 = binUinv * binU (from U Ũ = 1 − Q, Neumann, and (1+N)(1+N)⁻¹ = 1 of SUZ's FarLetters);
  then the grouping of dressSteps into (pre_i, tile) blocks (REC) and the Neumann/near expansions inside the dressing.
* Weights (SUZ, FarLetters.lean in progress): Grönwall bounds, near inverse, far-letter bound with dressing exp(Λ'·letterRad).
* R3 strip counts (OPB after GW1): card_late_near_le, card_blocks_near_le (assigned with statements).
* Records / path sum (REC, in progress, one dressing per slot); circuits GW3 (CHN).
* GW4 (LEG): parameters (κ_eff = min(κ, 2γ)/2, level i via exists_level with w₁ = 16F r₀(K_max+2), w₂ = E^(κ_eff/4), s ≤ E^(κ/8)),
  derive the hypotheses hτ hfar hnear hmain hzone and hU from the parameters, cap the dressing radius by the gate size, bound the dropped
  configurations by e^{-a₁E}, assemble ThermalExpansions with REC's path sum and CHN's circuits.
