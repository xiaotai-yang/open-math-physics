# Alternatives for the last stage of Theorem 1 (sharp depth E / log E), 23 Dec 01:10

Author: the helper of TwoRingAbsorb/TwoRingScales/TwoRingPressure. This is a design on paper. Nothing here is
in Lean. Where I write "checked" I mean checked on paper against the statements in the project.
Notation: SHARP.md and the paper.
- `R = E/log E`, tile side `N = C_N R`, accuracy `e^{-aE}` per tile, so `E ≈ (N/C_N) log N`.
- A thermal gate of length `r` has deviation `e^{-c r log r}`, and its words of degree `d` have weight
  `e^{-c r log r - c d}` (Prop. 6).
- An *atom* is a restoration-flow factor `F_Z` or `A_Z`, of order-one norm. Each atom carries a real-time
  *leg* `e^{itK} P_Z e^{-itK}`. A leg of length `t` costs degree `≍ e^{t/2}` (Eq. (111)).

## 0. Short answer

1. **I found no route to the sharp `E / log E` that avoids the expensive part of P2 and P3.** By this I
   mean putting letters of a word on other hardware, with a schedule that depends on the word.
   - Two quantitative facts, **O1** and **O2** (Section 1), explain why.
   - All proposed alternatives fail on one of them: other representations, local rotations, classical
     labels, a temperature-dependent constant, and several tile sizes. In-place execution even with
     optimal local scheduling still loses a factor `log log E`.
2. **The absorption idea works, but only for truncation errors of whole gates.** Lemma 24 is applied at
   the change of scale `y → X` that introduces a gate, with the paper's noise level `t = e^{-y^{b₁}}`.
   A constant `t` is not possible (Section 2.1). It does not work for a concentrated burst inside a
   long chain; Section 2.3 gives the exact reason.
   - Consequence: a thermal gate of length `r` needs only degree
     `K_r = min(C (r + y^{a₁})² y^{b₁}, aE)`, and the truncation becomes **exact**. This is a gain for
     `r ≤ E^{1/2 - O(γ)}` at the last change of scale (`y = X₂ = E^γ`).
   - The middle stages simplify: a single sweep with the existing poly-cost blocks covers all lengths
     `r ≤ R^{1/k}`, with no leftover gates moved to the left.
   - The last stage keeps the long gates `r ≥ R^{1/k}`, and for `r ≥ √(aE/C)` their full degree `aE`.
     **O2** applies exactly there.
3. **SHARP's simplification 1 also simplifies T2 and T3** (Section 4). Before `S` acts, every site holds
   a known letter.
   - So Lemma 41 and Lemma 46 (borrowing from a nontrivial state) and Lemmas 37 and 38 are not needed
     there.
   - What remains: Lemma 40 (compression of low Hamming weight), Lemma 43 (product-word phase), the one
     angle update, and an executor for words.
   - With power slack in the precision condition (`E ≤ L^{2-κ}`), T3 is the serial executor and T2 is
     the T1 executor with tile = torus.
4. **Recommendation** (Section 5):
   - Keep P1 to P3 for T1, with power slack `L ≥ E^C`.
   - Add absorption to shorten and unify the stages below `R^{1/k}`.
   - Prove T3 next with the serial executor (cheapest), then T2.
   - Do not spend time on QSVT, linear systems, growing-region rotations or classical labels for bursts.

## 1. Two facts that every method must respect

### O1. Counting: the structure of the gates must be used
Claim: a structure-free method cannot work. Suppose `G = 1 + b`, where `b` is any operator on a square of
side `r` with `‖b‖ ≤ ε₁ = e^{-c r log r}`. Preparing `G|w⟩` to accuracy `ε₂ = e^{-aE}` with `M` two-site
gates needs `M ≳ q^{r²} / poly(N)`.

Proof by covering numbers:
- The targets contain a ball of radius `≍ ε₁` in real dimension `2(q^{r²} - 1)`. It needs
  `(ε₁/ε₂)^{2q^{r²}-2}` balls of radius `ε₂`.
- Circuits with `M` gates, gate parameters rounded to `ε₂/M`, give at most `(CM/ε₂)^{q⁴M}` states (times
  the number of layouts).
- With `log(ε₁/ε₂) ≥ ½ aE` for `r ≤ N` this gives `q⁴ M log(CM/ε₂) ≥ q^{r²} aE`, hence the claim.
- For `r ≥ C√(log N)` this exceeds `N³ ≥ M`.

So every method must use that the corrections come from the local Hamiltonian, through words, atoms,
paths and frames.

Consequence for the proposed ideas:
- A *direct construction of χ = G|w⟩/‖…‖ by local rotations on growing regions* is only as good as
  the structured block of each rotation.
- χ is the unique kernel vector of the gapped constraint Hamiltonian `H_I = Σ q_i†q_i` (Lemma 37). One
  rotation from scale `ρ` to `2ρ` is a one-angle update with the projector `Π_{2ρ}`. A block of
  `Π_{2ρ}` at accuracy `e^{-aE}` is exactly Eq. (567) with words.
- The geometric series of depths needs a cost `O(ρ)` per scale *at full accuracy*. O2 rules this out at
  the top scales.

### O2. Bursts and legs: in-place execution of the expansion has depth ≳ R log log E, and ≳ R log R ≈ E with a fixed schedule

Weight of the relevant words, for a gate of length `r` (any `r ≤ (a/2c)R`):
- Atoms of the ordinary factors have weight `(C_M r Δ)^{n₀}/n₀!` (Section 8.3). For a *burst*, i.e.
  `n` atoms at one anchor, this is `≍ C^n/n!`, from the time ordering in the restoration interval.
- Their legs of lengths `t_i` cost degree `Σ_i e^{t_i/2}`.
- Within the budget `aE` there are therefore words with:
  - `n ≍ (a/2) R` atoms at one anchor (since `n log n ≈ (a/2)E`);
  - legs with `e^{t_i/2} ≈ log E` each, so `Σ_i e^{t_i/2} ≈ (a/2)E`;
  - weight `≳ e^{-aE}`.
- They cannot be dropped: their total weight is not below `e^{-aE}` (choose the constants consistently).

(i) Depth of in-place execution, with any schedule, even a word-dependent local dataflow schedule:
- The letters of such a burst overlap at the anchor, so they form a chain in the restoration order.
- Each atom needs its legs. Merging the legs of consecutive atoms
  (`e^{-it_iK} e^{it_{i+1}K} = e^{i(t_{i+1}-t_i)K}`) leaves `|t_{i+1} - t_i|` frame steps between them.
  Spreading an operator by distance `v|Δt|` needs depth `≳ |Δt|` (Lieb–Robinson).
- The real times are independent of the restoration order. So for the burst words with `t_i` spread over
  `[0, 2 log log E]` (also within budget), depth `≥ Σ_i |t_{i+1} - t_i| ≍ (2/3) log log E · n
  ≍ (a/3) R log log E`. This is **R log log E, not sharp**.
- The `log log` is intrinsic to the filter: `μ` must be analytic and bounded in a strip of width `≥ 1/2`
  (for the shift by `i/2` in Eq. (87)). Such a function cannot decay faster than `exp(-C e^{π|u|/w})`,
  by the log-integrability of `log|μ|` on the boundary of the strip (a Hardy-space fact). So a leg of
  length `t` can never cost more than `e^{O(t)}` degree, and the argument above holds for every
  admissible kernel.
- Every known quasi-local representation of the imaginary-time flow at low temperature uses such
  filtered real-time legs (the restoration flow, Hastings' belief propagation, modular flows).

(ii) Depth with a fixed schedule, i.e. a circuit whose letter slots do not depend on the word:
- The tile product has `≍ log R` length layers between `√E` and `(a/2c)R`. Each layer alone has words as
  above with a burst of `≍ (a/2)R` atoms at *any* anchor, because the budget of a layer is
  `aE - c r log r ≥ (a/2)E`.
- A fixed schedule must reserve this capacity in every layer at every site, so depth
  `≳ (a/2) R log R ≈ (a/2C_N) E`.
- This is the "E^{1+o(1)} without cuts" of SHARP.md, with the reason made precise.

Conclusion of O2:
- Removing the logarithm needs a word-dependent schedule (digital data).
- Removing the `log log` also needs the legs of one burst to run on *different* hardware in parallel.
  That is what the cuts (Bell pairs, cost `q` per cut, absorbed in `e^{ηd}`) do in Lemma 39.
- Both are exactly P2 and P3.
- O2 is a statement about executors of expansions built from local blocks with legs. It covers all
  proposed alternatives (Section 3), since each of them ends in sequential calls of such local blocks.

## 2. Absorption (Lemma 24) — what works and what does not

### 2.1 What Lemma 24 allows (checked against `local_stability` in `LocalStability.lean`)
- `noiseMap t` is the average of `X ↦ K_z X K_z†` with product matrices `K_z = ⊗_x K_{z_x}`. Each `K_{z_x}`
  is `(1 + t Σ_j z_j U_j)/norm` (Eq. (411)).
- Condition: `(stabilityConst q / t²)^s · ε ≤ 1/(1000 d)` for perturbation maps `id + L_i` on `≤ s` sites,
  with `‖L_i‖ ≤ ε` and overlap number `≤ d`.
- **Where `E` sits, checked against Eqs. (409), (417), (419) to (421).** `E` is inserted for free by
  Eq. (417) at the input of the *common* amplitude `V` (`VV† = Σ_z c_z G_z P_z G_z†`), in the coordinates
  `X_z = A_{R_z}(P_z)` with `R_z = V^{-1} G_z`.
  - Perturbations of a branch must therefore be transported through `R_z`. Its cones have polynomial
    radius in the old length `y`, and log-norm cost `poly(y)` on every cone (Section 17.2).
  - The resulting product Kraus matrix `C` returns to the branch as the new output factor
    `V C V^{-1}`, which must be a *weak* gate: deviation `t e^{y^{a'}}` (Eq. (421)).
- **So `t` cannot be constant.** With `t = 1` the factor `VCV^{-1}` is far from identity, with block
  scale `e^{poly}`. The paper's `t = e^{-y^{b₁}}` is needed.
- The absorbable size of a perturbation on `s` sites is therefore `ε ≤ (t²/C_q)^s / (1000 d)
  = C_q^{-s} e^{-2 s y^{b₁}} / (1000 d)`, with `C_q = 6 q⁴ |NoiseIndex q|`.
- Needed extension: Lemma 24 with *per-item* bounds `‖L_i‖ (C_q/t²)^{s_i} ≤ 1/(1000d)`. The proof is
  unchanged: the coefficients factor over the connected components of the overlap graph.

### 2.2 Truncation of whole gates: works (sketch with parameters)
Order of the product, checked: `thermalProd p D = gprod(D(p-1)) ⋯ gprod(D 0)`, so the shortest stage acts
first on the input. Inside a stage there are `O(1)` layers of gates of diameter `O(l_j)`. The frame has
radius `O(ℓ₀)`.

Construction:
- For each thermal gate `g_i` (length `r_i`) take the truncation `ĝ_i` of its expansion (Prop. 6) at
  degree `K_i`.
- Write `g_i = ĝ_i (1 + Λ_i)` with `Λ_i = ĝ_i^{-1}(g_i - ĝ_i)`, local on `supp g_i`, of norm
  `≤ 2 e^{-c(r_i log r_i + K_i)}`.
- Move all factors to the input. For `G = ĝ₁(1+Λ₁)ĝ₂(1+Λ₂)⋯` one has `G = (∏ĝ_i) ∏_i (1 + Λ'_i)` with
  `Λ'_i = P_i^{-1} Λ_i P_i`, where `P_i` is the product of the *truncated* gates acting before `g_i`
  (checked for two factors: `ĝ₁(1+Λ₁)ĝ₂ = ĝ₁ĝ₂(1 + ĝ₂^{-1}Λ₁ĝ₂)`).
- Since earlier gates are not longer, the cone of `supp g_i` through `P_i` has radius
  `≤ r_i(1 + Σ_j C M^{-j}) + O(ℓ₀) ≤ C₁ r_i`.
- Then transport through `R_z = V^{-1}G_z` of the old length `y` (Section 2.1). This adds `y^{a₁}` to
  the radius and the factor `e^{C(r_i + y^{a₁})²}` to the norm (log-norm cost on the cone).
- Hence `s_i ≤ C₁²(r_i + y^{a₁})²` sites and `‖Λ'_i‖ ≤ e^{C(r_i + y^{a₁})²}‖Λ_i‖`.
- The map `X ↦ (1+Λ')X(1+Λ')†` is `id + L` with `L` Hermiticity-preserving, local and `‖L‖ ≤ 3‖Λ'‖`.
- The overlap number is `d ≤ C₂ log R` (`O(1)` gates per length and site, `≤ log_M R` lengths).

Lemma 24 then needs `12 e^{C(r + y^{a₁})² - c K_r} ≤ (t²/C_q)^{C₁²(r + y^{a₁})²} / (1000 C₂ log R)`.
This holds for
`K_r := ⌈C₃ (r + y^{a₁})² (y^{b₁} + log C_q) + C₃ log log R⌉ = O((r + y^{a₁})² y^{b₁})`.

Result:
- The ensemble with **truncated gates and product inputs (one-site Kraus products from Lemma 24) is
  exact**. The truncation costs nothing.
- Every gate needs degree only `min(K_r, aE)`.
- At the last change of scale (`y = X₂ = E^γ`, so `y^{b₁} = E^{γb₁}`) this is a gain for
  `r ≤ E^{1/2 - γb₁}`. For longer gates nothing is gained.

This is done inside the change of scale that introduces the gate (Lemma 25 / `making_room`), on the
mathematical ensemble, before any circuit exists. It cannot be done later in the circuit: there the frame
`U` contains the earlier updates `S` of other tiles, of radius `O(N)`, and the cone becomes the whole tile.

Use in the construction:
- A gate of length `r ≤ R^{1/k}` now has an exact block from the existing poly-cost blocks
  (`NearBlock`/`BlockGate` with words of degree `O(r^{2+b₁})`). The cost is `poly(r) ≤ R^{1/2}`, done
  in place, with no digital routing and no leftover.
- The middle stages `ℓ₀ → X₁ → X₂` and the "exact correction moved to the left" become one sweep. The
  old reason for two steps (`N_gates · e^{-cℓ log ℓ} ≤ 1` on a tile) disappears, because errors are
  absorbed exactly instead of added.
- The last stage then contains only gates with `R^{1/k} ≤ r ≤ (a/2c)R`.

### 2.3 Concentrated error in the middle of a long chain: fails (exact reason)
The proposed version: truncate the bursts (more than `K` letters per small cell) and absorb the dropped
words. A dropped word is `W = W_after · B · W_before`, where the burst `B` at an anchor `x` sits between
chain letters at `x`.
1. *As part of one gate.* Then the error `e = Σ_bursty W` is a sum of words, and `Λ = ĝ^{-1} e` lives on
   the whole gate support (`r²` sites). Absorption needs `‖e‖ ≤ C_q^{-C r²}`. For `r ≥ √R` this is far
   below the burst weight `e^{-aE}`. Lemma 24 needs a *product* (or cluster) structure with small
   activity per site; a sum of words is not of that form.
2. *As a polymer of its own.* A cluster form would charge each dropped word only for the sites it
   touches. But those sites include the chain: up to `≍ E` sites carrying letters and atoms of order-one
   weight (`e^{-c}` per site, not `≤ 1/C_q`). The burst pays only for its own cell. Precisely: the
   polymer condition `e^{-n log n} · e^{-c|chain|} ≤ C_q^{-(|chain|+s)}` fails as soon as
   `|chain| ≫ n log n / log(C_q e^{-c})`.
3. *Moving it to the input.* The burst does not commute with `W_before`, which touches `x` earlier. So
   the error cannot be moved to the input without conjugation through the earlier part of the word. That
   part consists of order-one-weight atoms with legs, so the conjugated error spreads with order-one
   weight per site.

So bursts inside long words can be neither dropped nor absorbed. With in-place execution they force
O2 (i). The same argument settles **"rare events as classical labels"**. A classical label needs a
positive decomposition `GρG† = Σ_b p_b K_b ρ K_b†`, and the cross terms between labels are not positive.
The only source of positivity is the noise map, which needs the same concentration next to the input.

## 3. The other proposals

| Idea | Verdict | Exact reason |
| --- | --- | --- |
| Recursion over scales with cost `C r` per length | fails at the top lengths | The cost `C r` at full accuracy is excluded by O2 (bursts of `≍ R` atoms with legs at every length `r ≤ (a/2c)R`). Below `R^{1/k}` it is not needed (Section 2.2). |
| High-order QSVT / QSP with few work spins | no gain | QSVT only replaces outer series (Eqs. (567), (568)), which are already short. Each inner call is a block of a local factor of order-one norm (`e^{F_Z}`, real-time legs). Approximating `e^x` on `[-1,1]` to `ε` needs degree `Θ(log(1/ε)/log log(1/ε))`, so `≍ aR` sequential calls per factor: O2 again. QSVT of a global function of `K` has a block scale exponential in the area. |
| Linear systems for Π in Eq. (566) | no gain | QSVT inversion of `QTT†Q` with condition number `O(1)` needs degree `O(log(1/ε)) = O(E)` calls of the block of `T`. Each is a word executor, so it is worse than the geometric series (567), where each power brings `E^{-50}`. |
| Direct construction of χ by local rotations on growing regions | equivalent to (567) | O1 forces structured rotations, and each rotation is a projector update at accuracy `e^{-aE}`. O2 at the top scales. A multigrid variant (accuracy `e^{-cρ log ρ}` at scale `ρ`, corrected later) still needs the top scale at accuracy `e^{-aE}`. |
| Classical labels for rare events, other branch choices | fails | See Section 2.3. Labels need positivity, which needs concentration next to the input. |
| More than one tile size | fails | Bursts are word-dependent (coherent). A tile size chosen per burst is digital control, i.e. P2. |
| Temperature-dependent constant in T1 | no gain | It removes only the `polylog(Δ)` factors (`Δ = 1 + βJ`). The `log log E` of O2 (i) and the `log R` of O2 (ii) come from `E`, not from `β`. |
| Digital pre-multiplication of in-cell letters (product of a burst computed classically by a parallel prefix, applied as one matrix) | fails | In-cell blocks on cells of side `D` need synthesis of `q^{D²}`-dimensional matrices, so `D ≤ c√log N`. The letter count drops only by `≍ D`, while `log N` is needed. |

What in-place execution can still give, as a weaker statement (not recommended):
- Depth `C R log log E` with a local dataflow schedule and merged legs: each site fires its next letter when the
  letter's other sites are ready, and the records of a burst are streamed from a storage area of
  side `√R` next to the anchor.
- This still needs local digital records and streaming. It is not much simpler than P2, and it is not
  sharp. Not worth it.

## 4. Regimes T2 and T3 with the same tools

Key observation (SHARP's simplification 1 applied to the whole torus):
- The state before the update is `U|w⟩`, and `S` acts first, on the known product word. So every site
  holds a known letter when `S` starts.
- The target is `χ ∝ G|w⟩` with `G = 1 + Σ_ω z_ω W_ω`. A word changes at most `E polylog E` sites.
- So the data register always lies in the span of words of Hamming weight `≤ E polylog E` relative to
  `w`. **Lemma 40** compresses all such vectors, and their span, into a fixed fraction of the sites by
  a fixed unitary.
- This replaces Lemmas 41 and 46 (borrowing from a nontrivial state) and Lemmas 37 and 38 (kernel
  projections).
- The phase on the input line is a phase on a product word, **Lemma 43**. The update is `one_angle`.

**T3** (`log E < m^{a₀}`, `E > L^{c₀}`):
- Time `poly(E, L) · exp(poly m)` is allowed.
- Ingredients:
  - Prop. 6 at budget `C E`, with the absorption of Section 2.2 for the short gates (optional);
  - a **serial executor**: one word at a time in its order, an addressed letter executed by a scan of
    the controls, records on `E polylog E` slots;
  - Lemma 40 for space; Lemma 43 and `one_angle` for the update.
- With power slack in the precision condition, `E ≤ L^{2-κ}` instead of `L²/polylog L`, the space margins
  are trivial. This is the cheapest complete regime: no parallel executor, no cuts, no batches.
- Weaker statement obtained: Theorem 1 for all `E ≤ L^{2-κ}` with `log E < m^{a₀}`. With the full
  precision condition (5), only the polylog space margins remain to be checked (Section 26 of the paper).

**T2** (`log E ≥ m^{a₀}`, `L < C R`, so `L log L ≲ E`):
- One update on the whole torus in depth `O(R)` (`≥ L/C`).
- With `E ≤ L^{2-κ}` the space is `L² ≥ E^{1+κ/2}`, and the T1 executor (P1 to P3 with power slack)
  applies with tile = torus and the same exponents.
- The only change: the number of letters `E polylog E` is compared with `L²`, not with `N²`.
- Without power slack (only `L² ≥ E polylog E`) the paper's Section 25.6 is needed, with batches and
  allocation by dyadic sizes. I see no simpler way there.

So the "weaker statement with power slack": Theorem 1 holds whenever `E ≤ L^{2-κ}`.
- Below `L^{c₀}`: T1 plus `polylog_ensemble`. `polylog_ensemble` gives `C E^k ≤ exp(k m^{a₀})`, which
  fits the temperature term when `log E < m^{a₀}`.
- Between: T2 and T3 as above.
- Only the last factor `polylog` in condition (5) needs the tight versions.

## 5. Recommendation

1. **T1:** keep P1 (word expansion with power slack), P2 (digital data) and P3 (cuts, no sorting networks)
   as planned. O2 shows that the word-dependent schedule and the parallel legs are needed. They should
   be stated so that they are used *only* for the gates of length `≥ R^{1/k}`.
2. **Absorption (Section 2.2), optional but cheap.**
   - A per-item version of `local_stability` (same proof).
   - Then one lemma inside the change of scale (`making_room`): "truncated new thermal gates with degrees
     `K_r = O((r + y^{a₁})² y^{b₁})` give an exact ensemble". The inputs change by the one-site Kraus
     products of Lemma 24 with the paper's `t = e^{-y^{b₁}}`. Ingredients: the gate order of
     `thermalProd` and the transport through `R_z = V^{-1}G_z`.
   - This removes the leftover gates and the second middle stage. Before formalizing, check: (a) the
     cone bound `C₁ r` through all earlier truncated gates, using `LocalCost` for the frame; (b) that
     Prop. 6's degree weight `c` is uniform in `r` as stated in (99).
3. **Order of work after T1:** T3 with the serial executor and Lemma 40 (Section 4), then T2 with the T1
   executor on the torus under `E ≤ L^{2-κ}`. Only then the polylog margins of condition (5).
4. **Not recommended:** QSVT, linear systems, growing-region rotations, classical labels for bursts,
   several tile sizes, temperature-dependent constants, in-place dataflow (gives only `R log log E`).

## 6. What is not checked
- **Checked late (01:05), so the constants in Section 2.2 are rough.** `E` sits at the input of the common
  amplitude `V`, and the transport goes through `R_z = V^{-1}G_z` (Eqs. (409), (419) to (421)). I used
  polynomial cones and log-norm cost `O(cone area)` on them (Section 17.2).
  - If the log-norm cost of `V` on a cone of radius `r` were larger than `O(r²)`, `K_r` grows
    accordingly.
  - The qualitative conclusion stays: a gain only for gates with `r ≪ √E`, none for the long gates.
  - An earlier draft of this file (before 01:06) wrongly allowed a constant noise level `t = 1`.
- O2 (i) assumes that the burst words with `n ≍ R` atoms and legs `≍ log log E` have total weight
  `≳ e^{-aE}` and are not cancelled. I took the weights from (106), (108) and (111). No cancellation
  mechanism is visible, but I did not prove a lower bound on the operator norm of their sum.
- The Hardy-space bound for strip-analytic kernels is standard but was not written out.
- Section 2.2 needs the cone radius `C₁ r` through *all* earlier gates of all stages. That holds by the
  geometric lengths and the bounded layers per stage, but must be checked against `MakingRoom`'s
  `LocalCost` when the frame and the noise of Lemma 25 are present together.
- Section 4: the coherent version of Lemma 40 on the span of the low-weight vectors is stated in the paper
  ("This also holds on their entire linear span"). I did not check it.
