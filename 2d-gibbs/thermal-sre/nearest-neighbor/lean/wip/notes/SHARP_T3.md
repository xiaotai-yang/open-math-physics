# Regime T3 (below the threshold) with the full precision condition — design, 23 Dec 01:30

Author: the helper of SHARP_ALT.md. Design on paper only; no Lean files.

Notation:
- `M := m(1+βJ)` (mesh), `Δ := 1+βJ`, `E := budget L ε = log(2L/ε)`, `R := E/log(2+E)`.
- `E# := ⌈exp(M^{a₀})⌉`. The torus has side `L`.
- Target: `BelowThreshold q r₀ m a₀` (Statement.lean): depth `≤ exp(C M^k)` and
  `ExactEnsemble D (e^{-2E}) (H.gibbs β)` whenever `log E < M^{a₀}` and `Precision p L ε`.

## 0. Summary

- **Case split (Section 1).** Four cases, all with checked inequalities:
  - 0: `E ≤ L^{c₀}`: `polylog_ensemble`, using `m(y) ≥ exp(c y³)` for the two-ring mesh.
  - I: very large torus, `L ≥ E#²`: higher accuracy `E#` and `AboveThreshold`.
  - II: small torus, `L ≤ M^{k₀}`: spectral decomposition and exact synthesis.
  - IV: main case. One global update per branch.

  Case III (low accuracy) cannot occur after case 0; it is kept as a fallback.
- **Main case IV (Section 2):**
  - start from an exact `CircuitSum` at the length `x = M^{k₂}`, with circuits of depth `d ≤ M^{k₃}`
    (STAGES.md, A4/A5, run up to `x`);
  - then ONE global update per branch with a **serial executor**;
  - **two compressed work boxes** via Lemma 41 (`short_preparation_workspace`, not Lemma 40 alone);
  - and `one_angle_circuit` with two word phases.
  - No collections, keys, batches, cuts or approximate blanks. All costs are `exp(O(M^{2k₃}))·poly(E, L)`.
- **Answer to item 2 (compression).**
  - `blank_sites` (Lemma 40) is NOT enough by itself. It needs low Hamming weight relative to `0`, and the
    old state `U_z|0⟩` is not of low weight.
  - **`short_preparation_workspace` (Lemma 41) is exactly what is needed**, and already on the span. It
    handles vectors `U O (gprod ls) φ` with `ls` = the gates of `U_z` (`D ≤ 2d`) and `O` in the span of
    operators on `≤ cN²` sites of the box and anything outside.
  - Its depth `C^{(1+D)²} + CN = exp(O(M^{2k₃})) + O(L)` is affordable in T3, but **not in T2** (Section 5).
- **Interface for P1 (Section 3): `SerialWordProgram`. Confirmed by P1** (answer of 01:24, now also in
  SHARP_P1.md §9, paragraph "T3"), with two conditions:
  - (i) only corrections with `r ≥ x ≥ C(r₀)(log E)⁶`. This holds here since `x = M^{k₂}`, `k₂ ≥ 6a₀ + 1`
    and `log E < M^{a₀}`;
  - (ii) in T3 the crude event count is not enough, because `Δ` can be about `log E/C₀`.
- **Decision on (ii): T3 needs P1's Fix 1** (the factorial count along the chain of events, decay
  `e^{-c r log r}`). Fix 2 does not work. Fix 2 shrinks the step by `2^{-C′Δ}`, which makes the frame cones
  `2^{C′Δ}` times wider. Then a word with `≍ E` atoms touches `≍ E (log E)^{12} 2^{2C′Δ}` sites.
  - In T3, `Δ` can be as large as `≍ (log m)^{1/3}`, from `m(y) ≥ exp(c y³)`. On small tori
    (`L ≈ M^{k₀}`, so `log log L ≈ log log m`) we have `Δ ≫ log log L`.
  - Then `2^{2C′Δ}` exceeds every fixed power `(log L)^p`, so the word no longer fits into the space
    `cN² ≈ cν² E (log L)^p` that Lemma 41 needs. With Fix 1 a word touches `≤ C E (log E)^{12}` sites, which fits for `p ≥ 13`
  because `log E ≤ 2 log L + 1`. **Fix 1 is therefore on the critical path of T3**; P1 rates it as its
  riskiest counting step.
- **STAGES.md: one mismatch, no mathematical error.**
  - `noisy_resolution` takes `BranchSum k₁ y η (V Vᴴ)`, which requires a maximally mixed spin in every ball
    of radius `y` (`R z` covering). A `CircuitSum` has pure inputs `|0⟩`.
  - The proof (MakingRoomAux.lean, lines 171-300) uses the covering hypothesis `hR` only to pass it to the
    conclusion (line 121 of the proof). So a variant `noisy_resolution'` with arbitrary `R` (also `∅`) and
    without the covering is a change of about 20 lines.
  - Also write a `CircuitSum → IsBranch` adapter: the `d` layers of 2-site gates form `IsBranch d 2 0`.
  - Everything else in STAGES.md checks out:
    - `E_t` is exactly depolarizing (Weyl twirl);
    - the errors `Y'` are adjacent to the noisy input after conjugation through `U_z` and the `M̂`;
    - the block accuracy `exp(-X^C)` beats `(C/δ)^{poly X}`;
    - A3 is correct because `U^H M_T U` only involves the gates of `U` in the backward cone, and all free
      sites are `|0⟩` while `S` runs.

## 1. The cases for `BelowThreshold` (item 4)

**Simplification found after P1's answer.** `polylog_ensemble` already covers `E ≤ L^{c₀}`, and then
case III below is empty. Case 0 is:
- **Case 0: `E ≤ L^{c₀}`** (`c₀` of `PolylogEnsembleTheorem`).
- `polylog_ensemble` gives depth `≤ exp(exp(C y³)) + C E^k` with `y = 1+βJ`.
- **Check:**
  - `E^k ≤ exp(k M^{a₀})`.
  - `exp(C y³) ≤ M^{C/c}`, because the two-ring mesh has `m(y) ≥ 1000·mainRadius ≥ firstCand
    ≥ exp(firstPrice) ≥ exp(c y² log s) ≥ exp(c C₀ y³)`.
  - So the depth is `≤ exp(C′ M^{k′})`.
- About 100 lines; one lemma `m(y) ≥ exp(c y³)` from TwoRingScales.
- **In the remaining cases `E > L^{c₀}`.** If `L > M^{k₀}`, then `E > M^{c₀ k₀} ≥ M^{k₁}` for
  `k₀ ≥ k₁/c₀`. So case III never occurs, and only cases I, II and IV remain. Case III is kept below as a
  fallback only.

Constants are chosen in this order:
1. `a₀` (given).
2. `p₀`, `C`, `c` of `EnsembleAtLength`, and `p₁`, `k'` of STAGES.
3. `k₂ ≥ max(p₀, 6a₀ + 1)` (length `x = M^{k₂}`). `6a₀ + 1` is for P1's condition
   `x ≥ C(log E)⁶`.
4. `k₃` (depth of the CircuitSum at `x`, from STAGES).
5. `k₁ ≥ 2k₂` (threshold between III and IV).
6. `k₀ ≥ max(k₃ + 1, k' k₂, k₁/c₀ + 1)` (smallest torus of case IV).
7. `p` in `Precision`: `p ≥ 20`, for the key `C E log E`, `len ≤ C E (log E)^{18}` fresh ancillas and
   `≤ C E (log E)^{12}` active sites, all `≤ c ν² E (log L)^p`.

Finally `M` is large; small `M` is absorbed into `C`.

**Case I: `L ≥ E#²`.**
- Put `ε# := 2L e^{-E#}`, so `budget L ε# = E#`.
- Checks:
  - `ε# ≤ ε`, since `E < E#`.
  - `ε# < 1/2`: from `ε < 1/2`, `E > log(4L)`, so `4L < e^E < e^{E#}`.
  - `Precision p L ε#`: `E# ≤ √L ≤ L²/(1+log(2+L))^p` for large `M`.
  - `log E# ≥ M^{a₀}`.
- So `AboveThreshold` gives depth `≤ C reach L ε# ≤ C E# ≤ exp(C M^{a₀})` and `ExactEnsemble D (e^{-2E#})`.
  Then `e^{-2E#} ≤ e^{-2E}` (monotonicity of `ExactEnsemble` in `δ`).
- About 150 lines.

**Case II: `L ≤ M^{k₀}`.**
- Spectral decomposition `ρ_β = Σ λ_i |v_i⟩⟨v_i|`, each `|v_i⟩ = U_i|0⟩` with `exact_synthesis` on the whole
  torus.
- Depth `⌈exp(C L²)⌉ ≤ exp(C M^{2k₀})`, vector error 0.
- Corollary1.lean already has the spectral part, so this is mostly an adapter. About 200 lines.

**Case III: `L > M^{k₀}`, `E < M^{k₁}`.**
- `EnsembleAtLength` at `x' := max(⌈M^{p₀}⌉, C'⌈R⌉) ≤ C' M^{k₁}`. This is allowed since `Cx' ≤ L` by
  `k₀ > k₁`.
- Exact ensemble: the branches are `T G_z P_z G_zᴴ Tᴴ`. Resolve the mixed spins of `P_z` into words,
  which gives exact pure branches `T G_z|w⟩` up to normalization.
- Circuit: keep only the `k` unitary layers of `G_z` (blocks of diameter `Cx'`) and synthesize each block
  exactly. Depth `k·exp(C(Cx')²) ≤ exp(C M^{2k₁})`.
- Error, dropping `T` and the weak gates: `≤ 2(exp(L² e^{-c x' log x'}) − 1)`. With `x' ≥ C'R`:
  `c x' log x' ≥ c C' R log R ≥ (cC'/2)E ≥ 2 log L + 5E` (`log L ≤ E`), so the error is `≤ e^{-3E}`.
- About 400 lines.

**Case IV: `M^{k₀} < L < E#²` and `E ≥ M^{k₁}`.** Section 2. Facts used there, all checked:
- `log L < 2M^{a₀}` and `log E < M^{a₀}`, so `poly(E, L) ≤ exp(O(M^{a₀}))`.
- `E ≥ M^{k₁} ≥ m` and `log m ≥ C₀Δ` (mesh of Theorem 2), so **`Δ ≤ log E / C₀`**. This is the hypothesis
  `log T ≥ c(1+βJ)` of Prop. 6 / P1; all polylog factors of P1 are in `log E`, not in `m`.
- `L > M^{k₀} ≥ x^{k'}`, so STAGES applies up to `x`.
- `E ≥ M^{k₁} ≥ x²`.

## 2. Case IV: one global update per branch

### 2.1 Start (exact)
- `V_x V_xᴴ = Σ_z c_z |U_z 0⟩⟨U_z 0|`. Each `U_z` is a nearest-neighbor circuit of depth `d ≤ M^{k₃}`
  (STAGES A4/A5 from `M^{p₀}` to `x`, `O(1)` stages, using `noisy_resolution'`).
- `V = J V_x`, where `J` = product of all corrections with lengths `r ∈ (x, r_max]`, `r_max log r_max ≤ C₀E`.
  Longer corrections are dropped with Eq. (29): `≤ exp(CL² e^{-cC₀E}) − 1 ≤ e^{-3E}`.
- So `e^{-βH} ∝ Σ_z c_z J U_z|0⟩⟨0|U_zᴴ Jᴴ`. The exact ensemble has branches `φ_z = J ψ_z/‖Jψ_z‖`, with
  `ψ_z = U_z|0⟩` and weights `c_z ‖Jψ_z‖²`.
- `‖J − 1‖ ≤ exp(C L² log E · e^{-c x log x}) − 1 ≤ E^{-100}`. Reason: `c x log x ≥ c M^{a₀+1} ≫ 2 log L +
  101 log E`, by `k₂ ≥ a₀ + 1` and `log L, log E ≤ 2M^{a₀}`.

### 2.2 What the update must do
- Take `A := J_trunc` from a `SerialWordProgram A sc` (Section 3) with `‖J − A‖ ≤ e^{-aE}` and
  `sc ≤ 1 + E^{-20}`.
- Prepare `Aψ_z/‖Aψ_z‖` exactly, up to a phase. Its distance to `φ_z` is `≤ 4‖(J − A)ψ_z‖ ≤ 4e^{-aE}`, so
  `a ≥ 3` suffices together with Section 2.1.
- In the coordinator's form: the new circuit is `Q' U_z` with `Q'` the update below. Equivalently
  `S := U_zᴴ Q' U_z` prepares `G|0⟩/‖G|0⟩‖` with `G = U_zᴴ A U_z`.
- I do NOT conjugate the letters into the input frame. A conjugated letter `U_zᴴ ℓ U_z` sits on a cone of
  radius `d = M^{k₃}`, which can exceed every polylog of `L` (`m ≫ log L` is allowed in T3). Then the
  active sites `E·d²` would break the space margin `L² ≥ E polylog`.

### 2.3 Two compressed boxes (Lemma 41)
- Boxes `B₁, B₂` of side `N = ⌊νL⌋` at distance `≥ L/4` from each other (`ν` small, fixed).
- For `i = 1, 2` apply `short_preparation_workspace` with:
  - `ls` = the gates of `U_z` (`TotalDiamLE … (2d)`);
  - `w = 0`;
  - box `B_i`.

  It gives a circuit `C_i` on `B_i` of depth `C^{(1+2d)²} + CN`, a set `Y_i ⊆ B_i` with `#Y_i ≥ κN²`, and
  (*) `C_i O ψ_z` is zero on `Y_i` for every `O` in the span of operators supported on `B_iᶜ ∪ T` with
  `T ⊆ B_i`, `#T ≤ cN²`.
- `C₁` and `C₂` commute (disjoint supports). Put `C := C₁C₂`.
- Applying (*) for `i = 1` with `O' := C₂O`, which acts outside `B₁` apart from `O`'s sites, and vice versa:
  `C O ψ_z` is zero on `Y := Y₁ ∪ Y₂`.
- Hypotheses, checked:
  - `C(1+2d) ≤ N`: from `νM^{k₀} ≥ C(1 + 2M^{k₃})`, by `k₀ > k₃` and `M` large.
  - Work fits. Needed:
    - key `nk ≤ C E log E`;
    - decoding scratch `O(log E)`;
    - one fresh ancilla per letter `h_Y/Δ` and per scalar factor: `≤ 2 len ≤ C E (log E)^{18}`
      (P1's numbers).

    Available `κN² ≥ κν²E(1+log(2+L))^p`, and `log E ≤ 2 log L + 1`. So `p ≥ 20` suffices. (Reusing one
    ancilla with the counter of Section 4 would allow a smaller `p`; not needed.)
  - Active sites: by P1 with Fix 1, a word touches `≤ C E (log E)^{12}` sites: `≤ C_a E` atoms, each
    with a frame cone of radius `≤ C(log E)⁶`, plus `F r₀` per event. So `≤ cN²` in each box by the same
    margin.
  - **The program inside the span.** While the key register sits in `Y_j`, the joint vector is
    `Σ_ω |ω⟩_{Y_j} ⊗ (C_j O_ω ψ_z)|_rest = O'ψ_z` with `O' := Σ_ω (|ω⟩⟨0|)_{Y_j} ⊗ C_j O_ω`. This is in the
    span required by (*) for the OTHER box `i ≠ j`, because `Y_j ∩ B_i = ∅`. The span in Lemma 41 is
    exactly what makes superpositions of keys legal.

### 2.4 The serial executor `W` (block of `A` in the compressed picture)
Registers, all inside `Y`: key (`nk` qubits), decode scratch, ancillas. Initially everything is in `C ψ_z`,
which is zero on `Y`.
1. `PREP` on the key register (in `Y₂`).
2. For `j = 0, …, len−1` (letter 0 first):
   1. Decode letter `j` (site `x`, type `τ`, table indices) into scratch next to the key, and compute the
      flag `f₂ := [x ∈ B₂⁺]`, where `B₂⁺` is the `r₀`-neighborhood of `B₂`.
   2. *Tour 1* (key in `Y₂`, `B₂` compressed):
      - apply `C₁†`;
      - send a **conveyor** with copies of `(x, τ, f₂)` along a Hamiltonian cycle of the torus, by swaps
        through the data;
      - at each site `y`, apply `libOp(y, τ)` (its dilation with a fresh ancilla) controlled on
        `(x = y) ∧ ¬f₂`;
      - bring the conveyor back (inverse swaps; this restores the positions of all data);
      - apply `C₁`.

      Validity: during the tour the data is `C₂(Oψ_z)` and `Y₂` holds the key. Letters with `¬f₂` do not
      touch `B₂`, so they commute with `C₂` (`B₂⁺` margin, letters of diameter `≤ r₀`).
   3. Move the key and the scratch from `Y₂` to `Y₁`. Both regions are blank at this moment by (*), so
      this is a fixed permutation.
   4. *Tour 2*: the same with `B₂` (apply `C₂†`, the conveyor applies letters with `f₂`, then `C₂`). Then
      move the key back to `Y₂`.
   5. Apply the scalar factor `c(ω, j)` as a controlled rotation on a fresh ancilla. Each possible table
      value is a fixed gate, and the circuit scans the table indices. Then undo the decoding of letter `j`.
3. Apply `c₀(ω)` the same way, then `PREP†`.

Identity, checked letter by letter:
- On the compressed data the selected part of step 2 for key `ω` is `C (scalar(ω) W_ω) C†`, because
  `C ℓ C† = ℓ` for letters outside the boxes and `= C_i ℓ C_i†` for letters in `B_i⁺`.
- With `P_Y` := projector onto "all of `Y` zero" (key back to `0`, all ancillas `0`):
  `P_Y W (Cψ_z) = C(Aψ_z)/sc` on `Y = 0`.
- This is the LCU identity `⟨0|PREP† SELECT PREP|0⟩ = Σ prob(ω)·selected(ω)` together with the dilations
  `⟨0|D_ℓ|0⟩ = libOp`.
- Any nonzero ancilla or key fails `P_Y`, so no counter is needed: fresh ancillas, all in `Y`.

Cost per letter, two tours: `2(C^{(1+2d)²} + CN) + O(L² · polylog E)` (conveyor) `+ poly(E)` (decoding).
Times `len ≤ E polylog E`, the total is `exp(O(M^{2k₃}))·poly(E, L)`.

### 2.5 The update and the phases
- Use `one_angle_circuit` (OneAngle.lean) on the whole torus with:
  - `W` from Section 2.4 (unitary);
  - `P := letterProj Y 0` (an `IsProj`);
  - input `Ψ := C U_z|0⟩`.
- It needs two phases:
  - (i) `R_P(z)` = phase on the word `0` of the sites `Y`, a product-word phase on `#Y ≤ L²` spins.
  - (ii) `R_{|Ψ⟩⟨Ψ|}(z) = (C U_z) R_{|0⟩⟨0|}(z) (C U_z)†`, a phase on the all-zero word of the torus,
    conjugated by a known circuit.

  Both are the word phases already used by `HasBlock.update`, with FreeDepth `≤ 2n² + 1` on `n` spins.
  Routing a free layer on the torus costs `O(L)` per layer, so each phase costs `O(L^5)`.
- Overlap: `c = ‖P W Ψ‖ = ‖Aψ_z‖/sc ≥ (1 − E^{-100} − e^{-aE})/(1 + E^{-20}) ≥ 1/2`. So
  `|z − 1| = 1/c ≤ 2` is admissible.
- Output: `(z−1) P W Ψ = ζ·C(Aψ_z)/‖Aψ_z‖`. Then apply `C†`. The new circuit is
  `C† · [W R_Ψ(z) W† R_P(z) W] · C U_z`.
- Total depth `≤ 3·cost(W) + phases + depth(C U_z) ≤ exp(C M^{k})` with `k := max(2k₃, a₀) + 1`.

## 3. Interface for the word expansion: `SerialWordProgram` (item 3)

Sent to P1 at 01:17; confirmed at 01:24 (letter 0 = rightmost, dilation `[[A, √(1−A²)], [√(1−A²), −A]]`,
Poisson counts with `prob(S) = e^{-P} Π q_i` and `sc = e^{P}`, non-canonical keys weight 0, key `O(E log E)`,
the kernel moments as the only two-index table, decoding by a serial key scan in `poly(E)`). Exact form:

```
structure SerialWordProgram (V) [Fintype V] (q : ℕ) (A : Op V q) (sc : ℝ) (nk len s₀ T : ℕ) where
  Key : Type; [fintype : Fintype Key]
  enc : Key ↪ (Fin nk → Bool)                       -- unused strings: weight 0
  prob : Key → ℝ;  prob_nonneg; prob_sum : Σ prob = 1
  prep : Op (Fin nk → qubit) with depth ≤ T and prep|0⟩ = Σ √(prob ω) |enc ω⟩
  site : Key → Fin len → V;   typ : Key → Fin len → LibIndex   -- padding: identity letter
  lib : V → LibIndex → Op V q, SupportedOn (ball (site) r₀), #supp ≤ s₀, ‖lib‖ ≤ 1,
        with an explicit unitary dilation on supp ⊕ one ancilla
  scal : Key → Fin (len+1) → ℂ,  ‖scal‖ ≤ 1, each from a finite table indexed by decodable data
  identity : A = sc • Σ ω, prob ω • (Π_j scal ω j) • (lib (site ω (len-1)) (typ …) * ⋯ * lib (site ω 0) …)
  decode : reversible classical circuit on enc ω, j and ≤ (log E)^k₂ scratch bits, time ≤ T,
           computing (site ω j, typ ω j, table index of scal ω j)
```

Bounds needed in T3:
- `nk, len ≤ E(log E)^{k₁}`;
- `s₀ = O(r₀²)`;
- `T ≤ poly(E)`;
- `sc ≤ 1 + E^{-20}`;
- `‖J − A‖ ≤ e^{-aE}` with `J` the product of the corrections of Section 2.1 on the whole torus. The
  corrections may wrap around: `R` can exceed `L`.

Real numbers only appear as fixed gates (one per table entry), so no digits are needed. T2 needs more
(Section 5).

## 4. Order of proof and Lean files (T3 only)

| File | Content | Lines |
|---|---|---|
| (prerequisite) `noisy_resolution'`, `CircuitSum → IsBranch` | Section 0 | 50 |
| (prerequisite) STAGES A1–A5 at T3 parameters (`L ≥ poly(x)`, not `L ≥ E`) | other helper | – |
| (prerequisite) P1: `SerialWordProgram` for `J_trunc` on the torus, **with Fix 1** | other helper | – |
| `Conveyor.lean` | addressed letter by a conveyor along a Hamiltonian cycle (swaps, controlled `lib`, return), exact; product-word phases with nearest-neighbor routing | 700 |
| `CompressedExecutor.lean` | two boxes, (*) on the span with the key register, tours, moves, the selected identity `P_Y W Cψ = C A ψ / sc` | 1200 |
| `GlobalUpdate.lean` | `one_angle_circuit` in this picture, overlap `c ≥ 1/2`, error to `φ_z`, depth | 600 |
| `BelowThresholdCases.lean` | cases 0, I, II (III only as a fallback) | 450 |
| `BelowThreshold.lean` | case IV assembly, constants, `BelowThreshold q r₀ m a₀` | 500 |

Total own work: about 3800 lines (range 3000–5000), plus the prerequisites. Then `depth_of_regimes`
needs `AboveThreshold` (T1 + T2) and `InitialEnsemble.exists_cubicMesh` (done).

**Risky steps:**
1. **R1 (highest): the bookkeeping of the joint vector** (data ⊗ key register inside `Y`) as one torus
   vector, and the use of (*) with superposed keys (Section 2.3, last item). The span form of Lemma 41
   makes it true. The risk is the formal plumbing: `Submodule.span`, `letterProj`, embedding of
   registers into sites.
2. **R2: the conveyor** (exact, reversible, through data sites). Elementary but long. An alternative that
   avoids it: an addressed swap network (`blank_sites`-style permutations).
3. **R3 (now the highest risk): the P1 delivery** with Fix 1 (factorial chain count), on the whole torus
   with wrap-around, and the scale bound `sc = e^{P} ≤ 1 + E^{-20}`. The sparse choice of nonempty
   positions gives `log L` per address; we need `log L ≪ c x log x`, which holds by `k₂ ≥ 6a₀ + 1`.
4. **R4: STAGES at small tori** (`L` only `≥ M^{k₀}`) and the mixed-spin mismatch of Section 0.
5. **R5: constants.** `k` depends on `a₀` through `k₂ ≥ a₀ + 1`. This is fine because `BelowThreshold` has
   `∃ C k p` after `a₀`.

## 5. T2 (above the threshold, `L < C*R`): what differs (item 5)

Target: depth `O(R)`, space `L² ≥ E polylog E`, `log E ≥ M^{a₀}`.

| Part | T3 | T2 |
|---|---|---|
| start | CircuitSum at `x = M^{k₂}`, depth `M^{k₃}` | CircuitSum at `ℓ₁ = polylog E`, depth `d = polylog E` (STAGES A4, `L ≥ √E` suffices) |
| compression | Lemma 41, cost `C^{(1+D)²}` | **too expensive** (`D = polylog E` gives `exp(polylog² E) ≫ R`). New lemma **"peeled workspace"** (proof below): undo the gates of `U_z` contained in the box (depth `d`). Exactly `|0⟩` on the box shrunk by `d`. Then apply `blank_sites` (Lemma 40) to the remaining Hamming weight `≤ (#active)(2d+1)²`. Needs `#active·(2d+1)² ≤ α'N²`, a polylog margin, so OK. Depth `d + CN`. About 500 lines. |
| executor | serial, `poly(E)·exp(poly m)` | **parallel** in depth `O(R)`: E polylog letters at `O(polylog E)·log E` letters per unit of depth. This is P2/P3 (Lemma 39 with cuts) plus the batches of Section 25.6 for polylog space. With power slack `E ≤ L^{2−κ}`: the T1 executor with tile = torus. |
| phases | free word phases, `O(L^5)` | word phase on `≤ L²` spins in depth `O(L)`: AND tree with blank ancillas in `Y`, exact multi-control as in Section 22. About 300 lines. |
| reference | `C U_z|0⟩`, exact | same, depth `d + CN = O(L)`, exact. **No Lemma 46, no Lemma 37/38, no amplification (Prop. 4):** the exact CircuitSum replaces Prop. 15 and the reference of Section 25.5. |

**Peeled workspace, proof (checked).**
- Setting: `U = U_d ⋯ U_1`, nearest-neighbor layers of disjoint 2-site gates; box `B`; `B_k` = `B` shrunk by
  `k`; `W_B` = the gates of `U` contained in `B`, in their order.
- Claim: `W_B† U|0⟩` is zero on `B_d`.
- Induction on `d`. Write `U = U_d U'` and `W_B = W_d W'`. Since the gates of one layer commute,
  `W_d† U_d = Ū_d` := the gates of `U_d` not contained in `B`. They act on `Bᶜ ∪ (B \ B₁)`. So
  `W_B† U|0⟩ = X · W'† U'|0⟩` with `X := W'† Ū_d W'`.
- `X` acts on `Bᶜ ∪ (B \ B_d)`: the light cone of `W'` (depth `d−1`, inside `B`) enlarges `B \ B₁` to
  `B \ B_d`.
- By induction `W'† U'|0⟩` is zero on `B_{d−1}`. Since `X` acts trivially on `B_d`, the result is zero on
  `B_{d−1} ∩ B_d = B_d`. The case `d = 1` is the statement about `Ū_1`.
- With operators `O`: `W_B† O U|0⟩ = (W_B† O W_B)(W_B† U|0⟩)`, and `W_B† O W_B` acts on `supp O` enlarged
  by `d`. So inside `B_d` the Hamming weight is `≤ #(supp O ∩ B)·(2d+1)²`, which is the hypothesis of
  `blank_sites` on the box `B_d`.
- In T3, `d = poly(m)` can be `≫ polylog L`, so T3 keeps Lemma 41.

**Also for T2:** P1's crude count suffices there (`ln ln E ≥ a₀ ln m ≫ Δ`), so T2 does not need Fix 1.

Honest estimate of the additional work for T2 beyond T3 and T1:
- **with power slack (`E ≤ L^{2−κ}`):** about 1000 lines (peeling 500, O(L) phase 300, adapters 200),
  given the T1 executor;
- **with the full precision condition:** the batches and the dyadic allocation of Section 25.6 and the two
  kinds of numerical data, 3000–5000 lines more. Steps of the same difficulty as P3, with less slack.

So T3 is the cheapest regime: it needs no parallel executor at all. T2 inherits the hardest part of T1.

## 6. What is not checked
- The peeling statement for T2 is proved in Section 5 (induction on layers, shrink `d`); not yet formalized.
- The conveyor's cost `O(L² polylog)` per tour assumes swap-based transport through data sites with the
  data restored afterwards. This is standard, but not yet in the project.
- STAGES at T3 parameters (small tori `L ≥ M^{k₀}`): I only checked the hypothesis `n^{k'} ≤ L` of A4.
- P1 confirmed the interface (01:24), with the conditions in Section 0. Fix 1 is still a paper argument on
  P1's side.

## 7. Power slack (decision of 23 Dec, 01:40): what changes

The precision condition is now `E ≤ L^{2−κ}` for fixed `κ > 0`. Constants may depend on `κ`. The exact
polylogarithm comes later, if at all. Fix 1 is dropped.

**Start (corrected 01:45, STAGES withdrawn).** Use the exact `BranchSum` at length `x = m'^{k₂}` from
`amplitudesAtLength_of_steps`. Per branch z, `IsBranch.exists_weak_mul_unitary` gives
`G = gprod ws · gprod us`:
- `us`: the frame `U`, at most 103 unitary layers of diameter `r = Cx`;
- `ws`: weak gates of size `≤ η = e^{−cx log x}`, diameter `≤ r + 2kr`, at most `(2kr+1)²` per site and layer.

The mixed input spins are expanded into words `w'`. The target vector is `normalize(T · gprod ws · U|w'⟩)`, and
in the input frame `A := U† T gprod(ws) U` acts on `|w'⟩`:
- the letters of `T` (from P1) and the weak letters `B_n/‖B_n‖` are conjugated by `U` (cones of radius `kr`);
- `Σ‖B_n‖ ≤ k L²(2kr+1)² η` is tiny, since `log L < m'^{a₀}/(2−κ) ≪ x log x`;
- weak letters are truncated at `j₀ ≈ 3E/(cx log x)` per word.

Checked claims:
- `x ≤ L^{k₂/k₀}` in case IV (`L ≥ M^{k₀}`).
- Active sites per word `≤ E x^{4κ'} polylog E · (Cx)² ≤ L^{2−κ/2}` once `k₀ ≥ 2(4κ'+3)k₂/κ`. Frame letters do count;
  P1's concern applies only to the exact polylog condition.
- `blank_sites` (Lemma 40, depth `CN`) on two boxes of side `N = ⌊L/4⌋` at distance `> N` replaces Lemma 41. Its
  hypothesis is weight `≤ αN²` in the box, and every intermediate data word has weight `≤ len·s₀ ≤ L^{2−κ/2}`.
- Free circuits: time is any polynomial, so there is no conveyor. The end factor is `4(2L)+2` per layer
  (`FreeDepthOn.depthOn_box` on the whole torus).
- Addressed letters: `controlled (code_j(reg) = c) (lett c)` for all codes `c`. Each is a unitary on
  `O(log L) + s₀` spins, synthesized exactly with `synthDepth`, which is polynomial in `L` times `e^{O(s₀)}`.

**Unitary letters only.**
- A Hermitian contraction is `h = (u + u†)/2` with `u = h + i√(1−h²)`.
- A scalar of modulus `≤ 1` is the average of two phases.
- A general contraction is split into Hermitian and anti-Hermitian parts, at most a factor 2 on the scale.
- Each costs extra uniform key bits. No dilation ancillas remain, and the register is constant during execution.

**Executor.** For a fixed register word `ρ`, the state is `place_r(ρ)(C₁C₂ψ)`.
- Slot `j` has two tours: (registers in `Y₂`; `C₁ G C₁†`; move to `Y₁`; `C₂ G C₂†`; move back). The move is a site
  involution.
- The LCU identity is `P W C e₀ = C (Σ_ρ |amp ρ|² W_ρ) e₀` with `W = prep† Exec prep`.
- The update is `one_angle_circuit` with `ψ = e₀` and `W' = W C`. The phases are helper-free and exact, built
  recursively with `freeDepthOn_ctl_special` (depth `O(n³)`). The output `C†Q e₀` is `θ·normalize(A e₀)`.

**T2 with power slack.** The same picture applies: the input frame with exact cones and Hamming weight. The
compression is `blank_sites`; no peeling is needed if letters are conjugated into the input frame of the
CircuitSum/BranchSum start. The serial executor is replaced by the T1 parallel executor.

## 8. Status at the pause (23 Dec, about 02:10)

Lean files are in `/tmp/claude-0/s/988028553496/scratchpad/t3/GibbsDepth/`, not in the project. To build one:
`t3/run.sh Name`. It uses a private LEAN_PATH with links to the project oleans and writes the olean into `t3/`.

**Compiles, with no sorry and no warnings (axioms not yet printed): `BelowThreshold.lean`** (imports
`PolylogTheorem`).
- Definitions: `SlackPrecision κ L ε` (`budget L ε ≤ L^(2-κ)`), `SlackAbove q r₀ m a₀`, `SlackBelow q r₀ m a₀`,
  `MainCaseT3 q r₀ m a₀`. In `MainCaseT3`, `∀ κ c₀ > 0, ∃ k₀ C k`, with the conditions `M^k₀ ≤ L`,
  `L^c₀ < E` and `L^(2-κ) < exp(M^a₀)`.
- `slackBelow_of_main (ha₀ : 0 < a₀) (hm : ∃ c > 0, ∀ b ≥ 1, exp(c b³) ≤ m b) (above : SlackAbove …)
  (main : MainCaseT3 …) : SlackBelow q r₀ m a₀`. The four cases are polylog_ensemble, exactEnsemble_whole,
  Above at the budget `exp(M^a₀)`, and main.
- Helpers in namespace `BelowThreshold`: `ensemble_mono_error`, `budget_of_exp`, `eps_eq`, `reach_le_budget`,
  `le_exp_abs_log`, `add_mul_le`.

**Not started:**
- `SlackReduction.lean`. Planned contents:
  - `SlackDepthTheorem`;
  - `cubicThreshold C y = exp(C y³)` and `cubicMesh_cubicThreshold`;
  - `slack_depth_of_regimes`, a copy of `depth_of_regimes`;
  - `slackDepth_of_above_main`, which combines the above with `slackBelow_of_main`.
- `SerialProgram.lean`, `CompressedExecutor.lean`.

**Executor design (for the resumption):**
- Only unitary letters. Register words `ρ` are placed by shifting the letters at `e_r(Reg) ⊆ Y_r`. Each slot has
  two tours.
- The target is the hypothesis `h` of `CircuitState.update` in `KnownWord.lean` (agent a4b2579bf91f4b1ec, in the
  working tree, not yet committed): `letterProj Y c *ᵥ (W *ᵥ (C *ᵥ ψ)) = (α:ℂ)⁻¹ • (C *ᵥ φ)`, with
  `C = C₁C₂(U X)†`, `ψ = U X e₀`, `α = sc`.
- So the angle and both phases are already done there. CompressedExecutor needs only `C`, `W`, `Y`, this identity,
  and `HasDepth` bounds. Free circuits are embedded with the factor `8L+2`.
- Branch assembly is open: the frame from `IsBranch.exists_weak_mul_unitary`, mixed inputs as words, weak gates
  as rare letters, and truncation error into `ExactEnsemble`.

**Messages sent:**
- To the P1 author: no space conflict with power slack, since frame letters count and the active sites are
  `≤ L^{2−κ/2}`. Decoding belongs in PREP. Letters are unitary.
- To the coordinator: the BranchSum start is checked.
