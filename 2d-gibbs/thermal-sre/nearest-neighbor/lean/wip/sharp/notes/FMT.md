# FMT: the format of sparse expansions, and what each group has to deliver

STATUS 12:30. All files below COMPILE; no sorry anywhere in them.
  GibbsDepth/SparseExpansion.lean   format: `PathSum`, `PathSum.Small X T S Q loc`, `Expansion l o a T S g b ζ δ`, `Rec`, `readSite`, `digitBox`
  GibbsDepth/ExecStatement.lean     `ExecTheorem q` (statement only)
  GibbsDepth/SparseInputs.lean      `ThermalExpansions q r₀` (P1 target), `SeriesBlock T S ζ δ A`, `sparseWeak p c` (C1 target),
                                    `SeriesBlock.of_hasBlock`, `SeriesBlock.mul_inv`, `SeriesBlock.mono` (proved)
  GibbsDepth/SparseCalculus.lean    path sums: words, `Bounded`, convergence, truncation (`Bounded.norm_tsum_sub_le`), `tsum_append`,
                                    ordered products `chain_total`, alternating series with separators `alt_total`, `adj_total`,
                                    `conj_total`, `glue_only_total`, `append_total`, `total_reindex`, encodings `encode`, `total_encode`,
                                    `sum_only_encode` (all proved)
  GibbsDepth/SparseCircuits.lean    circuits: `PowBlock L k` (= HasBlock (L^k) (L^k) 1), `PathSum.Coefs` with `chain`, `alt`, `append`,
                                    `adj`, `glue_const`, `glue`; processors `Proc` with `check`, `star_flip`, `sub`, `cases`, `conj`,
                                    `mono_region` (proved)
  GibbsDepth/ProjectionExpansion.lean  `rowProj_eq_neumann` (exact formula), `norm_rowProj_sub_le` (errors) (proved)
Coming: box machinery (relocation of the site digits, adjoints), weak gates, thermal blocks, cone restriction, and
`fastPhases_of : ExecTheorem q → ThermalExpansions q r₀ → FastPhases q r₀ (sparseWeak p c)` (for all p, c > 0).

## 1. The format
```lean
structure PathSum (R V) (q) where  ini : R → ℂ ;  nxt : R → R → ℂ ;  fin : R → ℂ ;  op : R → Op V q
coef [r₁, …, rₙ] = ini r₁ * nxt r₁ r₂ * ⋯ * nxt rₙ₋₁ rₙ * fin rₙ        (coef [] = 1)
word l   = product of the X.op r, r ∈ l, IN THE LINEAR ORDER OF R (smallest record = leftmost factor)
part n   = ∑ v : Fin n → R, coef v • word v ;   sum ζ = ∑' n, ζ^(n+1) • part (n+1) ;   total ζ = 1 + sum ζ (all paths)
sepWord ep A P l = P E₀ P E₁ P ⋯ E_{A-1} P,  E_a = word of the records of epoch a
run ep A P ζ m   = ∑_{n ≤ m} ζ^n ∑_v coef v • sepWord ep A P v            (input of the executor, empty path included)
```
 F1 ONE RECORD = ONE OPERATION, any contraction with a small block near one site (e.g. a product of many main operators of one
    zone, or a scalar). No templates, no firing relation, no join. Repeated records in a path are allowed.
 F2 EVERY RECORD HAS THE SAME WEIGHT ζ ≤ E^(-C₃). All finer numbers go INTO THE OPERATION or into ini/nxt/fin (modulus ≤ 1).
 F3 TWO ORDERS. Path order: only for the coefficient. Operator order: lexicographic order of the digit strings.
 F4 Records are strings `Rec b q = Lex (Fin b → Fin q)`, b ≤ C₂ log E. The site is READ from the digits (places px, py; base q,
    most significant digit first): `readSite o px py`, box `digitBox q a o` of side q^a; coordinates mod L (box may be the torus).
 F5 `PathSum.Small X T S Q loc`: T bounds depths, S bounds blanks and radii. ini, nxt, fin: `HasBlock T S 1 (diagonal …)`; for every
    site x ONE processor `HasBlock T S 1 (choice A)`, A : Word (Fin b) q → Op (nbhd {x} S ∩ Q) q, with X.op w = embed _ (A w) for the
    records w at x. ini, nxt, fin are universal; site-dependent checks go into the processors.
 F6 Strings that are not records: some factor zero (often only X.op = 0). Abstract records: `PathSum.encode X φ` (φ : R ↪o Rec b q).

## 2. EXEC: `ExecTheorem q` (CUT, CLS, GEO)
PathSum with `Small T S` circuits, T, S ≤ E^κ₀, b ≤ C₂ log E, m ≤ E, ζ q^b ≤ E^(-4), side N = q^a with E^(9/10) ≤ N ≤ E², 2 N ≤ L,
first e digits = epoch, separators P = letterProj J w. Output: `RegionProgram L q (digitBox q a o) C (C N²/s²) s d (C N²)`,
s = ⌈E^(3/5)⌉, d = ⌈E^(1/4)⌉, and 1 ≤ α ≤ 1 + 1/E with ‖α • P.op - X.run …‖ ≤ e^(-a₁E).

## 3. Target for P1 (LEG, with SUZ): `ThermalExpansions q r₀` (GibbsDepth/SparseInputs.lean)
Hypotheses: A ≤ E, K₀(1+βJ)^3 ≤ log E, G.M = 10000, K₀(1+βJ) ≤ log G.s, q^a ≤ E², q^a ≤ q L; l = list without repetitions of labels
(j, Z), Z ∈ late j, E^γ ≤ r_j ≤ E, supports in digitBox q a o. Conclusion: `Expansion (l.map corr) o a T S g b ζ (e^(-a₁E))` with
T, S ≤ E^κ, b ≤ C₂ log E (C₂ independent of C₃), 0 ≤ ζ ≤ E^(-C₃). One PathSum for the whole list; first g digits = label, constant
along a path (`same`), increasing along l (`lab_mono`); `value`: (X.only lead (lab k)).sum ζ ≈ corr_k - 1; `rest`: other labels 0.
Only corr itself is needed: adjoints, products over blocks, sublists, the unitary frame are done by FMT.
Main operators: grouped by blocks of a level with side ≈ S^(1/2) (LEG, sharp/LEG.md). Scalars at table sites are allowed.

## 4. Target for C1 (CHG): `sparseWeak p c : WeakData q` (GibbsDepth/SparseInputs.lean)
For ONE weak gate g: `SeriesBlock (ℓ^p) (ℓ^p) (e^(-c ℓ log ℓ)) (e^(-E²)) (restrict g.supp (g.op - 1))`, where
  def SeriesBlock (T S : ℕ) (ζ δ : ℝ) (A) : Prop := ∃ y r, HasBlock T S ζ y ∧ HasBlock T S ζ r ∧ ‖(∑' n, y * r ^ n) - A‖ ≤ δ
Proved: `SeriesBlock.of_hasBlock` (exact block, r = 0), `SeriesBlock.mul_inv` (y (1 + r)⁻¹), `SeriesBlock.mono`.
CHG proves `∃ p c, 0 < c ∧ CircuitAmplitudes q r₀ (sparseWeak p c)`.

## 5. The projection (ProjectionExpansion.lean)
With l' = the list (conjugated by the frame), F = gprod l', P = letterProj J w, h = F†F - 1:
  rowProj (gateRow l' w) J = F (∑_j (-P h)^j) P F†       (`rowProj_eq_neumann`, exact, needs ‖h‖ < 1)
and with an approximation F' of F and the truncation at n terms, the error is ≤ 20 δ + 4 (1/2)^n (`norm_rowProj_sub_le`).
Three runs of EXEC: F' (no epochs), G = ∑_{j ≤ J} (-P h')^j P (epochs, `alt_total`), F'† (`adj_total`); GEO's `mul`, `affine`,
`phaseCircuits_of_programs` give PhaseCircuits.

## STATE AT THE PAUSE (FMT)

All nine of my files compile, with 0 sorry (`lake build GibbsDepth.PhaseSeries GibbsDepth.ExecStatement
GibbsDepth.SparseInputs` succeeds; the last check came after TOP's change of FastInputs). Two of them, ExecStatement and
SparseInputs, have interface changes that are not integrated yet.

| file | lines | state |
|---|---|---|
| GibbsDepth/SparseExpansion.lean | 155 | compiles, 0 sorry: `PathSum`, `Small`, `Expansion`, `digitBox`, `readSite`, `run` |
| GibbsDepth/SparseCalculus.lean | 1146 | compiles, 0 sorry: `chain_total`, `alt_total`, `conj_total`, `adj_total`, `glue_only_total`, `append_total`, `total_encode`, `total_scale`, `Bounded.norm_tsum_sub_le` |
| GibbsDepth/SparseInputs.lean | 103 | compiles, 0 sorry: `SeriesBlock`, `sparseWeak`, `ThermalExpansions` (CHANGED: new hypothesis `(G.s : ℝ) ≤ E ^ (κ / 8)`, LEG and TOP agree; integrate together with TOP's FastInputs/SmallInputs) |
| GibbsDepth/SparseCircuits.lean | 853 | compiles, 0 sorry: `PowBlock`, `Coefs`, `Proc`, `IsBox` with `relocate`, `glue`, `glue_const`, `chain`, `alt`, `adj`, `conj`, `scale`, `small` |
| GibbsDepth/ProjectionExpansion.lean | 297 | compiles, 0 sorry: `rowProj_eq_neumann`, `norm_rowProj_sub_le` |
| GibbsDepth/ExecStatement.lean | 60 | compiles, 0 sorry: `ExecTheorem` = TOP's slack form (κ₁, `P.Sparse ...` when J = ∅); CHANGED, now imports GibbsDepth.SparsePrograms (PAR's), not ParallelUpdate |
| GibbsDepth/PhasePrograms.lean | 566 | NEW, compiles, 0 sorry: lemma B `exists_phase_program` (ExecTheorem + IsBox path sum for F, with ‖F - gprod l‖ ≤ δ ⇒ RegionProgram P with ‖4 P.op - phase (rowProj (gateRow l w) J) z‖ ≤ 40 δ + 200 e^{-a₁E} + 8 (1/2)^{q^e}); also `IsBox.isBox_epochs`, `IsBox.tsum_epochs`, `IsBox.norm_run_epochs_sub_le`, `PathSum.total_two_chain`, `sum_only_epoch`, `letterProj_empty` |
| GibbsDepth/PhaseTools.lean | 353 | NEW, compiles, 0 sorry: `PathSum.padTo` + `total_padTo` + `IsBox.padTo` (zero digits in front), `norm_list_prod_sub_le`, `PathSum.chain_total_lab`, `PathSum.norm_chain_total_sub_le` (products over labels `lab : Fin n → Rec g q` approximate `∏ G k`), `Bounded.norm_total_le` |
| GibbsDepth/PhaseSeries.lean | 747 | NEW, compiles, 0 sorry: path sums for the weak gates (series y rⁿ). `Series.isBox_paths` (circuit format via cascades of cases, `PowBlock.cascade`), `Series.norm_chain_weakPaths_sub_le` (ordered product over the labels ≈ `gprod Bl`, error ≤ M^n · n (δ' + 2 ζ^(q^c+1))) |

None of the new files (PhasePrograms, PhaseTools, PhaseSeries) is imported by GibbsDepth.lean yet. They import, in this
order: PhasePrograms → ProjectionExpansion, ExecStatement; PhaseTools → PhasePrograms; PhaseSeries → PhaseTools.

### Open: `fastPhases_of : ExecTheorem q → ThermalExpansions q r₀ → FastPhases q r₀ (sparseWeak p c)`

Plan, unchanged. Lemma B is done, and the weak half of step 3 is done.
1. Cone restriction (next file, `PhaseProof.lean`). With U = gprod us.flatten, Z = nbhd J (kX), Z' = nbhd Z R
   (R from `totalDiamLE_of_preparationList` + `hbr.weak.totalDiamLE`, as in FastUpdates.exists_branchLayers), show
   `rowProj (gateRow (m.map conj) w) J = rowProj (gateRow ((m.filter (supp ⊆ Z')).map conj) w) J`. Write the rows as
   `ginv us * (gprod m * A_i * ginv m) * gprod us` (as in FastLocality.supportedOn_rowProj_conj), then apply
   `conj_eq_hit_reverse` and a new lemma `hit (l.filter (supp ⊆ Z')) Y = hit l Y` when `cone l Y ⊆ Z'` (induction on l).
2. Thermal part (`PhaseThermal.lean`). The thermal gates of m_f are `adj (blockGate ...)` (correctionList = stageList of
   `adjLayers (corrLayers j)`). Write them as `TL.map φ` with TL the list of (j, block), take the sublist TL₁ and
   L_corr = TL₁.reverse.flatMap (corrections of the block), so that gprod = (gprod (corrGates L_corr))ᴴ. Check the
   hypotheses of ThermalExpansions (nodup, late, lengths in [E^γ, E], supports in the inner box, the new G.s bound from
   FastPhases' `G.s ≤ E^(γ/16)` with γ₀ ≤ κ). Turn the Expansion into an IsBox in the outer box (digits [0,1] ++ inner
   digits, a = a' + 2): `IsBox.relocate` with a Fast.digitwise map. Then `IsBox.chain` +
   `PathSum.norm_chain_total_sub_le` (lab = Expansion.lab, value, rest; the DecidableEq instances may need `convert`),
   then `IsBox.adj` + `adj_total`.
3. Combine thermal (adj) and weak (`Series.weakPaths`, `isBox_paths` with y' = unit ζ y via `HasBlock.to_unit`) with
   `padTo` to a common length. Then `glue (two ·)` + `chain fst` (`total_two_chain`), `scale` to a common ζ, and
   `IsBox.conj` by U (HasDepth ℓ^p). Then `exists_phase_program` (κ₁ = 1/4), GEO's `phaseCircuits_of_programs`, and
   `PhaseCircuits.mono`.
4. Constants: Lx = ⌈E^ε⌉ with ε = κ₀ / (epochExp K_fin + 1), κ (ThermalExpansions) = ε, γ₀ ≤ ε / (2 max(p, p₀, 1)),
   the outer box side q^a ≤ L (choose C large; this makes siteOf injective), C N ≥ q^a, D from GEO's constant.
