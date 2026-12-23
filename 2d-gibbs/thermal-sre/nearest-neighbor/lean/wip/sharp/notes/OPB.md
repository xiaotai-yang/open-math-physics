# OPB: Part A of LEG — GibbsDepth/OperatorBlocks.lean (products of local operators by cones and blocks)
# and GW2 (generic) — GibbsDepth/WordPaths.lean (path sums of configurations)

## STATE AT THE PAUSE (23 Dec, about 13:45)

FILES I OWN (project dir GibbsDepth/)
* OperatorBlocks.lean  636 lines, builds, 0 sorry, 44 theorems, axioms checked. DONE (Part A).
* WordPaths.lean       340 lines, builds, 0 sorry, 20 theorems, axioms checked. DONE (GW2, generic part).
* GateSums.lean        693 lines, builds, 0 sorry. Imports StepWords. Generic tools for GW1, DONE as far as I know they are needed.
  40 lines are longer than 110 characters (not wrapped yet). #print axioms over all its theorems (and WordPaths.word_eq_of_perm):
    24 [propext, Classical.choice, Quot.sound]
    4 [propext, Quot.sound]
    3 [propext]
    1 does not depend on any axioms
  Main theorems: hasSum_prod_ofFn(_reverse), prod_ofFn_sub, map_prod_sub, sum_markWord, summable_mark, hasSum_mark, tsum_mark_eq,
  hasSum_marked_slots, hasSum_slots (THE expansion), hasSum_option, hasSum_neumann, interaction_prod(_reverse), interaction_sub,
  words_mul_inverse (word sums of a propagator and of its inverse are inverse to each other).
I have NOT edited GateWords.lean (LEG): its `Scales.corr_sub_one_hasSum` still has its sorry.

WORK IN PROGRESS (not in the project, not importable): scratchpad/opb/corr/  -> future GibbsDepth/GateCorrSum.lean
  build.sh <bodies> pastes the GW1 definitions of GateWords.lean (without LEG's layer 2) in front of the bodies and compiles.
* body1.lean compiles: corr_op_gateSteps, stepFam, terms_stepFam, terms_binFam, binProp, binPropInv, prop_stepGen_bins, propInv_stepGen_bins,
  notMem_after, ne_of_mem_gateSteps.
* body2.lean compiles: stepGate_*_eq, prod_binSteps(_reverse), corr_sub_one_eq_bins
  (corr - 1 = prod of binPropInv, reversed, times (prod of new binProp - prod of old binProp)).
* body3.lean compiles EXCEPT the last lemma: simplexWeight_append_le, abs_coef_append_cons_le, binFam_agree, binMain_eq, binLetter_eq (locality),
  near_radius_le, summable_letters, summable_wordNorms, abs_farCoef_le, abs_nearInvCoef_le, binProp_eq_letterSum are fine;
  `letterSum_eq` (letterSum = nearProp + farSum) FAILS with a timeout at `exact h4.tsum_eq`: the tsum of the statement and the one of the
  lemma use two different, definitionally equal topologies on Op.
* body4 (assembly) is NOT written.

OPEN 1: GW1 = Scales.corr_sub_one_hasSum (statement of GateWords.lean, LEG.md §9). Checked on paper: true as stated, no hypothesis missing.
  (hfar, hnear are bounds of tsums and do not give summability; that comes from hτ through summable_wordNorms.) Next steps:
  1. letterSum_eq: avoid the instance mismatch (e.g. HasSum.unique with the sum written out, or `change`).
  2. nearProp * nearPropInv = 1 and the reverse: GateSums.words_mul_inverse with the letters `if IsFar x then 0 else binLetter false t x`.
  3. F new t := farSum new t * nearPropInv t, sum over FWord of pairCoef p • pairOp, sum of norms <= 1/8 * 2; binProp = (1 + F) * binU (binMain_eq),
     binU * binUinv = 1 (truncProp_mul_truncInv, mul_neg_geom_series), binPropInv = binUinv * sum (-F)^m (hasSum_neumann, propInv_mul_prop).
  4. interaction_sub, then hasSum_slots with C k = conjAt k; marked slot from hasSum_mark with the majorant |coef| (farCoef itself is not
     submultiplicative) times the near inverse word; match with gateCoef / gateWord; also summable_gate.
  5. LONG version agreed with LEG: Scales.markLong (decidable: the marked letter is Sum.inl (i,p,l,ks) with
     d < (k+1) F r0 + (2F+1) r0 legRes) and corr_sub_one_hasSum_long. Not started in Lean; hasSum_mark already has the predicate `long`.
OPEN 2: R3 = strip counts for LEG (card_late_near_le, card_blocks_near_le, version for binSteps; planned file GibbsDepth/StripCounts.lean).
  NOT STARTED, the statements are not checked. Starting points in Restoration.lean: anchor_mem_strip, card_strip_le, side_lt_of_cross, card_pre_le.

## WordPaths.lean (GW2 generic, requested by LEG 12:35): DONE, 340 lines, no sorry, no warnings, 20 theorems, axioms OK.
Namespace GibbsDepth.WordPaths, imports SparseCalculus. A sum over configurations ∑' x, c x • w x is a path sum when
  hword : ∀ x, P.word (recs x) = w x,   hcoef : ∀ x, (ζ : ℂ) ^ (recs x).length * P.coef (recs x) = c x,
  hinj : ∀ x y, recs x = recs y → c x • w x ≠ 0 → x = y,   hsurj : ∀ l, P.coef l ≠ 0 → P.word l ≠ 0 → ∃ x, recs x = l,
  hs : Summable fun x => ‖c x‖ * ‖w x‖     (no Bounded, no ζ q^b < 1).
Results: hasSum_term_of_configs, total_eq_tsum_of_configs, summable_norm_term_of_configs, sum_eq_tsum_of_configs,
sum_eq_zero_of_configs, sum_only_eq_tsum_of_configs, sum_only_eq_zero_of_configs, norm_tsum_subtype_sub_le,
norm_sum_only_sub_le_of_configs (dropped configurations cost ∑' x : {x // ¬ keep x}, ‖c x‖ * ‖w x‖),
sum_only_encode_eq_tsum_of_configs / _eq_zero_ / norm_sum_only_encode_sub_le_of_configs (abstract records encoded by
φ : R ↪o Rec b q, labels gid on strings, hypotheses on the abstract records), word_eq_of_perm.
(The gate-specific records went to REC.)

STATUS: DONE. 636 lines, no sorry, no warnings, lines ≤ 110. 44 theorems, axioms only propext/Classical.choice/Quot.sound.
Namespace `GibbsDepth.OperatorBlocks`. Imports `GibbsDepth.ThermalList`. Not yet imported by GibbsDepth.lean (coordinator).

## Check of the statements of LEG.md §5 Part A
All statements are TRUE as written, and are proved with exactly the signatures of the brief:
* 256 = (i + 4 - lo) * 64 with lo = i (`Scales.height_lt_256`); needs i ≤ G.p (otherwise `height` is the constant 0) and
  i ≤ j + 1 (so that every term of `late j` has stage ≥ j + 1 ≥ i = lo).
* 768 * side i = 256 heights × zone diameter 3 side i (`Restoration.cone_subset`, `zone_diamLE`); the radius does not depend
  on the size of Z.
* Edge cases: l = [], Z = ∅, i = j + 1, i = G.p all fine; `pairwise_disjoint_blocksAt` needs no support hypothesis.
ADDITION (not a correction): with the BINS of §3' a step is a pair (Z, β), and lists of bin steps are not sublists of `late j`.
The `…_of_sorted` versions take ANY positions ι with labels π : ι → Finset (Site L):
  hmem : ∀ x ∈ l, π x ∈ G.order ∧ i ≤ G.lev (π x),   hsort : l.Pairwise fun x y => G.code (π x) ≤ G.code (π y);
`sorted_flatMap_late` gives both for l.flatMap g (l a sublist of late j, π x = Y for x ∈ g Y), `sorted_of_sublist` for sublists.

## Statements (final names)
Monoid: `prod_eq_filter_mul_filter`, `prod_eq_map_blocks`, `prod_levelLayers`, `prod_filter_split`
  (((l₁ ++ y :: l₂).filter p).map f).prod = ((l₁.filter p).map f).prod * f y * ((l₂.filter p).map f).prod  (p y),
  `prod_filter_update_split` (the same with Function.update f y X, y ∉ l₁, y ∉ l₂).
Abstract blocks (any monoid, commutation hypothesis hc): `pairwise_disjoint_blocksAt`, `prod_perm_blocksAt_of_commute`,
  `prod_blockLayers_of_commute`, `prod_reverse_blockLayers_of_commute`, `commute_blocks`.
Cones (Op V q): `prod_eq_unreached_mul_reached`, `prod_eq_reachedRev_mul_unreachedRev`, `mul_prod_eq`, `prod_mul_eq`,
  `supportedOn_mul_reached`, `supportedOn_reachedRev_mul` (as in LEG.md), and for the USE:
  `mul_prod_split_eq` : (l₁.map f).prod * X * (l₂.map f).prod
        = ((l₁ ++ unreached S D l₂ Z).map f).prod * (X * ((reached S D l₂ Z).map f).prod)        (hf on l₂ only)
  `prod_reverse_mul_eq` : (l.reverse.map f).prod * X = ((reached S D l Z).reverse.map f).prod * X * ((unreached S D l Z).reverse.map f).prod
  `prod_reverse_split_eq` : (l₂.reverse.map f).prod * X * (l₁.reverse.map f).prod
        = ((reached S D l₂ Z).reverse.map f).prod * X * ((l₁ ++ unreached S D l₂ Z).reverse.map f).prod
  `supportedOn_reached_reverse_mul`, `append_unreached_sublist` : (l₁ ++ unreached S D l₂ Z).Sublist (l₁ ++ l₂).
Blocks (Op V q): `prod_blockLayers` (as in LEG.md), `prod_reverse_blockLayers`
  (l.reverse.map f).prod = ((range N).reverse.map fun a => ((blocksAt l β φ a).map fun b =>
        ((l.filter fun i => decide (β i = b)).reverse.map f).prod).prod).prod,
  `prod_perm_blocksAt` (blocks of one height in any order bs ~ blocksAt, any block operators P b on W b),
  `supportedOn_block` (the product of block b lies on W b).
Late (G explicit): `prod_late_blocks`, `prod_reverse_late_blocks`, `reached_subset`, `reachedRev_subset` (as in LEG.md),
  `supportedOn_mul_reached_late` : SupportedOn (thicken Z (768 * G.side i)) (X * ((reached …).map f).prod),
  `supportedOn_reachedRev_mul_late`, `supportedOn_reached_reverse_mul_late`, `sorted_of_sublist_late`,
  and `pairwise_height_of_sorted`, `prod_blocks_of_sorted`, `prod_reverse_blocks_of_sorted`, `reached_subset_of_sorted`,
  `reachedRev_subset_of_sorted`, `supportedOn_mul_reached_of_sorted`, `supportedOn_reachedRev_mul_of_sorted`,
  `supportedOn_reached_reverse_mul_of_sorted`, `sorted_of_sublist`, `sorted_flatMap_late`.
Tested in scratch (opb/use.lean, opb/bins.lean): rare word moved behind the suffix → blocks of l₁ ++ unreached (256 heights)
times a local operator on thicken Z (768 l_i); the mirror for products of inverses; the binned positions (Y, β).
Several rare words leaving their zones: apply `mul_prod_split_eq` from the RIGHTMOST one on (then hf holds on the suffix).
