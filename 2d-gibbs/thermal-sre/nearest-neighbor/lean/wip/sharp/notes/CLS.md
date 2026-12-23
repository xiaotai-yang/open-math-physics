# CLS: classical computation in free circuits (step E2) — FINISHED; region data (E4/E5, with CUT) — IN PROGRESS

All files are proved (no sorry; axioms propext, Classical.choice, Quot.sound), 23 Dec, final version.
Import chain: ClassicalCircuits → ClassicalFast → ClassicalDigits → SortingNetwork → ClassicalScans → ClassicalTables → ClassicalJoin, ClassicalGroups;
ClassicalBlocks (BlockRegisters + ClassicalDigits). Names did not change since the first version (only the place of some lemmas).
If you `open ExactCodes`, write `GibbsDepth.Code` for my codes (COD has `ExactCodes.Code`).

## 1. Notions (ClassicalCircuits.lean, ClassicalFast.lean)
* `Code q α`: finite set `Idx : Type` of places and an injective `enc : α → Word Idx q`. Codes: `Code.word q A` (words as they are), `a.prod b`, `a.pi I` (arrays `I → α`,
  places `I × a.Idx`), `Code.bool` (one letter 0/1), `a.option` (flag + element, `none` = all letters 0), `Code.num q m` (`Fin (q^m)`, least significant letter first),
  `Code.fin n` (`Fin n`), `Code.finite S`, `a.ofInj g hg`. An array of n records of b digits: `(Code.word q (Fin b)).pi (Fin n)`, places `Fin n × Fin b` by rfl.
  `a.size` = number of places. `q ≥ 2` enters as `[Fact (2 ≤ q)]`: `haveI : Fact (2 ≤ q) := ⟨hq⟩`.
* `Computes d w a b f`: permutation circuit (free, depth ≤ d) on `a.Idx ⊕ (b.Idx ⊕ Fin w)`, |x>|y>|0> ↦ |x>|y + f x>|0> for all x : α and all words y.
  `Computes.comp`, `.pair`, `.par` (same depth), `.runs`. For the user: `Computes.place` (any places of a larger set of spins), `Computes.exists_circuit`, `.hasBlock`, `.approxOn` (word codes).
* `Runs d w a b f`: result on blanks, garbage may remain, costs add. `Runs.computes : Runs d w → Computes (2d+1) w`. `Runs.exists_in_place` (input replaced by the result, history on the blanks).
  `Runs.synth` (few letters), `Runs.read` (fan-out, depth log + 1), `Runs.digitwise`, `Runs.ite`, `Runs.loop`, `Runs.trajectory`.
* `Fast L N k a b f := Runs (L^k) (N * L^k) a b f`. `LogScale q L` : synthDepth q 16 ≤ L; `Records L N` : 1 ≤ N ≤ 2^L. Both are instances for `L = logSize q N b` (= const(q) * (log N + b + 1)),
  and `Records L 1` is an instance. Functions of ONE record are `Fast L 1 k`, functions of arrays are `Fast L N k`, N ≥ number of all records in the statement.
  `Fast.computes : Fast L N k → Computes (L^(k+1)) (N * L^k)`, `Fast.of_runs`, `Fast.mono_scale` (larger L).
* Rules: `comp`, `pair`, `bind` (exponent max + 1), `map` (one function per record; state the function on records first as a `have`), `map_comp`, `zip`, `arr_fst`, `arr_snd`, `select`, `shared`,
  `union`, `layer`, `read` (every output letter is an input letter, repetitions allowed), `wire_in`, `wire_out` (the same, injective, free of cost), `digitwise` (≤ 15 input letters per output letter),
  `small` (any function on ≤ 16 letters), `ite`, `bool₂`, `not`, `const`, `const_array`, `loop`, `trajectory`, `is_some`, `mk_some`, `of_some`, `map_mk`, `congr`, `mono_exp`.
  Exponents are found by unification; close with `.mono_exp (by omega)` (omega knows max).

## 2. Digits (ClassicalDigits.lean), numbers with bounds (ClassicalTables.lean)
`Runs.automaton` (explicit: depth 1 + synthDepth q 1 + m * synthDepth q (letters read + 2 * letters of a state)), `Fast.automaton`; `eq_test`, `le_num`, `lt_num`, `add_num`, `sub_num` (mod q^m),
`add_const_num` (increment), `le_const_num`, `succ_num`, `le_fin`; words with the most significant letter first: `lexNum q m : Word (Fin m) q ≃ Fin (q^m)`, `lexNum_val`, `lexNum_lt_iff`,
`lexNum_le_iff`, `Fast.le_word`, `lt_word`, `succ_word`; keys: `le_pair`, `le_pair_key`, `le_key`, `on_pair`, `lt_of_le`, `swap`.
Natural numbers in `Code.fin`: `Fast.add_nat`, `sub_nat` (truncated), `lt_nat`, `le_nat`, `clamp`, `fin_cast` (same number, other bound).

## 3. Arrays
* SortingNetwork: `Fast.sort` (stable: `x ∘ Tuple.sort fun i => key (x i)`, any n), `Fast.sort_in_place`; explicit costs `SortNet.net_runs_explicit`: depth (m+1)² (d + m + 2t + 2 + synthDepth q 4),
  blanks (m+1)² 2^m (w + 6 size) for 2^m records, comparison `Runs d w`, 3 size ≤ 2^t; `SortNet.net_perm`, `net_monotone`, `net_eq_sort`.
* ClassicalScans: `Fast.scan` (`Fin.partialProd x i.succ`), `Fast.prod` (`(List.ofFn x).prod`), `scan_sum` (∑ j ∈ Iic i, x j), `scan_count`, `via_sort` (apply F to the sorted array, send the results
  back), `rank_lt`, `rank_le` (number of table entries with key < r, ≤ r, for many r), `Fast.access` (`p.1 (p.2 j)`).
* ClassicalTables: `entries key x κ : List α := (List.ofFn x).filter (key · = κ)`. Hypothesis `hn : n + Fintype.card J ≤ N` (table + requests), no order on κ:
  `Fast.count`, `Fast.nth` (requests (κ, t) with t : Fin m, m ≤ 2^L; answer `(entries key x κ)[t]?`), `Fast.lookup` (`.head?`), `Fast.rom T` (constant table), `Fast.compact`
  (`(List.ofFn x).reduceOption[i]?`), `Fast.card_filter` (#{i | p i (x i)}), `Fast.find` (first i with p i (x i), `List.find?`).
* ClassicalGroups: `Fast.group_scan` (ordered product over the records with the same key up to record i, any order of the array), `Fast.group_index`, `Fast.group_size`.
* ClassicalJoin: `Fast.expand`: list `matchList rk key r x` of all pairs (request, entry with the requested key), padded with blanks to length m, and the flag length ≤ m. Void requests/entries: key `none`.

## 4. Classical circuits inside blocks (ClassicalBlocks.lean)
`HasBlock.computed` (a part of the register of a family `choice A` is computed from the rest), `HasBlock.pullback` (any codes: from `Runs d w a b f` and `HasBlock _ _ α (choice G)` a total F with
F (a.enc v) = b.enc (f v) and `HasBlock _ _ α (choice fun x => G (F x))`), `HasBlock.choice_ite`, `HasBlock.diagonal_ite`, `Runs.hasBlock_indicator`, `Runs.exists_total`.

## 5. Example (compiles): scratchpad/sharp/cls/Demo.lean
The t-th operation of every cell, `Computes (L^131) w` with w ≤ (n + #cells) L^130, L = logSize q (n + #cells) b: records = strings of b digits, cell = first g digits, order = lexicographic.
It is `Fast.nth` after `Fast.sort`, because `entries` keeps the order of the array.

## 6. Region data (task 2, with CUT) — PARTLY PROVED, files in the project (not imported by GibbsDepth.lean)
Files: GibbsDepth/ClassicalArith.lean (381 lines, 0 sorry), GibbsDepth/RegionClassical.lean (5 sorry), GibbsDepth/RegionNumbers.lean (6 sorry).
Axioms of all proved theorems: propext, Classical.choice, Quot.sound. Against GEO's ExecCells of 12:34 (costBase; chunk/cutExp changes do not touch my statements).
* ClassicalArith (proved): `Fast.absorb`, `Fast.sum_all`, `Fast.digit_sum`, `Fast.mul_const` (x*c mod q^W), `Fast.divMod_const`, `Fast.div_const`, `Fast.mod_const`
  (any constant D > 0, `Fast L 1 30` on `Code.num q m`, m ≤ L), `Fast.option_getD/elim/bind/map/join`, `ListSort.eq_of_pairwise_of_filter`, `ListSort.reduceOption_filter`, `ListSort.getElem?_reduceOption`.
* RegionClassical, PROVED: `numOf`, `numCode`, `cellAt` + `cellIdx_lowEnd/eq_cellAt/highEnd` (cells in small numbers), `pos_eq`, `lowCell`, `highCell`, `corner`, `mem_touched_iff`, `corner_inj`,
  `crosses_iff`, `cellNum`/`val_cellNum`/`fast_cellNum`, `fast_coord`, `geoNum`/`fast_geo`/`geoNum_val` (cells of the window ends and home cell of a slot for a translate REGISTER τ),
  `slotOpt`/`reduceOption_slotOpt`/`card_usedSlots`/`nUsed_eq_card`/`fast_slotOpt`, `crossOpt`/`fast_crossOpt`, `trNum`/`trNum_slotOpt`/`fast_trNum`, `usesFirst_iff`/`fast_flagTest`,
  and the main statements `fast_slotPos`, `fast_tr` (exponent 600), `fast_valid`.
  OPEN (sorry): `fast_regionItems`, `fast_cellLen`, `fast_cellItem`, `fast_padExp`, `fast_crossSlots`.
* RegionNumbers, PROVED: `PhaseDepth` with `mul`, `mono` (depth), `one`, `prod`, `hasBlock`; `Computes.add`.
  OPEN (sorry): `PhaseDepth.letters`, `Computes.phase`, `computes_table`, `phaseDepth_uses`, `Fast.entries_prod`, `Exec.Setup.hasBlock_start`.
Plan for the open ones (as designed): items = sort slotOpt by (none last, recOf) [= srt by ListSort.eq_of_pairwise_of_filter + entries_sort], candidates (slot, corner k) with corner/owner from geoNum,
sort by (none last, cell), then group_index/group_size and a lookup of (cell, pos+1) for sep; padExp from the all-cells candidates (pos = 0 entries contribute (len-1)/chunk);
table/phases = per offset t of the blocks of side B: Fast.rom over the blocks + ite + Runs.computes, summed with Computes.add (exactly one t contributes); counts + PhaseDepth.letters + Computes.phase.

### STATE AT THE PAUSE (RGN, who took over section 6; 23 Dec ~13:45)
* PROVED by RGN: none of the 11 open statements yet. The project files are UNCHANGED: GibbsDepth/RegionClassical.lean
  (5 sorry: fast_regionItems, fast_cellLen, fast_cellItem, fast_padExp, fast_crossSlots) builds (chk.sh OK, 5 sorry);
  GibbsDepth/RegionNumbers.lean (6 sorry: PhaseDepth.letters, Computes.phase, computes_table, phaseDepth_uses,
  Fast.entries_prod, Exec.Setup.hasBlock_start) is unchanged since CLS (built 13:13).
* AGREED with CUT (not yet edited in the file): `fast_crossSlots` gets `Fast Λ N 800` instead of 500 (it needs fast_tr = 600).
* Draft (UNCOMPILED) of the list lemmas for the items: sharp/rgn/new/RgnList.lean (groupItems, cellGroup, flatMap_cellGroup,
  groupItems_ofFn, card_lt_filter_ofFn). Sandbox: sharp/rgn/sand.sh (`./sand.sh RgnList` compiles new/RgnList.lean
  as GibbsDepth.RgnList), sharp/rgn/sl.sh (checks a scratch file).
* NEXT CONCRETE STEP: compile RgnList.lean and fix it; then fast_regionItems as an internal version with exponent ~650:
  (1) sort slotOpt stably by `WithTop recOf` ⇒ reduceOption = List.ofFn (srt (usedSlots κ)) (ListSort.eq_of_pairwise_of_filter
  + entries_sort + reduceOption_slotOpt); (2) candidates on Fin (4m), slot-major (index 4i+k): corner k of the sorted slot i
  (from geoNum with τ of fast_tr, `geoNum_val`), kept if owner = ρ; sort stably by `WithTop (toLex cell)` ⇒ reduceOption =
  T := (cellList h ρ).flatMap (c ↦ (items c).map (pairNum c, ·)) (same method, key = cell only); (3) group_index,
  group_size, Fast.layer (entry j+1) ⇒ groupItems T (groupItems_ofFn), and itemList = (groupItems T).map mkItem by
  flatMap_cellGroup (cellItems = cellGroup mapped by mkItem; sep from the next slot by eq_test of the e epoch digits,
  cross from geoNum low ≠ high, site from fast_slotPos).
* Then: cellLen = Fast.count on that array with h = nCells, ρ = (0,0) (key = cell; requests with a coordinate ≥ q^W give 0);
  cellItem = Fast.lookup on it with key "cell if pos = ((len-1)/chunk)·chunk + t" (t ≥ 4m: constant none); padExp = Fast.sum_all
  over the entries with pos = 0 of (len-1)/chunk, nUsed and nCross by card_filter, the truncated differences by comparisons
  with div_const; crossSlots = τ (fast_tr) + per slot geoNum (low ≠ high; owner of home by div_const, h = 0 separately).
* RegionNumbers plans: letters: U = extendOp inl (productOp fun v => diagonal (u v)), one layer by freeLayerOn_productOp
  (V empty: U = 1); Computes.phase: σ⁻¹ · (ψ on the output letters) · σ, PermDepth.inv; entries_prod: group_scan, then
  Fast.lookup on the REVERSED (entry, scan) table finds the last entry of the key, getD 1; computes_table: one clean circuit
  per offset t ∈ [0,B)² (div/mod_const, lookup of the block in the constant table, key none for blocks ≥ q^W, Fast.rom of
  T (B·blk i + t), Fast.computes), summed by Computes.add from the identity (`Computes 0` of the constant none);
  phaseDepth_uses: per offset t, Fast.count of the uses per (block c, label g) (phase 1 for repeated or out-of-range blocks),
  the phase u^count by digits is ONE layer of letter phases (prove a depth-1 PhaseDepth.letters; the stated depth
  card V · synthDepth is too large for n·|G| letters), Computes.phase, PhaseDepth.prod over t (needs a lemma: PhaseDepth
  with more blanks); hasBlock_start: indicator of fast_valid (Runs.hasBlock_indicator) · ini/nxt/fin blocks of X.Small
  in parallel on copied records (HasBlock.parallel + HasBlock.computed) · HasBlock.pow_digits (q⁻¹)^padExp fed by fast_padExp.
