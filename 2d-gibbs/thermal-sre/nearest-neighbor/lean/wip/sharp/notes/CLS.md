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

## 6. Region data (task 2, with CUT; statements compile, proofs in progress)
Files (in my scratch until integrated: scratchpad/sharp/cls/new/): `ClassicalArith.lean` (proved), `RegionClassical.lean`, `RegionNumbers.lean`.
* ClassicalArith: `Fast.absorb`, `Fast.sum_all`, `Fast.digit_sum`, `Fast.mul_const` (x*c mod q^W, any constant c), `Fast.divMod_const`, `Fast.div_const`, `Fast.mod_const`
  (any constant divisor D > 0), `Fast.option_getD/elim/bind/map/join`, `ListSort.eq_of_pairwise_of_filter` (stable sort is unique), `ListSort.getElem?_reduceOption`.
* RegionClassical (namespace `Exec.Setup`, all `Fast Λ N k (Code.word q (KeyDigits m b S)) …`, slots `usedSlots κ`, τ = `tr (usedSlots κ)`):
  numbers `numOf q W n : Fin (q^W)`, code `numCode q W`; `NumBound W m : 8m + 2q^a + D + 4S + 4 ≤ q^W`; hypotheses `hΛ : b + 2 winCard S + 8W + 8 ≤ Λ`, `hN : shifts S * (8m+8) (+ #J) ≤ N`.
  `cellAt` + `cellIdx_lowEnd/eq_cellAt/highEnd` (cells in small numbers), `pos_eq`, `lowCell`, `highCell`, `corner` (≤ 4 cells, no repetition), `mem_touched_iff`, `crosses_iff`.
  `structure Item` (slot, cell, pos, len, sep, cross, site; numbers `Fin (q^W)`), `itemCode`, `cellItems W τ c s`, `itemList W τ h ρ s = (cellList h ρ).flatMap (cellItems …)`.
  `fast_slotPos`, `fast_tr`, `fast_valid`, `fast_regionItems` (`j : Fin (4m) ↦ (itemList …)[j]?`), `fast_cellLen`, `fast_cellItem` (cells `cs : J → ℕ × ℕ`, item `nCut * chunk D + t`),
  `fast_padExp`, `fast_crossSlots`.
* RegionNumbers: `PhaseDepth d w φ` (exact phases, blanks returned) with `mul`, `prod`, `mono`, `one`, `hasBlock`, `letters`; `Computes.add`, `Computes.phase`;
  `computes_table` (constant table `T : ℕ × ℕ → β` read at computed sites, blocks of side B read site by site: depth B² Λ^(k+300), blanks N Λ^(k+300));
  `phaseDepth_uses` (∏ over computed uses of phases `u p g`, same costs); `Fast.entries_prod` (product of values per requested key, any monoid: for heisProd per cell);
  `Exec.Setup.hasBlock_start` (region (0,0): [UsesFirst] · coef · q⁻¹^padExp, scale 1).
