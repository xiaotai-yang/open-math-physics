# IntervalDyson.lean: paused 23 Dec, 02:05

Nothing is in the project folder. Pieces are here; compile with `./run.sh D5.lean` (or `./run.sh D5.lean D5` to
store the olean in lib/). Order of imports: D0, D1, D2, D3, D4, D5. Assemble them into one file at the end.

## Compiles, no sorry
- D0: `simplexWeight`, `simplexWeight_concat`, `_pos`, `_nonneg`, `_le` (≤ 1 / length!), `_le_one`.
- D1 (linear equations in a Banach space E, all real t): `iter Λ U k t` (iterated integrals), `continuous_iter`,
  `norm_iter_le`, `iter_eq_add`, `hasSum_iter`: X' = Λ X gives X t = ∑ k, iter Λ (X 0) k t.
- D2: letters `α` with `deg : α → ℕ`; `act L l x`, `coef deg t l = t^(len + Σdeg) * simplexWeight (l.map deg)`,
  `integral_coef`, `coef_le`, `summable_prod`, `gen deg G s = ∑' a, s ^ deg a • G a`, `continuous_gen`.
- D3: `summable_norm_word`, `hasSum_iter_gen` (iterated integrals = sums over Fin k → α with List.ofFn),
  `mass deg ℓ t = ∑' a, ℓ a * (t^(deg a+1)/(deg a+1))`, `hasSum_coef_mul_prod` (exact: mass^k / k!).
- D4: `norm_words` (fixed length: ≤ mass^k/k! * C), `norm_all_words` (all lists: ≤ exp mass * C), `hasSum_list`,
  `hasSum_words` (X' = gen X gives X t as a sum over List α), `map_gen`, `summable_map`.

## Open
- D5: `nestedComm` and its lemmas compile. `nestedComm_ofFn` (expansion into sides) has one error (h₃, the count of
  the right letters of a Fin.snoc) and one sorry (the final sum over the side of the last letter).
- Matrix statements, all as instances of D3/D4:
  - I1 `dyson_powerSeries`: E = Matrix, L a X = X * G a, start 1 (`dyson A k = iter (right mult) 1 k`); bound mass^k/k!.
  - I2 forward: L a X = I • [G a, X]; general X' = I • [A, X], then (prop (-I•A) t)ᴴ * O * prop (-I•A) t for Hermitian
    G, and W O Wᴴ for W' = I • A W. Term I^len * coef • nestedComm (l.map G) O; bound (2 mass)^k/k! * ‖O‖.
  - I2 backward (asked for by P1): V = prop (I • A), V t * O * (V t)ᴴ = Σ I^len * coef • nestedComm (l.map G).reverse O
    (earliest letter outermost). Proof: E = Matrix →L[ℝ] Matrix, L a Φ = Φ ∘ (I • [G a, ·]), start id, then evaluate at O.
  - Also `prop A (-t) = prop (fun s => -A (-s)) t`.
- Locality: nestedComm (l.map G) O = 0 unless every letter meets supp O or the support of an earlier letter; sums over
  these lists only; the same for the reversed lists.
- I3: corollaries of `conj_eq_hit`, `conj_eq_hit_reverse` for unitary gates (ginv l = (gprod l)ᴴ), for lists of pairs
  (support, matrix), and with any filter that keeps the gates of the cone (`hit (l.filter p) Z = hit l Z`).

## Agreed with the author of P1 (agent acf314100a59536fb)
General letters with degrees, List α for the full sum and Fin k → α with List.ofFn for fixed length, the side
expansion for any list, the backward form. Real or complex scalars s ^ deg are both fine.
