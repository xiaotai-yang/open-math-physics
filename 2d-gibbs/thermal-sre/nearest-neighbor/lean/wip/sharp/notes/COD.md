# COD: exact codes and circuits for their encoders (C1a), Gram identity, final stage, first codes. Notes, 23 Dec

Files (all mine, all PROVED, 0 sorry), in the order of the imports:
* GibbsDepth/ExactCodes.lean   — frames, codes, exact hiding, exact average, existence with linear distance, gluing of tile codes.
* GibbsDepth/ExactHiding.lean  — Task 1 in the form of HidingCode.lean: `exists_exact_hiding`, `exists_exact_hiding_tiles` (arbitrary densities off U, Hides k 0,
  exact average), `exists_isFrame` (every density has a frame). Not used by the other files.
* GibbsDepth/CodeCircuits.lean — the encoder as a product of circuits and few-spin operators; exact encoders for unit vectors.
* GibbsDepth/LetterFrames.lean — frames near a pure letter that are power series in the noise amplitude.
* GibbsDepth/StorageSites.lean — choice of the storage sites, resolution of the noisy input, codes on the tiles and on blocks of tiles.
* GibbsDepth/GradedGram.lean   — the Gram identity for graded densities up to O(t^n₀), complex t, environment.
* GibbsDepth/CodeBlocks.lean   — the columns as operators on (message register ⊕ tile): blocks, small difference, flag, holomorphy.
* GibbsDepth/FinalCode.lean    — final stage: exact unitaries with exact circuits; polynomial bounds for all costs.
* GibbsDepth/FinalVisit.lean   — final stage as `VisitOKBy` (imports ScaleCircuits, ChangeOfScale).
* GibbsDepth/FirstCodes.lean   — first codes (D5): noisy input = exact average of codes (imports CircuitVisits, StorageSites).
* GibbsDepth/LabelBlocks.lean, PatchVisitBlocksAux.lean, PatchVisitBlocks.lean — for PV: `PatchVisit.columnBlocks (hq) : ColumnBlocksStatement q`
  (blocks of L t, M t on the disc, exact columns and flag at t = 0, small differences). Imports PatchVisitDefs, GramBlocksAux.

## Objects
* `IsFrame f ρ` (f : Word (Fin J) q → Fin q → ℂ): unit vectors, `∑ u, ket (f u) = q^J • ρ`. `IsPairFrame f f' ρ`: bra vectors f'. `store`: writes letter 0.
* `Code q V D Y J U good`: matrix G over Z/q; seed digits D, message digits Y, J + 1 letters per site; U = storage sites; `good T`: T cannot see the
  message. One tile: good = `FewSites U kU k₁` (#(T ∩ U) ≤ kU ∧ #(T \ U) ≤ k₁). Block of tiles: the bounds hold PER TILE.
* member (p, r): phases p : Word D q, shifts r : V × Fin (J+1) → ZMod q. `c.vec p r f y`, `c.cols p r M a t F` (columns with labels, F x z u).
* `GradedGram.gradedFrame U w η R₀ R₁ t x z` = store on U, else letterFrame (w x) (t η x) (R₀ x z + t R₁ x z), J = 5 (6 letters);
  `gradedDens` = 1/q on U, else |w><w| + (t η)² (R₀ + t R₁). `GradedData U w η R₀ R₁ τ`: 2q³(τη)² ≤ 1, 8q²(‖R₀ - R0 w‖ + τ‖R₁‖) ≤ 1, Hermitian, trace 0.
* `CodeBlocks.transferOp C` on Y ⊕ V: |y>|0> ↦ |0> ⊗ C_y, words that are not blank on V ↦ 0.

## Main statements (names; the docstrings of the files list everything)
ExactCodes: `Code.form_vec`, `Code.hides`, `HidesOn.hides` (Hides k 0), `Code.average` (∑_(p,r) ket(vec) = q^(#D + #V (J+1)) • productOp ξ), `exists_code`
  (k₁ log(N+1) + #Y log q ≤ c₀ #U ⟹ code with kU = ⌊ρ #U⌋ and #D = dd #U N k₁), `glueCode`, `vec_glueCode`.
CodeCircuits: `exists_encoder_factors` (E = B ∏ K† P K A, multilinear in the one-site vectors), `exists_encoder` (unitary circuit, |y>|0>|0> ↦ |0> v_y |0>), `encDepth_le`.
StorageSites: `exists_storage` (X ≥ 1024 y, side ≥ 8X: U ⊆ R ∩ core, u sites per tile, side² ≤ 8192 y² u, ≤ (2(r/16y)+3)² in a ball of radius r),
  `resolve_noise`, `exists_tile_codes`, `blockCode`, `vec_blockCode`, `good_block`.
GradedGram: `isBigO_gram`, `isBigO_gram_cols`, `isBigO_gram_sum`, `isBigO_gram_graded`, `isPairFrame_of_real`, `coeff_eq_zero_of_isBigO`,
  `GradedData.{isFrame, isPairFrame, vnorm_le, exists_series, differentiableAt_frame}`.
CodeBlocks: `hasBlock_transferOp` (scale ∏ b x), `hasBlock_transferOp_unit` (scale 1), `hasBlock_transferOp_sub` (scale ∑ ε x), `cols_gram`, `transferOp_gram`,
  `transferOp_eq`, `letterProj_transferOp`, `conj_mul_eq_zero`, `differentiableAt_conj`,
  `GradedData.{hasBlock_cols, hasBlock_cols_real, hasBlock_cols_sub, flag, letterProj_cols_zero, differentiableAt_cols}`.
FinalCode: `exists_final_unitary` (x₀ ∉ U, x₁ ∈ U, good {x₁}: codeDensity v = avg_l W_l pointDens(x₀) W_l†, ApproxOn … 0 (W_l)), `exists_cost_bound`.
FinalVisit: `visitOK_final`, `visitOK_final_code`, `restrict_tileOp`.
FirstCodes: `first_codes` (one tile), `exists_first_codes` (all tiles, from noisyDens), `gradedData_labelFrame`, `isFrame_labelFrame`, `labelVecs_eq_cols`.

LabelBlocks: `hasBlock_diagonal_comp` (diagonal operator of a computed word), `exists_label_circuit`, `exists_root_block`, `exists_amp_block` (rootAmp),
  `hasBlock_charCol`, `norm_charCol_sub_le`, `hasBlock_gopT`.
PatchVisitBlocksAux: `Sizes.exists_exponent` (one exponent for all costs), `exists_sub_block` (Φ holomorphic with blocks of scale 2 on |t| ≤ ρ ⟹ block of
  Φ 1 - Φ 0 at scale 24/ρ), `card_digits_le`, `gradedData_mono`, `region_gram`, `charCol_gram`. PatchVisitBlocks: `columnBlocks`.

## Decisions worth knowing
* No label and no noise at storage sites; they are in the cores (distance > X from other tiles). Linear distance: kU is a fraction of the storage sites of ONE tile.
* Eigenbasis codes are not analytic in the noise; LetterFrames is an explicit frame that is (f = |w> + η • series).
* The new spread needs one more power of t than the old one (corr = O(t)), since the old labels are only k-wise independent.
* Final stage without flag sites: the storage letters of all code vectors are codewords, so a word whose storage letters are a codeword changed at one
  site is orthogonal to all of them, at any noise. Hence 1 - (A - C)(A - C)† is an exact unitary; amplification with δ = 0 is exact.

## STATE AT THE PAUSE (23 Dec, after 13:41)
* The task "take a separable part of ROOM or PHY" had begun before the pause. ROOM gave me one part, `ExactRoom.exists_noise_data` (exact data of the
  noise gates V' K_x V'⁻¹), in the new file GibbsDepth/ExactRoomNoise.lean (statement, `noiseCost` and import by ROOM, proof by me).
  FINISHED: chk.sh OK, 0 sorry, axioms propext, Classical.choice, Quot.sound, 108 lines, no line > 110.
* NOT integrated: the file is untracked in git and not in GibbsDepth.lean. ROOM's ExactRoom.lean is meant to import it; at the pause no file does.
* ROOM has NOT been told that the proof is finished (no messages during the pause). After the pause: tell ROOM (a9a029c17a450fc78).
* PHY (a4fd86a05321f20ca) has not been asked. Nothing else is open on my side; no process of mine is running.
* Copy of the file and of the axioms check: scratchpad/cod/room/.
