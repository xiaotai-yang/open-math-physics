# PHY: physical frames (part C = H1 of CHG.md). Target: `physicalFrames q hq : PhysicalFramesStatement q`
Files (mine): GibbsDepth/PhysicalFramesAux.lean (algebra: defects, one step, all steps), GibbsDepth/PhysicalFrames.lean
(geometry, blocks, the theorem). Statement: `PhysicalFramesStatement` in ScaleCircuits.lean (CHG's, with `4 ≤ m`).

## Paper proof
0. Scalars. Gates with empty support are scalars; their product c·1 becomes one extra physical gate on one site.
1. Steps. Each layer V_i is cut into 9 colours by a tiling of the torus into squares (arcs, 3 | n, side in [w, 2w]); a gate
   belongs to the tile of its anchor. Step = (layer, colour); T = 9k steps, acting in the order of the product.
   Block b = one tile of the colour; W_b = product of its ideal gates (support within sup-distance R of the tile).
2. One block at step j. Φ = physical circuit of the earlier steps (unitary, cone radius g = R_j).
   Work A_b: S sites outside Rm in a square of side S+5 beside the tile at sup-distance > R+g (4 ≤ m gives
   #(Rm ∩ square) ≤ (2(n-1)/m+2)^2 ≤ n^2 - S). Fl = gates of Φ in the forward cone of A_b (`hit Φ.reverse A_b`);
   Φ = Fl · M with M off A_b. X = letter swap w_y <-> 0 on A_b. G = routed free circuit of W_b (block ApproxOn =
   product of the gate ApproxOn's, error n_b ε) on the square enlarged by R+g+S+5, work A_b.
   U_b = Fl X G X Fl^{-1}, support Λ_b = tile enlarged by R+2g+S+5 (contains the cone of A_b).
   Π_b = Φ P^w_{A_b} Φ^{-1} = Fl P^w Fl^{-1}. Since Fl, X commute with W_b and X P^w = P^0 X:
   (U_b - W_b) Π_b = Fl X (G - W_b) P^0 X Fl^{-1}, so ‖(U_b - W_b) Π_b‖ ≤ n_b ε =: δ.
3. Defect D_b = 1 + (U_b - W_b) Π_b W_b†, supported on Λ_b, size ≤ 3δ. For χ with Π_b χ = χ: D_b W_b χ = U_b χ.
4. One step (abstract, `step_range`): blocks with disjoint Λ_b. For J, v with letters w' on J (w' = w off Rm):
   bad blocks = A_b ⊄ J. Z = ∏_bad W_b^{-1} D_b^{-1} U_b (on ∪_bad Λ_b). Then
   ∏U_b Φ v = ∏D_b ∏W_b Φ u,  u = Φ^{-1} Z Φ v,  since for good b: Π_b Z Φ v = Z Φ P^w v = Z Φ v.
   u has the letters of w' on J \ cone(∪_bad Λ_b) (radius g); u = v if no block is bad.
5. All steps (induction): Φ_t v = (∏_{s≤t} D_s W_s) v' with v' right on {y | nbhd y ρ_t ⊆ J}, ρ_{t+1} = ρ_t + g_t + diam Λ.
6. Move the D's left through the later ideal gates (Gate.push): cones grow by ≤ R per step, so pushed defects of one
   step stay disjoint (tiles of one colour are 2w apart, w ≥ R+2g+S+5+9kR+1). ds = T layers, sizes ≤ 3 n_b ε.
7. Constants: R_{j+1} ≤ 17 R_j + 44(k+1)(R+S+1), so all radii ≤ 17^{9k}·44(k+1)(R+S+1); depth of a physical gate
   ≤ F·(poly ρ)·(earlier depth) — all ≤ F·C ρ^C (d+1) with C = C(k).

## Status
12:58 statement fixed by CHG (4 ≤ m). Lean: in progress.
