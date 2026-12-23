# ROOM (part A / H2 of CHG): making room with exact data

Target (agreed with CHG 12:45): `theorem room (q r₀ : ℕ) [NeZero q] (hq : 2 ≤ q) : RoomStatement q r₀` (ScaleCircuits.lean),
with the hypothesis `exp(-c s log s) ≤ X^(-110)` for the OUTPUT constant c (changed by CHG at my request, see "why" below).
Files: GibbsDepth/ExactRoomAux.lean (exact block calculus), GibbsDepth/ExactRoomFrame.lean (geometry), GibbsDepth/ExactRoom.lean (assembly).
STATUS: paper proof below; Lean in progress.

## 0. Notation
Input branch z: V_n V_n† = Σ_z c_z (W_z U_z) ν⁰_z (W_z U_z)†, W_z = gprod ws_z (≤ k disjoint layers, diam ≤ ρ, size ≤ η, ExactData F T η),
U_z = gprod us_z (FrameGates k ρ F D), ν⁰_z = inputDens w_z R_z (mixed spin within y). V_n = ampProd n through y, V_{n'} through X.
T = thermalProd p D, D_i = lengthLayers (n+i), p = n'-n (lengths in (y, X]). c_T := tailRate r₀ (scale constant of the thermal blocks).
r_U := kρ (cone radius of every U_z). ρ_V := 768 C₁ y, K_V := poly(y) (Facts.localCost). C_r X: radius of the repair (C_r = const·C₁).

## 1. Proof
**Step 1 (Lemma 25, exact V_n).** noisy_resolution with the branch list ws ++ us (IsBranch (2k) ρ η) and the mixed spins at radius y kept
(a copy of `MakingRoom.noisy_resolution` with separate radius): V_n V_n† = Σ_{z,u} c_z wt_{z,u} (N_u W_z U_z) ν_z (…)†, ν_z = noisy input with
δ = e^{-X^{1/20}}, N_u = Π_x n_{u,x}, n_{u,x} = push lV (n₀ u x), lV = (ampLayers n).flatten, n₀ = one-site gates of size ≤ 9t,
t = X^{-102} e^{-2(2ρ_V+1)²K_V} (noise_numerics). Multiply by T: V_{n'}V_{n'}† = Σ (T N_u W_z U_z) ν_z (…)† =: Σ c_{z,u} ϱ_{z,u}.

**Step 2 (rounding once, accuracy δ₀ = e^{-X^27}).** `rnd δ₀ a g`: if g - 1 is within δ₀ of an operator B on g.supp with an exact block at a scale
a' ≤ min(a, 1/2) and cost T₀ = poly(X) (exists_thermal_blocks + exists_blockGate_lengthLayers at the error δ₀), then g' := 1 + B, else g' := g.
Same support, ‖g'-g‖ ≤ δ₀, ‖g'⁻¹-g⁻¹‖ ≤ 4δ₀.
 * branch thermal gates: D'_i = D_i rounded with a_i = e^{-(c_T/2) ℓ log ℓ}, ℓ = len(n+i); T' = thermalProd p D'.
 * amplitude: V' = (ampLayers n').flatten rounded with a = 1/2; lV' = (ampLayers n).flatten rounded (a suffix of V').
 * noise: n'_{u,x} = push lV' (n₀ u x), N'_u = Π_x n'_{u,x}.
Every gate g of V is initial (exact synthesis of g and g⁻¹ on ≤ (2C₁s+1)² spins, depth ≤ F, scale e^{cost}) or thermal (rounded).

**Step 3 (the change D_u, explicit and local).** T' N'_u = gprod(D_u) · T N_u with
  D_u = moveLeft(thermal pairs (g, g'))  ++  L_u.map (push Tl),
  L_u = (R.map (push Kl_u) ++ R.reverse.map symm).map (push lV'),  R = ratioList snd fst (lV pairs) (so gprod R = V'_y⁻¹ V_y),
  since N'N⁻¹ = V'K V'⁻¹ V K⁻¹ V⁻¹ = V' (K R K⁻¹ R⁻¹) V'⁻¹. Every factor is a tiny change (≤ δ₀ e^{O(X^{10})} ≤ e^{-X^26}) moved through cones of
  radius ≤ 3ρ_V + R_T (R_T ≤ 768 C₁ X the total diameter of the thermal layers), ≤ X^{10} factors at a site: WeakProduct (C_r X) (X^10) e^{-X^26}.

**Step 4 (repair, Lemma 35 with a = 10).** V = (ampLayers n').flatten: CommonAmplitude (C_r X) (X^10) (X^10) (Facts.commonAmplitude, monotone),
V' approximates V (Gate.Approx e^{-X^26}). exists_weights with ϱ_{z,u}, D_u, t' = e^{-X^23}: positive weights w with
  V_{n'}V_{n'}† = Σ_{z,u,y} c w (H_y T' N'_u W_z U_z) ν_z (…)†,  H_y = V' K_y V'⁻¹.
Layers of H_y (variant of exists_repairLayers): tiles of side ≈ C_r X, the sets nbhd (cone V'^rev tile) r_U are disjoint within a layer, so the
conjugates by any U_z are disjoint: ≤ 729 layers, diameter ≤ 6 C_r X + 2 r_U, gates `IsRepairGate`, size ≤ e^{-X²}.

**Step 5 (frame).** H_y T' N'_u W_z U_z = U_z · gprod(H_y layers conjugated by U_z) · wprod(lss) where lss is `exists_frame` for (D', n'_u, ws_z, us_z)
with the split given explicitly (the frame of the output is us_z itself). The weak list: l = (H gates conj U_z, len X) ++ lss.

**Step 6 (PreWeakForm C c X).** As in `branch_weakForm` (gateOK_thermal/gateOK_short with the rounded sizes ≤ 3a_i ≤ e^{-(c_T/4) ℓ log ℓ}),
plus the H gates: len X, center/near with C ≥ 7C_r, size e^{-X²} ≤ e^{-cX log X}, cones +729(6C_r X + 2r_U) only for w ≥ X, count +729(2d+1)².
C := bigC C₁ + 6000 C_r, c := smallc C₁ (c_T/4) (≤ c_T/4).

**Step 7 (ExactData F (P(X+1)^P) (sizeBound c X len)).** All conjugations by U_z use its exact circuits (DepthOn g.supp (F D)): no change of scale.
 * thermal g': g'-1 = B, r = 0, scale a_i ≤ sizeBound (long: gateOK computation; short: a_i ≤ a_0 ≤ (e^{-c s log s})² ≤ X^{-220}).
 * old weak gates: given ExactData F T η, η ≤ X^{-110} ≤ X^{-100}.
 * noise n' and repair H (both push V' k with k = one-site/group gate with exact block of k-1 at scale 9t resp. 27(8ρ+1)²t'):
   with the hit gates h_1..h_m of the conjugation, P_i = exact block of h_i⁻¹ (= g'), Q_i ≈ h_i (Neumann Σ_{j≤J}(-b)^j for rounded, exact inverse for
   initial), f_i = P_i Q_i - 1 = ±b^{J+1} (or 0): with E₀ = Q_1⋯Q_m,
     k' - 1 = Y (1+R)⁻¹,  Y = ginv h (k-1) E₀,  R = ginv h E₀ - 1 = Σ_i (h_m⁻¹⋯h_{i+1}⁻¹) f_i (Q_{i+1}⋯Q_m)   (one flat sum, not nested).
   Scales: Y ≤ Π α_i α'_i · scale(k-1), R ≤ m 2^{-(J+1)} Π α_i α'_i. Noise: Π ≤ e^{2(2ρ_V+1)²K_V} → ≤ X^{-100}; repair: as in data_repair ≤ e^{-X²}.
 Costs: depth F·poly(X), work poly(X) (F only from the exact synthesis of initial gates and from the frame circuits).

## 2. Why the hypothesis on s uses the output c
Exact blocks of thermal gates exist only at the scale e^{-(c_T/2) r log r} (exists_blockGate_lengthLayers), not at e^{-c₁ r log r}. A short thermal gate
needs ExactData at X^{-100}; with c ≤ c_T/4 the hypothesis gives a_s ≤ X^{-220}. (Exact synthesis instead would cost (144q²)^{O(log² X)}.)

## STATE AT THE PAUSE (ROOM)

**Proved (0 sorry, axioms checked where stated):**
- `GibbsDepth.ExactRoom.exact_repair (q r₀) [NeZero q] (hq : 2 ≤ q) : ExactRepairStatement q r₀` and the version with separated layers
  `exact_repair_sep` (GibbsDepth/ExactRepair.lean). Axioms: propext, Classical.choice, Quot.sound.
- Exact-data calculus (GibbsDepth/ExactRoomAux.lean): `ExOn` API, `exists_sum`, `exactData_of`, `exists_conj_pair`, `exists_push_pair`
  (O4 solved: g - 1 = Y (1 + R)⁻¹ with truncated Neumann inverses), `oneAddGate`, `exists_neumann`, `RndCond`, `rnd`, `norm_rnd_sub_le`,
  `synth_data`, `ExactData.conj` (conjugation by exact frame circuits), `ExactData.mono`.
- ExactRepair.lean also: `exists_repairLayers_sep`, `exists_thermal_round`, `Qr`, `exists_pair_data`, `r_scale_le`, `repairCost`.
- Geometry (GibbsDepth/ExactRoomFrame.lean): `noisy_resolution_explicit` (Lemma 25 with explicit noise gates push lV (n₀ u x)),
  `frame_explicit`, `LocalList` API, `localList_ratioList`, `count_le_extra`, `branch_weakForm_explicit` (Section 17.4 with the frame
  given, repair layers in front; output PreWeakForm (bigC C₀ + (NH+1) CH) (smallc C₀ c₀) X with explicit origin of every weak gate).
- Assembly pieces (GibbsDepth/ExactRoom.lean): `CommonAmplitude.localCost`, `change_identity` (gprod D_u · T N = T' N'),
  `change_weakProduct` (D_u is a WeakProduct), `layered_map`, `weak_layers_spec`, `exists_rnd_data` (rounded thermal gate: ExactData with
  r = 0), `thermal_scale_le` (scale e^{-(τ/2) r log r} ≤ sizeBound c X len / 8), `thermal_commonAmplitude`, `size_oneAddGate_le`,
  `size_rnd_le`, `rndScale`, `thermalLayers_rnd` (rounded layers are ThermalLayers C₁ (τ/4)), `frame_data`, `thermalProd_eq_gprod`.

**Open: `theorem room (q r₀) [NeZero q] (hq : 2 ≤ q) : RoomStatement q r₀`** (to be added at the end of ExactRoom.lean).
- Delegated to COD (at the pause, not checked by me): `exists_noise_data` in GibbsDepth/ExactRoomNoise.lean (statement fixed by me,
  owned by COD; exact data of the noise gates push lV' (n₀ u x) via exists_pair_data + exists_push_pair).
- Next concrete step: write `room`. Plan (all pieces above):
  constants: from exists_thermal_round (C₀T CT KT), exists_rnd_data, exists_noise_data, exact_repair_sep with C_r := 8449 C₁
  (needs 768 C₁ ≤ C_r); output C := bigC C₁ + (442 + 1) (6 C_r + 2), c := smallc C₁ (tailRate r₀ / 4), C₀ := max C₀T C₀r,
  p₁ := 5760 (m = 12 in noise_numerics), Y₀ := max of the numeric thresholds (2k, 25 log S + 330136, 80^80, 1537 C₁,
  102400 C₁^4 + 5778, the hcnt constant, 10^13 C₁², 4(c+1)², X₀r), P from a Poly bound of the total cost.
  Steps: unpack ScaleResolution; noisy_resolution_explicit with lV = (ampLayers n).flatten, k₁ = 2k, y := ρ, ρ := ρc = 768 C₁ y,
  K := K_L = ((2ρc+1)² y⁴) y⁴ (LocalCost from Facts.commonAmplitude at y + CommonAmplitude.localCost), δ = e^{-X^{1/20}},
  t from noise_numerics; rounding with T₀ = CT (X+1)^KT + 1, δ₀ = e^{-X^16}: amplitude rnd .. (1/2), thermal stages rnd .. (rndScale);
  change lists D_u (change_identity, change_weakProduct → WeakProduct (C_r X) (X^4) e^{-X^14}); exact_repair_sep with ρ := X,
  r := k ρ (≤ 442 layers, separated); per branch (z, u, y) branch_weakForm_explicit (k₁ := k, y := ρ, ρ := ρc, C₀ := C₁,
  c₀ := τ/4, NH = 442, CH = 6 C_r + 2, dH = 6 C_r X); exact data of the four kinds of weak gates via frame_data:
  thermal (exists_rnd_data + thermal_scale_le), old weak (given, η ≤ X^{-110}), noise (exists_noise_data, scale X^{-100}/8),
  repair (exact_repair_sep, e^{-X²} ≤ e^{-c X log X}/8). Then `#print axioms room`.

**Files (owned by ROOM), state at the pause:**
- GibbsDepth/ExactRoomAux.lean: 658 lines, compiles, 0 sorry.
- GibbsDepth/ExactRepair.lean: 621 lines, compiles, 0 sorry.
- GibbsDepth/ExactRoomFrame.lean: 888 lines, compiles, 0 sorry.
- GibbsDepth/ExactRoom.lean: 560 lines, compiles, 0 sorry (does not yet contain `room`).
- GibbsDepth/ExactRoomNoise.lean: created by ROOM with the statement + sorry (compiled OK), handed to COD; at the pause it had 108
  lines and no `sorry` text (COD's work, compile state not checked by ROOM).
