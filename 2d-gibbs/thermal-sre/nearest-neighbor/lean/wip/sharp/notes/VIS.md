# VIS: stages, and the assembly of one change of scale with circuits

STATUS: both tasks are PROVED (0 sorry, axioms propext, Classical.choice, Quot.sound).
  GibbsDepth/CircuitStages.lean   `stages q : StagesStatement q`, `resolvedBy_of_replacement`, `exists_separated_layers`, `LayersBy.separate`.
  GibbsDepth/CircuitStepAux.lean  tools between the parts (imports ROOM's ExactRoomAux.lean).
  GibbsDepth/CircuitStep.lean     `circuitStep_of (hq : 2 ≤ q) : RoomStatement q r₀ → VisitsStatement q → PhysicalFramesStatement q →
                                  ExactRepairStatement q r₀ → CircuitStepStatement q r₀`.
OPEN: the four hypotheses. CHG has frozen their text in ScaleCircuits.lean. The theorem says nothing about whether they are true.

## 1. The proof. Notation: s = L/n tile side, K_V X ≤ s ≤ 2 K_V X, k₂ = k + 74
1. ROOM: V V† = Σ_z γ_z U_z G_z ν_z (…)†, G_z = wprod l_z with ExactData y (1+r)⁻¹. Gates with empty support are scalars, factor |a|² into γ_z.
2. `exists_rounded_list`: y (1+r)⁻¹ → y Σ_{i<N} (-r)^i, exact block at twice the scale, work + 2 log N, depth F·poly(N). D₁ = U G̃ G⁻¹ U⁻¹.
3. Visits + `stages` + separation (`exists_separated_branches`): U G̃ ν (…)† = Σ_ζ a_ζ (W V₀) ν' (…)†, V₀ = gprod (us ++ vs), ν' = one mixed spin per tile.
4. `exists_physical_branch`: PHY for us ++ vs gives exact frames us' and defects ds; every gate push U g of W is rounded inside its cone to a gate
   with ExactData at the same scale; D₂ = W̃ ds W⁻¹ (`exists_change`). Then D₂ (W V₀) ν' = (W̃ us') ν'.
5. ϱ_ζ := D₁⁻¹ (W V₀ ν' …†) D₁⁻†, D_ζ := D₂ D₁, a WeakProduct (7ρ', ρ'^4, e^{-ρ'^14}). `scaleResolutionI_of_ready`: ExactRepair with C = 768 C₁ + 7 gives hs.

## 2. Order of the constants (structure `Consts`, conditions `Consts.Good`, proved for all large X in `Consts.exists_good`)
k, C₁, c₁ → ROOM (C, c, P) → rounding (Cs, Ks) → VISITS at the cost power 2P+3 (K_V, c', P') → PHY (k₂) → REPAIR → ρ' = X^(P'+3) → N = ρ'^15 → X₀.
No circle: the depth poly(N) of the rounding is a part of F in the visits (F' = F·poly(N)), and the work grows only by log N.
Output: k' = 442 + (74·6005² + k + 74 + C_P), K = 6000 K_V, range 6 (768 C₁ + 7) ρ', c = min(c_ROOM, c'/2, 1).

## 3. Mismatches found in the paper check, all resolved on 23 Dec
 M1 `RoomStatement` had no slack for the rounding at the fixed size X^(-100): exact data now at `sizeBound / 8` (CHG).
 M2 `GradedTransportStatement` had one number T for depth and work, so F would have entered the work: now depth F·T, work T (GRD).
 M3 The visits need exact blocks of g - 1, not ExactData: the rounding is done in the assembly (step 2).
 M4 PHY needs 4 ≤ m: m = s/4 and X ≥ 16. Its sparseness (r/m + 2)² holds for one point per tile (`card_filter_points_le`).
 M5 2 ≤ q is a hypothesis of `circuitStep_of`.
