# VIS: assembly of one change of scale with circuits (`CircuitStepStatement` from its parts)

Target: `theorem circuitStep_of (hq : 2 ≤ q) : RoomStatement q r₀ → VisitsStatement q → PhysicalFramesStatement q → ExactRepairStatement q r₀ →
CircuitStepStatement q r₀` in GibbsDepth/CircuitStep.lean (tools in CircuitStepAux.lean). `stages`, `LayersBy.separate` are proved (CircuitStages.lean).
STATUS: paper check below. Lean: nothing yet for this file.

## 1. Paper check. Notation: s = L/n tile side, K₁X ≤ s ≤ 2K₁X, k₂ = k + 74, "poly" = polynomial in X with constants fixed before X
1. ROOM: V V† = Σ_z γ_z U_z G_z ν_z (…)†, U_z = gprod us_z (exact, range ρ ≤ X), G_z = wprod l_z, ν_z noisy input.
   Gates with empty support are scalars: `wprod_eq_smul_filter`, factor |a|² into γ_z.
2. VISITS (new, section 2): G_z ν_z G_z† = Σ_e p_e A_e, A_e in `State good 9 l_z`, all visits possible with PB, PW.
3. `stages` + `LayersBy.separate` (R₀ = kρ ≤ s, j = 3002): V V† = Σ_ζ a_ζ ϱ_ζ, ϱ_ζ = W V₀ ν (…)†, V₀ = gprod (us ++ vs), W = gprod ws, ν = inputDens 0 R',
   R' = one site in every tile. ws: 74·6005² layers, diameter ≤ 6000 K₁X, every gate = push (us ++ vs') g with PB g.
4. ROUNDING at accuracy ε = 2^(-N): a gate w = U g U⁻¹ only sees the m = poly gates of its cone. Exact blocks Ã_i of the gates (scale 1, error ε) from
   `ApproxOn.exists_block`, and B̃ of g - 1. So w̃ := 1 + Ã₁⋯Ã_m B̃ Ã_m†⋯Ã₁† has the same support, ExactData with r = 0, the SAME scale, |w̃ - w| ≤ (2m+1)ε.
5. PHY for the layers us ++ vs (k₂ layers, us exact, vs approximate, one depth F·d and work S): exact frames us', defects ds with
   us'|w'⟩ = ds V₀|w'⟩ for all w' = 0 off R'. Hence us' ν us'† = (ds V₀) ν (ds V₀)†.
6. REPAIR at the scale ρ': D_ζ := W̃ ds W⁻¹ = Π push W (w_i⁻¹ w̃_i, moved right) · Π push W (d_i). Every factor ≤ ε e^{O(ρ'²)}, diameter ≤ 3ρ', ≤ ρ'^4 at a site,
   and D_ζ ϱ_ζ D_ζ† = (W̃ us') ν (W̃ us')†. ExactRepair gives hs. Output branch: hs, W̃, us', ν. Ideal list for `range`: vs := us ++ vs, ds.

ORDER OF THE CONSTANTS (no circle): k,C₁,c₁ → ROOM(C,c,p₁,P) → VISITS(K₁,c',P') → PHY(k₂) → REPAIR(C_E = 768C₁+3) → p' → N → X₀.
   Work of the data S = P'(X+1)^P' (log₂(N+2)+1); ρ' := X^p' with p' > P'+2, N := ρ'^15. Then log N = O(log X), so C_P(R+S+m+1) ≤ ρ' (this is D3 of CHG.md),
   and ε e^{O(ρ'²)} ≤ e^{-ρ'^14}. Depths: F·poly(X,N) = F·poly(X). Output range 6C_E ρ'.

## 2. Missing interface: one visit for all stages (PROPOSAL to CHG)
Data for EVERY accuracy N, work only log N:  D(N) = P(X+N+1)^P, S(N) = P(X+1)^P (log₂(N+2)+1)
 VisitWeak F P X ζ g    : g.size ≤ ζ ∧ ∀ N, ∃ b, HasBlock (F·D(N)) S(N) ζ b ∧ ‖b - restrict g.supp (g.op - 1)‖ ≤ 2^(-N)
 VisitUnitary F P X g   : ∀ N, ApproxOn (F·D(N)) S(N) 2^(-N) (restrict g.supp g.op)
 VisitsStatement q      : ∀ C c P, ∃ K P' p₁ X₀ c', for every l in PreWeakForm C c X with nonempty supports and ExactData F (P(X+1)^P) (sizeBound c X len), and
   R with a point in every ball of radius y, y^p₁ ≤ X, X^p₁ ≤ L: ∃ n, 6 ∣ n, KX ≤ L/n ≤ 2KX, wprod l · noisy · wprod l† = Σ_e p_e A_e, and for every e classes
   `good` (may depend on e) and points x₀ b in the tiles with State good 9 l A_e, all `VisitOKBy PB PW`, final class `ρ = pointDens (x₀ b)`,
   PB = VisitWeak ∧ patch support, PW = VisitUnitary. GMB's conclusion has exactly this form (δ = δ(N) from `HasBlock.of_order` with M ~ N roots of unity).

## 3. Mismatches found
 M1 q ≥ 2 is needed (scales, zero blocks): hypothesis of `circuitStep_of`, as in ROOM. No change of the statements.
 M2 PHY's sparseness (r/m + 2)²: for one point per tile this is true with m ≤ s/4 (r < m: at most 4 tiles, needs n ≥ 4). I prove it, no change.
 M3 The rate condition of ROOM uses its own c: take c_out ≤ c_ROOM. The final sizes are ≤ 3e^{-c'X log X}: take c_out ≤ c'/2.
 M4 Nothing else: supports of w̃ (cone of w), K for `weak_diam`, r = PX for the mixed spins, `range` for all w' agreeing off R', F linear in all depths.
