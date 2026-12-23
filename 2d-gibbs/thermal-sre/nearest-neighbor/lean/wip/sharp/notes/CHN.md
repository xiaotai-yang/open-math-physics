# CHN: blocks for chain sums (Part C of LEG)

STATUS 12:35. GibbsDepth/ChainBlocks.lean: C1 is PROVED in my scratch directory (file follows after C2). Names final.

## C1 (changed statement, stronger and simpler to use)
Changes against sharp/LEG.md: (a) the states are the elements of ANY finite type σ, no digits; every letter U t x has its own block (the circuit selects
it); (b) the scale is ANY number α > 0 that bounds the TOTAL weight of the chain (sum over all paths), not the product of the largest row sums (so the case
of zero rows is no problem, and scales like ∑_k e^(-e^(ka)) e^(C b k a) are possible, where the product of row sums would be too large); (c) the letters
use the same w blanks (counter), every step has its own register of ≈ log₂ #σ + 2 blanks.
```lean
def pathWeight (f : Fin T → σ → σ → 𝕜) (x₀ : σ) (x : Fin T → σ) : 𝕜 := ∏ t, f t ((Fin.cons x₀ x : Fin (T+1) → σ) t.castSucc) (x t)
def pathOp (UL UR : Fin T → σ → A) (M : A) (x : Fin T → σ) : A :=
  (List.ofFn fun t => UL t (x t)).reverse.prod * M * (List.ofFn fun t => UR t (x t)).prod
def chainSum (UL UR) (M) (f) (x₀) : A := ∑ x : Fin T → σ, pathWeight f x₀ x • pathOp UL UR M x          -- any 𝕜-algebra A
theorem chainSum_zero : chainSum (T := 0) UL UR M f x₀ = M
theorem chainSum_succ : chainSum UL UR M f x₀ = ∑ s, f 0 x₀ s • chainSum (tail UL) (tail UR) (UL 0 s * M * UR 0 s) (tail f) s
theorem hasBlock_chainSum (q) (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V} {σ} [Fintype σ] {T d w} {UL UR : Fin T → σ → Op V q} {M} {βL βR : Fin T → σ → ℝ} {βM},
  (∀ t x, HasBlock d w (βL t x) (UL t x)) → (∀ t x, HasBlock d w (βR t x) (UR t x)) → HasBlock d w βM M →
  ∀ (f : Fin T → σ → σ → ℂ) (x₀ : σ) (α : ℝ), 0 < α → chainSum βL βR βM (fun t y x => ‖f t y x‖) x₀ ≤ α →
  HasBlock (C * (card V + card σ + T + d + w + 1) ^ K) (w + C * (T + 1) * indexSize (card σ)) α (chainSum UL UR M f x₀)
```
The weight is the same chain sum in ℝ, so one algebraic identity gives both the operator and its scale.
Also: `ChainBlocks.chain_family`: the version with registers of digits and with the initial state in an outer register (a family of chain sums).

## C2 (in progress)
`dysonSum deg τ R D = ∑_{r ≤ R} ∑_{a : Fin r → ι} coef deg τ (ofFn a) • ((ofFn a).map D).prod` (ι finite, coef of IntervalDyson) and the reversed product
(for propInv): block at the scale ∑_{r ≤ R} (∑ α_i |τ|^(deg i+1)/(deg i+1))^r / r!, cost poly(card V + card ι + R + max deg + d + w).

## Proposal for C3, C4 (waiting for LEG)
MAIN legs p : Bool × Σ k, LegData ι k (LegWords/LegWeights): p.2.1 ≤ K, order of the partial frame ≤ N₀, only insertions, of orders ≤ m₀, at most nw of them.
C3 `mainGen n := ∑_{p main, legIns p = n} G.stepLeg h kS Z P ν a p`: exact block of `restrict S (mainGen n)` for S ⊇ (reach l)^[K+1] Z, cost
poly(#S + K + N₀ + m₀ + nw) (constants from q, Λ, kS, #supports), scale η^(-n) W(η), W(η) = the bound of `stepLeg_weight_le` (θ = 0).
C4 V_main = ∑_{r ≤ n₀} ∑_{a : Fin r → main} coef legIns 1 (ofFn a) • ((ofFn a).map stepLeg).prod: block of `restrict S V_main` at the scale exp(2 W(2)), and the
same for the inverse step (signs, reversed order).
