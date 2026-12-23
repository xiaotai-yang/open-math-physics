import GibbsDepth.SparseInputs

/-!
# The input of the global updates on small tori

This file contains definitions only; the statement is NOT proved yet. `TorusExpansions q r₀` is the common input of the two global updates of
`SmallTorus.lean`: the product of ALL gates of a branch, in the frame of its unitary gates, as one path sum
on the whole torus.

**The frame comes last.** The vector of a branch is `gprod l * gprod us |w⟩` with the weak gates `l` and the
unitary gates `us`. One more layer of `us` maps the word of zeros to `w`. With this layer the vector is
`gprod us * M |0⟩`, where `M = gprod (l.map (Gate.conj us))`. So the global updates prepare the direction of
`M |0⟩` from the word of zeros, and the circuit `gprod us` is applied at the end. No word and no frame enter
the updates.

**Depth and work.** The number `F` is the depth of the exact synthesis at the start length of the change of
scale. Below the temperature threshold it can be larger than any power of the budget `E`. It enters the depth
of the small circuits, but not their radii and numbers of blanks.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open LengthSteps

/-- **The property of the weak gates with a separate factor `F` in the depth.** The change `g - 1`, on the
spins of `g`, is a series of two blocks of depth `F ℓ ^ p` and work `ℓ ^ p` at the scale `e^{-c ℓ log ℓ}`,
with the error `e^{-E²}`. For `F = 1` this is `sparseWeak`. -/
def slowWeak {q : ℕ} [NeZero q] (p F : ℕ) (c : ℝ) : WeakData q := fun _ _ E ℓ g =>
  SeriesBlock (F * ℓ ^ p) (ℓ ^ p) (Real.exp (-(c * (ℓ * Real.log ℓ)))) (Real.exp (-E ^ 2))
    (restrict g.supp (g.op - 1))

theorem slowWeak_one {q : ℕ} [NeZero q] (p : ℕ) (c : ℝ) : (slowWeak p 1 c : WeakData q) = sparseWeak p c := by
  funext L _ E ℓ g
  simp only [slowWeak, sparseWeak, one_mul]

/-- **All gates of a branch as one path sum on the whole torus.** The constants `k`, `C₁`, `p`, `c`, `c₁` are
those of a resolution with circuits, and `κ` is the exponent of the overheads. The cells of the thermal list
have a side `s ≤ E ^ (κ / 8)`. Let `L ≤ E`, `N ≤ E`, and let `ws`, `us` be the layers of a branch at a length
`ℓ` between `E ^ γ` and `E ^ (2 γ)`, with a circuit of depth `F ℓ ^ p` for every single unitary gate. Take
the thermal corrections with lengths in `(ℓ, N]` and the weak gates `ws`, conjugated by the product of `us`.
Their product is the sum over the paths with at most `m ≤ E` records of a path sum on strings of
`b ≤ C₂ log E` digits, up to the error `e^{-a₁ E}`. The small circuits have depth at most `F E ^ κ`, and
radii and numbers of blanks at most `E ^ κ`. The box of side `q ^ a` is the whole torus. -/
def TorusExpansions (q r₀ : ℕ) [NeZero q] : Prop :=
  ∀ (k C₁ p : ℕ) (c c₁ κ : ℝ), 0 < c → 0 < c₁ → 0 < κ → ∃ C₂ K₀ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ γ a₁ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ A : ℝ,
    ∀ (L : ℕ) [NeZero L] (J β E : ℝ) (H : Interaction L q r₀ J) (hβ : 0 ≤ β) (G : Scales L r₀) (ℓ N F : ℕ)
      (ws us : List (List (Gate (Site L) q))) (o : Site L),
      A ≤ E → K₀ * (1 + β * J) ^ 3 ≤ Real.log E → (L : ℝ) ≤ E → G.M = 10000 →
      K₀ * (1 + β * J) ≤ Real.log G.s → (G.s : ℝ) ≤ E ^ (κ / 8) → Facts C₁ c₁ G (scaled H hβ) →
      E ^ γ ≤ ℓ → (ℓ : ℝ) ≤ E ^ (2 * γ) → (N : ℝ) ≤ E → 1 ≤ F →
      CircuitBranch k (ℓ ^ p) (Real.exp (-(c * (ℓ * Real.log ℓ)))) (F * ℓ ^ p) (slowWeak p F c L E ℓ) ws us →
      (∀ g ∈ us.flatten, DepthOn g.supp (F * ℓ ^ p) g.op) →
      ∃ (a b T S m : ℕ) (px py : Fin a → Fin b) (ζ : ℝ) (X : PathSum (Rec b q) (Site L) q),
        L ≤ q ^ a ∧ q ^ a ≤ q * L ∧ (T : ℝ) ≤ F * E ^ κ ∧ (S : ℝ) ≤ E ^ κ ∧ (b : ℝ) ≤ C₂ * Real.log E ∧
        (m : ℝ) ≤ E ∧ 0 ≤ ζ ∧ ζ * (q : ℝ) ^ b ≤ (E ^ 4)⁻¹ ∧
        X.Small T S (digitBox q a o) (readSite o px py) ∧
        ‖X.run (fun _ => 0) 1 1 ζ m -
          gprod ((weakList G (scaled H hβ) ℓ N ws).map (Gate.conj us.flatten))‖ ≤ Real.exp (-(a₁ * E))

end GibbsDepth
