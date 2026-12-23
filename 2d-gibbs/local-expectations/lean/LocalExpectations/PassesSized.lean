import LocalExpectations.UniformPasses

/-!
# The passes with an explicit temperature dependence

`LocalPassesAt q R b` says that the two passes of cuts exist at a fixed temperature, with numbers that do not
depend on the size of the torus. This file states how these numbers depend on the bound `b` of the
interaction.
* The number `m`, which bounds the pitch of the mesh, is at most `exp (C (1 + b)⁴)`.
* The number `N₁` of replacements of a disk, the number `N₂` of terms in the reference of a corridor and the
  bound `B` of all matrices are at most `exp (m⁴)`.
* The passes exist on every torus of side at least `m`.
* The powers `h₁`, `h₂` and the numbers `c₁`, `c₂` of colors do not depend on `b`.

The proof is `UniformPassesAux.exists_passes_sized` in UniformPasses.lean. There the bounds are kept in the
proof of the passes at a fixed temperature.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations

/-- **The passes with an explicit temperature dependence.** The statement is `LocalPassesAt q R b` for all
`b ≥ 0`, with bounds for all numbers and with `L₀ = m`. -/
def LocalPassesSized (q R : ℕ) [NeZero q] : Prop :=
  ∃ h₁ h₂ c₁ c₂ : ℕ, ∀ a : ℕ, ∃ C : ℝ, ∀ b : ℝ, 0 ≤ b → ∃ (s m N₁ N₂ : ℕ) (B : ℝ), 2 ≤ m ∧
    Real.log m ≤ C * (1 + b) ^ 4 ∧ (N₁ : ℝ) ≤ Real.exp ((m : ℝ) ^ 4) ∧ (N₂ : ℝ) ≤ Real.exp ((m : ℝ) ^ 4) ∧
    B ≤ Real.exp ((m : ℝ) ^ 4) ∧
    (a : ℝ) * Real.log m ≤ (s : ℝ) ^ (1 / 8 : ℝ) ∧ a * (1 + b) ≤ Real.log s ∧ 1 ≤ B ∧
    ∀ (L : ℕ) [NeZero L], m ≤ L → ∀ ρ : ℕ, 10 * m ≤ ρ →
      ∃ (G : Scales L R) (n : ℕ) (_ : NeZero n) (sq : Site L → Vtx n)
        (F : PassFamily q R b sq (1 / 10 ^ 30) ((m : ℝ) ^ h₁) (1 / (m : ℝ) ^ a) ((m : ℝ) ^ h₂)
          (Real.exp (-(s : ℝ) ^ (1 / 8 : ℝ))) c₁ c₂ ρ B N₁ N₂),
        G.M = 10000 ∧ G.s = s ∧ 1600 * 10000 ^ 2 * s ≤ m ∧ 2 ≤ n ∧
          (∀ H, (F.P H).D.A = G.tiltAmp H) ∧ ∀ x y, Site.dist x y ≤ (supDist (sq x) (sq y) + 1) * (4 * m)

/-- **The two passes exist with an explicit temperature dependence**, for spins of dimension `q ≥ 2` and every
range `R`. -/
theorem localPassesSized (q R : ℕ) [NeZero q] (hq : 2 ≤ q) : LocalPassesSized q R :=
  UniformPassesAux.exists_passes_sized q R hq

end LocalExpectations
