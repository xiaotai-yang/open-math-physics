import Gibbs.Direction.Corner

/-! # Unconjugating prepared inputs and letters -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Direction
open Register Purity Alignment Double Remote Direct Sandwich CompactChange
open Rotation FinitePatch Binning Reduction
open Feedback Weight Expansion

variable {d n m s k p q t : ℕ} {c C ε δ r b a z : ℝ} {F : Family d} {H : Sample d}
  {x y : Site d} {G : Layout d} {B : Bins r ε}
  {w : Vacuum (plus G)} {W : Op (Block H × G.V H.sites)} {T : State (G.V H.sites)}
  {M : ListCoeff H G} {Z : Joint H G} {A : Op (Block H)} {i : H.sites}


lemma undo {μ : Type} [Fintype μ] [DecidableEq μ] {U : Op μ}
    (h : U ∈ unitary _) (A : Op μ) : act U (back U A) = A := by
  have g : U * Uᴴ = 1 := h.2
  rw [act,back,←Matrix.mul_assoc,←Matrix.mul_assoc,g,one_mul,Matrix.mul_assoc,g,mul_one]

lemma translated_back (f : Ready w W T C c) (A : Op (Block H)) :
    act W (translated W A) = leftOp _ (G.V H.sites) A :=
  undo f.unit _

lemma hit (f : Ready w W T C c) (h : Z * ((reference H).mat ⊗ₖ T.mat) = 0) :
    back W Z * vacuum H w = 0 := by
  have g : W ∈ unitary _ := f.unit
  have u : act W (vacuum H w) = (reference H).mat ⊗ₖ T.mat := f.out
  have k : act W (back W Z * vacuum H w) = 0 := by
    rw [act_prod g,undo g,u]
    exact h
  rw [←undo_act g (back W Z * vacuum H w), k,back,Matrix.mul_zero,Matrix.zero_mul]

lemma recovery (f : Ready w W T C c) (L : Joint H G) (Y : Op (Block H))
    (k : back W Z * Reduction.input W T Y = L * Reduction.input W T Y) :
    Z * (Y ⊗ₖ T.mat) = act W L * (Y ⊗ₖ T.mat) := by
  have g : W ∈ unitary _ := f.unit
  have t := congrArg (act W) k
  rwa [act_prod g,act_prod g,Reduction.input,undo g,undo g] at t

end Gibbs.Direction
