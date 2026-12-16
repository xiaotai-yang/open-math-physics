import Gibbs.Skew.Factors

/-! # A single change of coordinates for both factors -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Skew
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Rotation Nearest Detector
variable {d n p q k s r : ℕ} {Λ I : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L R W : Op (D.V Λ)}
  {a b c C δ ε u m : ℝ} {G : Layout d}

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]

omit [DecidableEq μ] in
lemma annihilate {X Z : Op μ} (j : Xᴴ = -X) (e : X * Z = 0) : Xᴴ * Z = 0 := by
  rw [j,Matrix.neg_mul,e,neg_zero]

lemma pull {U X Z : Op μ} (i : U ∈ unitary _) (e : X * act U Z = 0) :
    back U X * Z = 0 := by
  have h := congrArg (Triple.pull i) e
  rw [map_mul,map_zero,←Triple.turn_apply i Z,Triple.pull_turn,Triple.pull_apply] at h
  exact h

lemma push {U X Z : Op μ} (i : U ∈ unitary _) (e : X * Z = 0) :
    act U X * act U Z = 0 := by
  rw [←Triple.turn_apply i,←Triple.turn_apply i,←map_mul,e,map_zero]

lemma carry (i : W ∈ unitary _) (j : Aᴴ = -A)
    (e : A * act W (v.state Λ).mat = 0)
    (h : Tiny D x (p+q) a (back W A))
    (s : ∀ {y : Site d} {b : ℝ} {Z : Op (D.V Λ)},
      Tiny D y p b Z → Tiny D y p (b*c) (act W Z)) :
    ∃ M N : Λ → Op (D.V Λ),
      A = ∑ y, (M y)ᴴ*N y ∧
      ∀ y, Tiny D x p (factorCost p q a * w q x y.val * c) (M y) ∧
        M y * act W (v.state Λ).mat = 0 ∧
        Tiny D y.val p (1*c) (N y) ∧ N y * act W (v.state Λ).mat = 0 := by
  have t : (back W A)ᴴ * (v.state Λ).mat = 0 := by
    rw [←Triple.pull_apply i,←embed_star,Triple.pull_apply]
    exact pull i (annihilate j e)
  obtain ⟨M,N,k,r⟩ := factors h (pull i e) t
  refine ⟨fun y => act W (M y),fun y => act W (N y),?_,fun y =>
    ⟨s (r y).1,push i (r y).2.1,s (r y).2.2.1,push i (r y).2.2.2⟩⟩
  have g := congrArg (Triple.turn i) k
  rw [←Triple.pull_apply i,Triple.turn_pull] at g
  simpa only [map_sum,map_mul,embed_star,Triple.turn_apply] using g

end Gibbs.Skew
