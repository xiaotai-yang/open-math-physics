import Gibbs.Screen.Uniform

/-! # A geometric condition independent of the states and the boundary cut -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Screen
open Recovery Separation Remote Contraction Response
variable {d R r s m n b ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T M V P Y Z : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C K u v ε δ t : ℝ}
open Pieces

/-- Each piece only has to avoid pieces that occur after it in the list.
A single good centre in each piece suffices. -/
inductive Separated (a b N L : ℕ) (good : Site d → Prop) : List (Region d) → Prop
  | nil : Separated a b N L good []
  | cons {P l z n} (x : z ∈ P) (g : good z) (k : N ≤ n) (m : n ≤ L)
      (y : Small P (a*n)) (u : P.card ≤ a*n)
      (v : Apart (b*n) P (cover l))
      (h : Separated a b N L good l) : Separated a b N L good (P::l)

def radius (a b L : ℕ) := (a + 2*b)*L

lemma fits {a b n L : ℕ} (x : z ∈ I) (y : Small I (a*n)) (k : n ≤ L) :
    hood Λ I (2*(b*n)) ⊆ patch Λ (radius a b L) z := by
  intro q h
  obtain ⟨w,t,l,v⟩ := mem_hood.mp h
  refine near_patch.mpr ⟨w,((y z x t l).trans v).mono ?_⟩
  rw [radius,←mul_assoc,←add_mul]
  exact Nat.mul_le_mul_left _ k

lemma gap (v : Apart s I Y) (Λ : Region d) : Disjoint (hood Λ I s) Y := by
  refine disjoint_left.mpr fun y h a => ?_
  obtain ⟨_,x,u,l⟩ := mem_hood.mp h
  exact v x u y a l

end Gibbs.Screen
