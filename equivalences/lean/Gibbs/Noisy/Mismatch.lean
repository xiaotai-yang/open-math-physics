import Gibbs.Noisy.Separation
import Gibbs.Fields.Neighborhood

/-! # The noisy law as a collection of partition functions -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Physical
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
open Gibbs.Words Gibbs.Votes
open Gibbs.Terminals
namespace Gibbs.Noisy
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => Gibbs.Parity.combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {a b : Bool} {e : Edge} {i j n k : ℕ} {M T : Pt → Region 2}
  {X Y Λ U V A E : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
  {F H : Finset (Region 2)} {ε β δ K : ℝ}
variable {x t : ℤ} {v₀ : Tape} {s₀ t₀ : Bits (square k)}
variable {r₁ r₂ : Bits (ends k)} {I J : Finset ↥(ends k)}
open Gibbs.Decode hiding total
variable {C q₀ : ℝ}
def mismatch (r : Bits (ends k)) (s : Bits (square k)) (i : ↥(ends k)) :=
  (output s ⊻ r) i

def weights (k : ℕ) (K : ℝ) := price (model k) (Real.exp (-K))

lemma as_fields (r : Bits (ends k)) (K : ℝ) :
    Fields.prob (weights k K) (mismatch r) univ (Real.exp (-K)) = law (Real.exp (-K)) r := by
  simp only [Fields.prob,law,joint,weights,price,raw_count,mismatch]
  rfl

lemma preserved (h : (model k).read t₀ = ∅) (s : Bits (square k)) :
    weights k K (s ⊻ t₀) = weights k K s := by
  have v : (model k).read (s ⊻ t₀) = (model k).read s :=
    ((model k).plus _ _).trans (by rw [h]; exact symmDiff_bot _)
  simp only [weights,price,v]

lemma translate (s u : Bits (square k)) (i : ↥(ends k)) (a : output u i = mask k i)
    (r : Bits (ends k)) : mismatch (r ⊻ mask k) (s ⊻ u) i = mismatch r s i := by
  have e : output (s ⊻ u) i = (output s i ^^ output u i) := rfl
  rw [mismatch,mismatch,at_add,e,a,at_add,at_add]
  cases output s i <;> cases mask k i <;> cases r i <;> decide

theorem moments (r : Bits (ends k)) (K : ℝ) :
    Fields.Same (weights k K) (mismatch r) (mismatch (r ⊻ mask k)) (2^k) := by
  apply Fields.same_of_symmetry
  intro S h
  obtain ⟨u,a,i⟩ := invisible h
  exact ⟨Signals.shift u,fun s => ⟨preserved a s,fun j t => translate s u j (i j t) r⟩⟩

end Gibbs.Noisy
