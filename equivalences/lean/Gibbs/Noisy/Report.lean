import Gibbs.Noisy.Lines

/-! # The reported terminal words agree except for a small error -/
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

def output (s : Bits (square k)) := selectBits (ends_sub k) s

def report (s : Bits (square k)) (v : Bits (ends k)) := output s ⊻ v

lemma reported (s : Bits (square k)) (v : Bits (ends k)) (b : Bool) :
    reading k b (report s v) = Tiles.read k plain (field s + field v) (side b) := by
  have j := choose_bits (ends_sub k) (part k b) s
  rw [report,reading,add_tape,Tiles.read,Terminals.tag]
  apply On.read
  intro x l r
  exact congrArg (· + tape k b v x) (j x l r)

lemma clean (s : Bits (square k)) (v : Bits (ends k)) :
    Votes.clean k faults (touched k) ((model k).read s) ((rawCode _).read v)
      plain wire (field s + field v) := by
  intro c i h a
  have e : ports (field s + field v) c = ports (field s) c + ports (field v) c := rfl
  rw [e,still a,add_zero]
  exact valid s i h

lemma agree (h : ¬Hit k faults ((model k).read s₀))
    (v : ¬Hit k (touched k) ((rawCode _).read r₁)) : Equal k (report s₀ r₁) := by
  rw [Equal,reported,reported]
  exact channel.mp ((clean _ _).recover h v)

lemma noise_error (t : Strong K) (k : ℕ) :
    losses k (touched k) (rawCode (ends k)) (Real.exp (-K)) ≤
      (1/64)*Decode.total (rawCode (ends k)) (Real.exp (-K)) :=
  reliable t.2 (separates _) (few _) _

end Gibbs.Noisy
