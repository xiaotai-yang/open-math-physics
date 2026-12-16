import Gibbs.Noisy.Count

/-! # A uniform weak field neighborhood for the exposed reports is impossible -/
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
theorem obstruction (t : Strong K) (p : 0 < δ)
    (y : ∀ k, ∀ r : Bits (ends k), Fields.Safe (weights k K) (mismatch r) K δ) :
    False := by
  obtain ⟨C,q,h,i,j,v⟩ := Fields.comparison t.1.1 p
  obtain ⟨k,b⟩ := threshold i j h K
  obtain ⟨r,g⟩ := separation t k
  have d := v.ratio t.1.1 p (by positivity) (moments r K)
    ((y k r).uniform p) ((y k (r ⊻ mask k)).uniform p)
    (price_pos _ t.2.pos) h.le i b
  rw [as_fields,as_fields] at d
  exact g.not_ge d

end Gibbs.Noisy
