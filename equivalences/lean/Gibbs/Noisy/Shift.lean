import Gibbs.Noisy.Distribution

/-! # A fixed logical flip on the top terminal -/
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
def transverse (i : ↥(ends k)) := (i.val 0 - 1) / scale

lemma coord (m : contact k b x ∈ ends k) : transverse ⟨_,m⟩ = x := by
  have e : contact k b x 0 = scale*x+1 := pin_high (rim (length k) (side b) x)
  simp only [transverse,e,add_sub_cancel_right,Int.mul_ediv_cancel_left _ positive.ne']

def mask (k : ℕ) : Bits (ends k) := fun i =>
  if i.val 1 = 0 then false else boolean (encoding k true (transverse i))

lemma mask_at (j : 0 ≤ x) (l : x < length k) (b : Bool) :
    tape k b (mask k) x = if b then encoding k true x else 0 := by
  have u := access b j l
  rw [band_bit (part k b u),mask,coord]
  simp only [heights u]
  have v := width_grows k
  cases b
  · simp [value]
  simp [show width k ≠ 0 by omega,value_boolean]

lemma flips (h : Equal k r₁) : ¬Equal k (r₁ ⊻ mask k) := by
  have y : Word k (side true) (tape k true (mask k)) 1 :=
    (encoded _ _).change (fun _ i j => (mask_at i j true).symm)
  have a : reading k false (r₁ ⊻ mask k) = reading k false r₁ := by
    rw [reading,add_tape,reading]
    apply On.read
    intro x i l
    simp [mask_at i l]
  rw [Equal,a,translated y,h]
  simp

end Gibbs.Noisy
