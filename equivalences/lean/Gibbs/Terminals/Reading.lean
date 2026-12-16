import Gibbs.Terminals.Rows

/-! # Reading a terminal depends only on the spins in its row -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Physical
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
open Gibbs.Words Gibbs.Votes
namespace Gibbs.Terminals
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => Gibbs.Parity.combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {a b : Bool} {e : Edge} {i j n k : ℕ} {M T : Pt → Region 2}
  {X Y Λ U V A E : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
  {F H : Finset (Region 2)} {ε β δ K : ℝ}
variable {x t : ℤ} {v₀ : Tape} {s₀ t₀ : Bits (square k)}

def tape (k : ℕ) (b : Bool) (s : Bits Λ) := border (length k) (field s) (side b)
def reading (k : ℕ) (b : Bool) (s : Bits Λ) := Words.read k (side b) (tape k b s)
def Equal (k : ℕ) (s : Bits Λ) := reading k false s = reading k true s

lemma band_bit (i : contact k b x ∈ Λ) (s : Bits Λ) : tape k b s x = value (s ⟨_,i⟩) :=
  field_at s i

lemma choose_bits (l : X ⊆ Λ) (i : band k b ⊆ X) (s : Bits Λ) :
    On (length k) (tape k b (selectBits l s)) (tape k b s) := by
  intro x j h
  rw [band_bit (i (access b j h)),band_bit (l (i (access b j h)))]
  rfl

lemma reading_sel (l : X ⊆ Λ) (i : band k b ⊆ X) (s : Bits Λ) :
    reading k b (selectBits l s) = reading k b s := (choose_bits l i s).read _

lemma add_tape (k : ℕ) (b : Bool) (s v : Bits Λ) :
    tape k b (s ⊻ v) = tape k b s + tape k b v := by
  funext x
  simp only [tape,border,field,at_add,value_xor,Pi.add_apply]
  split <;> simp

lemma translated (h : Word k (side b) (tape k b v) 1) (s : Bits Λ) :
    reading k b (s ⊻ v) = reading k b s + 1 := by
  rw [reading,add_tape,h.shift];rfl

lemma via_ports (k : ℕ) (b : Bool) (s : Bits Λ) :
    Tiles.read k plain (field s) (side b) = reading k b s := by
  rw [Tiles.read,tag];rfl

lemma faithful (s : Bits (square k)) (h : ¬Hit k faults ((model k).read s)) : Equal k s := by
  have c : clean k faults faults ((model k).read s) ((model k).read s) plain wire (field s) :=
    fun _ i j _ => valid s i j
  rw [Equal,← via_ports,← via_ports]
  exact channel.mp (c.recover h h)

end Gibbs.Terminals
