import Gibbs.Terminals.Counterexample

/-! # A second binary code for independent errors on the terminal bits -/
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

def ones (s : Bits Λ) := (univ.filter fun i => s i).image Subtype.val
def rawCode (Λ : Region 2) : Code Λ where
  cells := Λ
  inside := Subset.refl _
  read := ones
  sub s := by
    intro m j
    obtain ⟨i,_,rfl⟩ := mem_image.mp j
    exact i.property
  plus s v := by
    ext m
    by_cases h : m ∈ Λ
    · have t (s : Bits Λ) : m ∈ ones s ↔ s ⟨m,h⟩ = true := by
        simp [ones,h]
      rw [mem_symmDiff,t,t,t,at_add]
      cases s ⟨m,h⟩ <;> cases v ⟨m,h⟩ <;> decide
    have y (s : Bits Λ) : m ∉ ones s := by
      intro j
      obtain ⟨i,_,rfl⟩ := mem_image.mp j
      exact h i.property
    simp [mem_symmDiff,y]

lemma raw_read (s : Bits Λ) (h : m ∈ Λ) :
    m ∈ (rawCode Λ).read s ↔ s ⟨m,h⟩ = true := by simp [rawCode,ones,h]
lemma raw_count (s : Bits Λ) :
    ((rawCode Λ).read s).card = (univ.filter fun i => s i).card :=
  card_image_of_injective _ Subtype.val_injective

def touched (k : ℕ) (c : Pt) : Region 2 :=
  (univ.image fun p => pin (tap c p)) ∩ ends k

lemma few (k : ℕ) : capacity k (touched k) Votes.limit := by
  intro c _
  exact (card_le_card inter_subset_left).trans
    (card_image_le.trans (by rw [card_univ,show Fintype.card Dir = 4 by decide]
                             exact Nat.le_add_left _ _))

end Gibbs.Noisy
