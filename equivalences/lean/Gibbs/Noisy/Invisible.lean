import Gibbs.Noisy.Shift

/-! # Any small view of the flip is induced by a symmetry of the bulk energy -/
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
lemma compare (h : 0 ≤ x) (l : x < length k) (i : contact k b x ∈ ends k)
    (a : tape k b s₀ x = tape k b r₁ x) : output s₀ ⟨_,i⟩ = r₁ ⟨_,i⟩ := by
  have v := (choose_bits (ends_sub k) (part k b) s₀ x h l).trans a
  rw [band_bit i,band_bit i] at v
  simpa only [boolean_value,output] using congrArg boolean v

theorem invisible (h : I.card < 2^k) :
    ∃ u : Bits (square k), (model k).read u = ∅ ∧
      ∀ i ∈ I, output u i = mask k i := by
  obtain ⟨v,a,c⟩ := private_word (lt_of_le_of_lt (card_image_le
    (s := I) (f := transverse)) h) (side false)
  let V (b : Bool) := if b then encoding k true else v
  have b (b : Bool) : Word k (side b) (V b) 1 := by
    cases b
    · exact a
    exact encoded _ _
  obtain ⟨u,g,m⟩ := prescribe b
  refine ⟨u,g,?_⟩
  rintro ⟨p,z⟩ i
  rcases mem_union.mp z with r | r
  · obtain ⟨x,t,rfl⟩ := mem_image.mp r
    obtain ⟨l,h⟩ := mem_Ico.mp t
    apply compare l h
    rw [m false x l h,mask_at l h]
    exact c _ (mem_image.mpr ⟨_,i,coord z⟩)
  obtain ⟨x,t,rfl⟩ := mem_image.mp r
  obtain ⟨l,h⟩ := mem_Ico.mp t
  apply compare l h
  rw [m true x l h,mask_at l h]
  rfl

end Gibbs.Noisy
