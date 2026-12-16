import Gibbs.Circuit.Filling

/-! # An observed or faulty cell intersects only a few tracks -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks
open scoped Classical
namespace Gibbs.Circuit
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {e : Edge}
  {j t : Test} {s u : Source} {w : Style} {a : Assignment} {f : Canvas}
variable {o : Test → 𝔹}

variable {D : Finset Pt}
def listed (α : Type) [Fintype α] : {S : Finset α // ∀ a, a ∈ S} :=
  Classical.choice (show Nonempty {S : Finset α // ∀ a, a ∈ S} from
    ⟨⟨univ,fun _ => mem_univ _⟩⟩)
def mark (w : Style) (D : Finset Pt) :=
  (listed Source).val.filter fun s => ∃ c ∈ D, c.1 = pos w s ∨ c.2 = pos w s
def meets (c : Pt) :=
  (listed Test).val.filter fun t => col t ≤ c.1 ∧ c.1 ≤ col t+4
def disturbed (D : Finset Pt) := D.biUnion meets
def spoiled (w : Style) (D : Finset Pt) :=
  (mark w D).biUnion affected ∪ (disturbed D).biUnion rows

lemma marked (i : c ∈ D) (l : Feed w s (tap c p)) : s ∈ mark w D :=
  mem_filter.mpr ⟨(listed Source).property _,_,i,l.stripe⟩

lemma mark_count (w : Style) (D : Finset Pt) : (mark w D).card ≤ 2*D.card := by
  have e : (mark w D).image (pos w) ⊆ D.image Prod.fst ∪ D.image Prod.snd := by
    intro a i
    obtain ⟨s,m,rfl⟩ := mem_image.mp i
    obtain ⟨c,k,h⟩ := (mem_filter.mp m).2
    exact mem_union.mpr (h.imp (fun n => mem_image.mpr ⟨c,k,n⟩) (fun n => mem_image.mpr ⟨c,k,n⟩))
  have o := (card_le_card e).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [card_image_of_injective _ (fun _ _ h => same_pos h)] at o
  rwa [two_mul]

lemma meet_count (c : Pt) : (meets c).card ≤ 1 := by
  apply card_le_one.mpr
  intro t i j o
  obtain ⟨_,u,v⟩ := mem_filter.mp i
  obtain ⟨_,l,r⟩ := mem_filter.mp o
  exact different (u.trans r) (l.trans v)

lemma disturbed_count (D : Finset Pt) : (disturbed D).card ≤ D.card := by
  simpa using card_biUnion_le_card_mul D meets 1 (fun c _ => meet_count c)

lemma spoiled_count (w : Style) (l : D.card ≤ 4) : (spoiled w D).card < 32 := by
  have h := card_biUnion_le_card_mul (mark w D) affected 2 (fun _ _ => affected_small _)
  have j := card_biUnion_le_card_mul (disturbed D) rows 2 (fun _ _ => rows_small _)
  have := mark_count w D
  have := disturbed_count D
  apply lt_of_le_of_lt (card_union_le _ _)
  omega


end Gibbs.Circuit
