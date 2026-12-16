import Gibbs.Votes.Leaves

/-! # Count binary witnesses using the same recursion as their size -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Physical
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
namespace Gibbs.Votes
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => Gibbs.Parity.combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {a b : Bool} {e : Edge} {i j n k : ℕ} {M T : Pt → Region 2}
  {X Y Λ U V A E : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
  {F H : Finset (Region 2)} {ε β δ K : ℝ}

theorem tree_size (a : Separate n M) (i : A ∈ tree n M) : A.card = 2^n := by
  induction n generalizing M A with
  | zero =>
    obtain ⟨x,_,rfl⟩ := mem_image.mp i
    rw [card_singleton,pow_zero]
  | succ n ih =>
    obtain ⟨c,j,r⟩ := mem_biUnion.mp i
    obtain ⟨d,h,t⟩ := mem_biUnion.mp r
    obtain ⟨U,u,V,v,rfl⟩ := pair_mem.mp t
    rw [card_union_of_disjoint (separate_pieces a j h u v),
      ih (a.step j) u,ih (a.step (mem_erase.mp h).2) v,pow_succ,mul_two]

def cost : ℕ → ℕ → ℕ
  | 0,r => r
  | n+1,r => positions.card * (positions.card * (cost n r * cost n r))

def capacity (n : ℕ) (M : Pt → Region 2) (k : ℕ) :=
  ∀ z, Rect 0 (length n) z → (M z).card ≤ k

theorem tree_count (a : capacity n M k) : (tree n M).card ≤ cost n k := by
  induction n generalizing M with
  | zero =>
    rw [cost,tree]
    exact card_image_le.trans (a _ (by rw [len_zero];unfold Rect;dsimp;omega))
  | succ n ih =>
    have h (c : Pt) (i : c ∈ positions) : (tree n (route n M c)).card ≤ cost n k :=
      ih fun _ h => a _ (child_site i h)
    rw [tree,cost]
    apply card_biUnion_le_card_mul
    intro c i
    apply le_trans _ (Nat.mul_le_mul_right _ (card_erase_le (a := c)))
    apply card_biUnion_le_card_mul
    intro d j
    unfold combine
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul (h _ i) (h _ (mem_erase.mp j).2)

end Gibbs.Votes
