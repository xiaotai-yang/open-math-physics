import Gibbs.Physical.Zeros
import Gibbs.Decode.Occupation

/-! # A bad reading has a binary tree of failed tests -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Physical
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
namespace Gibbs.Votes
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {a b : Bool} {e : Edge} {i j n k : ℕ} {M T : Pt → Region 2}
  {X Y Λ U V A E : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
  {F H : Finset (Region 2)} {ε β δ K : ℝ}

def positions : Finset Pt := grid 1

lemma placed : c ∈ positions ↔ Rect 0 N c := by
  rw [positions,in_grid,show length 1 = N from pow_one _]

def route (n : ℕ) (M : Pt → Region 2) (c : Pt) : Pt → Region 2 :=
  fun z => M (tile (length n) c z)

def combine (F H : Finset (Region 2)) :=
  (F ×ˢ H).image fun u => u.1 ∪ u.2

def tree : ℕ → (Pt → Region 2) → Finset (Region 2)
  | 0,M => (M (0,0)).image (fun m => {m})
  | n+1,M => positions.biUnion fun c => (positions.erase c).biUnion fun d =>
      combine (tree n (route n M c)) (tree n (route n M d))

def Hit (n : ℕ) (M : Pt → Region 2) (X : Region 2) :=
  ∃ A ∈ tree n M, A ⊆ X

def Black (n : ℕ) (M : Pt → Region 2) (X : Region 2) :=
  positions.filter fun c => Hit n (route n M c) X

lemma Hit.start (h : m ∈ M (0,0)) (t : m ∈ X) : Hit 0 M X :=
  ⟨{m},mem_image.mpr ⟨m,h,rfl⟩,singleton_subset_iff.mpr t⟩

lemma Hit.pair (i : c ∈ Black n M X) (j : d ∈ Black n M X) (r : d ≠ c) :
    Hit (n+1) M X := by
  obtain ⟨h,L,l,b⟩ := mem_filter.mp i
  obtain ⟨k,Q,u,v⟩ := mem_filter.mp j
  exact ⟨L ∪ Q,mem_biUnion.mpr ⟨c,h,mem_biUnion.mpr
    ⟨d,mem_erase.mpr ⟨r,k⟩,mem_image.mpr ⟨(L,Q),mem_product.mpr ⟨l,u⟩,rfl⟩⟩⟩,union_subset b v⟩

lemma rare (h : ¬Hit (n+1) M X) : (Black n M X).card ≤ 1 :=
  card_le_one.mpr fun _ i _ j => by_contra fun e => h (Hit.pair j i e)

end Gibbs.Votes
