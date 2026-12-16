import Gibbs.Votes.Recovery

/-! # Witnesses from distinct children use disjoint defect coordinates -/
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

def Separate (n : ℕ) (M : Pt → Region 2) :=
  ∀ c, Rect 0 (length n) c → ∀ d, Rect 0 (length n) d →
    ∀ x ∈ M c, x ∈ M d → c = d

lemma child_site (j : c ∈ positions) (i : Rect 0 (length n) z) :
    Rect 0 (length (n+1)) (tile (length n) c z) := by
  rw [next];exact sub _ i (placed.mp j)

lemma Separate.step (a : Separate (n+1) M) (i : c ∈ positions) : Separate n (route n M c) := by
  intro d j e l m u v
  have t := congrArg (spot (length n)) (a _ (child_site i j) _ (child_site i l) m u v)
  rwa [local_at _ j,local_at _ l] at t

lemma pair_mem : A ∈ combine F H ↔ ∃ U ∈ F, ∃ V ∈ H, A = U ∪ V := by
  constructor
  · intro i
    obtain ⟨⟨u,v⟩,j,rfl⟩ := mem_image.mp i
    exact ⟨u,(mem_product.mp j).1,v,(mem_product.mp j).2,rfl⟩
  rintro ⟨u,p,v,q,rfl⟩
  exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨p,q⟩,rfl⟩

lemma leaves (i : A ∈ tree n M) (q : m ∈ A) :
    ∃ z, Rect 0 (length n) z ∧ m ∈ M z := by
  induction n generalizing M A with
  | zero =>
    obtain ⟨x,v,rfl⟩ := mem_image.mp i
    rw [mem_singleton.mp q]
    exact ⟨_,by rw [len_zero];unfold Rect;dsimp;omega,v⟩
  | succ n ih =>
    obtain ⟨c,j,r⟩ := mem_biUnion.mp i
    obtain ⟨d,h,t⟩ := mem_biUnion.mp r
    obtain ⟨U,u,V,v,rfl⟩ := pair_mem.mp t
    rcases mem_union.mp q with k|k
    · obtain ⟨z,i,m⟩ := ih u k
      exact ⟨_,child_site j i,m⟩
    · obtain ⟨z,i,m⟩ := ih v k
      exact ⟨_,child_site (mem_erase.mp h).2 i,m⟩

lemma separate_pieces (a : Separate (n+1) M) (i : c ∈ positions) (j : d ∈ positions.erase c)
    (h : U ∈ tree n (route n M c)) (k : V ∈ tree n (route n M d)) : Disjoint U V := by
  apply disjoint_left.mpr
  intro x f g
  obtain ⟨z,l,r⟩ := leaves h f
  obtain ⟨y,b,s⟩ := leaves k g
  obtain ⟨q,m⟩ := mem_erase.mp j
  have t := congrArg (block (length n)) (a _ (child_site i l) _ (child_site m b) x r s)
  rw [home _ l,home _ b] at t
  exact q t.symm

end Gibbs.Votes
