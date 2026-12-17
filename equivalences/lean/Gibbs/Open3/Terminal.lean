import Gibbs.Open3.ShortRepair

/-! # The final step when both lists consist of large clusters -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity Gibbs.Bicolor Gibbs.Open3
open scoped Classical symmDiff
namespace Gibbs.Gluing
variable {d k a c R L n : ℕ} {Λ A B C D X Y F G : Region d}
  {P Q U V : Finset (Region d)} {Z : Code Λ} {s t u : Bits Λ}

def Large (n : ℕ) (P : Finset (Region d)) := ∀ C ∈ P, n < C.card

lemma Cut.wide (p : Cut Z k a R c L P Q X Y) (u : Large n P) (v : Large n Q) :
    Apart (2*c*(n+1)) (flat P) (flat Q) := by
  intro x i y j e
  obtain ⟨A,m,f⟩ := mem_flat.mp i
  obtain ⟨B,l,g⟩ := mem_flat.mp j
  exact p.apart _ m _ l (Or.inr ⟨x,f,y,g,e.mono (Nat.mul_le_mul
    (by have := p.sizes.far; omega) (le_min (u _ m) (v _ l)))⟩)

lemma Side.wide (p : Side Λ k a R c P X Y) (u : Large n P) :
    Apart (2*c*(n+1)) (flat P) Y := by
  intro x i y j e
  obtain ⟨A,m,f⟩ := mem_flat.mp i
  exact p.escape _ m _ f _ j (e.mono (Nat.mul_le_mul_left _ (u _ m)))

lemma Cut.unseen (p : Cut Z k a R c L P Q X Y) (u : Large n P) (v : Large n Q)
    (f : F ⊆ flat P) :
    Disjoint (hood Λ F (c*n)) (viewAt Λ Q Y k) := by
  have := p.sizes.room
  have := p.sizes.reach
  have := p.sizes.margin
  have i : c*n + k ≤ 2*c*(n+1) := by rw [Nat.mul_succ, mul_assoc]; omega
  have h : Disjoint (hood Λ (flat P) (c*n)) (viewAt Λ Q Y k) :=
    disjoint_union_right.mpr ⟨dismiss (p.wide u v) i,
      Gluing.disjoint (p.left.wide u) (by omega)⟩
  refine h.mono_left ?_
  intro x j
  obtain ⟨l,y,t,w⟩ := mem_hood.mp j
  exact mem_hood.mpr ⟨l,y,f t,w⟩

lemma Cut.wide_views (p : Cut Z k a R c L P Q X Y) (u : Large n P) (v : Large n Q)
    (h : Apart a X Y) : Apart a (viewAt Λ P X k) (viewAt Λ Q Y k) := by
  have := p.sizes.room
  have := p.sizes.reach
  have := p.sizes.margin
  have i : k+a+k ≤ 2*c*(n+1) := by rw [Nat.mul_succ]; omega
  intro x ix y iy e
  rcases mem_union.mp ix with r|r <;> rcases mem_union.mp iy with s|s
  · obtain ⟨_,z,l,o⟩ := mem_hood.mp r
    obtain ⟨_,w,m,t⟩ := mem_hood.mp s
    exact p.wide u v _ l _ m (((o.trans e).trans t.symm).mono i)
  · obtain ⟨_,z,l,o⟩ := mem_hood.mp r
    exact p.left.wide u _ l _ s ((o.trans e).mono (by omega))
  · obtain ⟨_,z,l,o⟩ := mem_hood.mp s
    exact p.right.wide v _ l _ r ((o.trans e.symm).mono (by omega))
  · exact h _ r _ s e

/-- The second alternative only needs a tube of bounded diameter.
It applies to the two-completion average without a ground splitting law. -/
def EndCondition (Z : Code Λ) (a L n : ℕ) (P Q : Finset (Region d)) (X Y : Region d) :=
  Ground Z a ∧ Apart a X Y ∨
    X = ∅ ∧ Y = ∅ ∧ Small (flat P ∪ flat Q) (L*(n+1))

lemma EndCondition.flip (b : EndCondition Z a L n P Q X Y) :
    EndCondition Z a L n Q P Y X := by
  rcases b with ⟨f,h⟩|⟨r,s,e⟩
  · exact Or.inl ⟨f,fun _ i _ j k => h _ j _ i k.symm⟩
  exact Or.inr ⟨s,r,by rw [union_comm]; exact e⟩

lemma EndCondition.shrink (b : EndCondition Z a L n P Q X Y) (w : U ⊆ P) (t : V ⊆ Q) :
    EndCondition Z a L n U V X Y := by
  rcases b with h|⟨r,s,e⟩
  · exact Or.inl h
  have i : ∀ {I J : Finset (Region d)}, I ⊆ J → flat I ⊆ flat J := by
    intro I J l x j
    obtain ⟨C,z,q⟩ := mem_flat.mp j
    exact mem_flat.mpr ⟨C,l z,q⟩
  have h := union_subset_union (i w) (i t)
  exact Or.inr ⟨r,s,fun _ f _ g => e _ (h f) _ (h g)⟩

lemma Cut.last_ground (p : Cut Z k a R c L P Q X Y) (u : Large n P) (v : Large n Q)
    (b : EndCondition Z a L n P Q X Y) :
    CanSplit Z ∅ ∅ (viewAt Λ P X k) (viewAt Λ Q Y k) := by
  rcases b with ⟨h,i⟩|⟨rfl,rfl,e⟩
  · exact h _ (window_sub p.left.inside) _ (window_sub p.right.inside) (p.wide_views u v i)
  rcases (flat P).eq_empty_or_nonempty with h|⟨x,i⟩
  · have t : viewAt Λ P ∅ k = ∅ := by simp [viewAt,window,h,hood]
    rw [t]
    intro s j
    exact ⟨s,by simpa using j,fun _ l => (notMem_empty _ l).elim,fun _ _ => rfl⟩
  rcases (flat Q).eq_empty_or_nonempty with h|⟨y,j⟩
  · have t : viewAt Λ Q ∅ k = ∅ := by simp [viewAt,window,h,hood]
    rw [t]
    exact fun _ _ => ⟨Parity.zeros _,Z.zero,fun _ _ => rfl,fun _ l => (notMem_empty _ l).elim⟩
  obtain ⟨A,m,f⟩ := mem_flat.mp i
  obtain ⟨B,l,g⟩ := mem_flat.mp j
  exact (p.apart _ m _ l (Or.inr ⟨x,f,y,g,(e x (mem_union_left _ i) y
    (mem_union_right _ j)).mono (Nat.mul_le_mul_left _ (le_min (u _ m) (v _ l)))⟩)).elim

lemma Cut.last_split (p : Cut Z k a R c L P Q X Y) (u : Large n P) (v : Large n Q)
    (b : EndCondition Z a L n P Q X Y)
    (f : F ⊆ flat P) (g : G ⊆ flat Q) (r : Light Z (grid id R) c n F)
    (s : Light Z (grid id R) c n G) :
    CanSplit Z F G (viewAt Λ P X k) (viewAt Λ Q Y k) := by
  obtain ⟨x,l,o⟩ := r.rep
  obtain ⟨y,m,w⟩ := s.rep
  exact split_by_reps (p.last_ground u v b) l m (o.avoid (p.unseen u v f))
    (w.avoid (p.flip.unseen v u g)) (p.across.mono f g)

end Gibbs.Gluing
