import Gibbs.Dilute.Copies

/-! # Cancellation whenever no component reaches both tests -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}
variable {X Y : α → Prop} {w : Finset α → ℝ} {a b c : Finset α → ℂ}

open scoped Classical
def Reaches (X : α → Prop) (T : Finset α) := ∃ x ∈ T, X x

def Joined (G : Graph α) (X Y : α → Prop) (T : Finset α) :=
  ∃ C, Piece G T C ∧ Reaches X C ∧ Reaches Y C

omit [DecidableEq α] in
lemma Reaches.mono (a : Reaches X T) (i : T ⊆ S) : Reaches X S := by
  obtain ⟨y,j,h⟩ := a
  exact ⟨y,i j,h⟩

theorem separate (h : ¬ Joined G X Y S) :
    ∃ A B, A ∪ B = S ∧ Remote G A B ∧ ¬ Reaches X B ∧ ¬ Reaches Y A := by
  let A := S.filter fun x => ∃ C, Piece G S C ∧ x ∈ C ∧ Reaches X C
  have u : A ⊆ S := filter_subset _ _
  have k : Closed G S A := by
    intro x i y j e
    obtain ⟨_,C,t,l,r⟩ := mem_filter.mp i
    exact mem_filter.mpr ⟨j,C,t,t.2.1 x l y j e,r⟩
  refine ⟨A,S \ A,union_sdiff_of_subset u,k.remote,?_,?_⟩
  · rintro ⟨x,i,z⟩
    obtain ⟨j,w⟩ := mem_sdiff.mp i
    obtain ⟨C,t,l⟩ := piece G j
    exact w (mem_filter.mpr ⟨j,C,t,l,x,l,z⟩)
  · rintro ⟨x,i,z⟩
    obtain ⟨_,C,t,l,r⟩ := mem_filter.mp i
    exact h ⟨C,t,r,x,l,z⟩

def cx (w : Finset α → ℝ) (U : Finset α) : ℂ := w U

structure Tests (G : Graph α) (S : Finset α) (X Y : α → Prop)
    (w : Finset α → ℝ) (a b c : Finset α → ℂ) : Prop where
  positive : Positive S w
  factors : Factors G S w
  first : Dom S a w
  second : Dom S b w
  joint : Dom S c w
  cut : ∀ U ⊆ S, ∀ V ⊆ S, Remote G U V → ¬ Reaches X V → ¬ Reaches Y U →
    c (U ∪ V) = a U * b V ∧ a (U ∪ V) = a U * cx w V ∧ b (U ∪ V) = cx w U * b V

lemma Tests.cancel (h : Tests G S X Y w a b c) (u : T ⊆ S) (j : ¬ Joined G X Y T) :
    fuse c (cx w) T = fuse a b T := by
  obtain ⟨D,E,rfl,d,l,r⟩ := separate j
  have g : Factors G S (cx w) := by
    intro P i Q k v
    simp only [cx,h.factors _ i _ k v,Complex.ofReal_mul]
  apply Z_injective
  intro U t
  let L := U ∩ D
  let R := U ∩ E
  have e : L ∪ R = U := cut_join t
  have v : L ⊆ S := inter_subset_left.trans (t.trans u)
  have p : R ⊆ S := inter_subset_left.trans (t.trans u)
  have k : Remote G L R := d.shrink inter_subset_right inter_subset_right
  have cuts (H : Finset α) (i : H ⊆ L) (W : Finset α) (m : W ⊆ R) :=
    h.cut H (i.trans v) W (m.trans p) (k.shrink i m)
      (fun q => l (q.mono (m.trans inter_subset_right)))
      (fun q => r (q.mono (i.trans inter_subset_right)))
  rw [← e,Z_fuse,Z_fuse,g.sum L v R p k,Z_mul (w := c) (u := a) (v := b) k.disjoint
    (fun H i W m => (cuts H i W m).1), Z_mul (w := a) (u := a) (v := cx w) k.disjoint
    (fun H i W m => (cuts H i W m).2.1), Z_mul (w := b) (u := cx w) (v := b) k.disjoint
    (fun H i W m => (cuts H i W m).2.2)]
  ring


end Gibbs.Dilute
