import Gibbs.Bicolor.Sum
import Gibbs.Marked.Reference

/-! # Passing to the union of all occupied sites -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}
variable {U V P Q : Flags d} {x y : Site d}

lemma separate (h : Separated loc R L U V) :
    Separated id R L (cell U) (cell V) := by
  intro A i B j e
  have p := mem_parts.mp i
  have q := mem_parts.mp j
  obtain ⟨x,a,y,b,t⟩ := (edge_iff p.2.2.1).mp e
  obtain ⟨P,k,g⟩ := lifting p.2.2 p.1 a
  obtain ⟨Q,l,n⟩ := lifting q.2.2 q.1 b
  obtain ⟨v,u,rfl⟩ := preimage (g a)
  obtain ⟨w,m,rfl⟩ := preimage (n b)
  have s : A.card ≤ P.card := (card_le_card g).trans card_image_le
  have z : B.card ≤ Q.card := (card_le_card n).trans card_image_le
  exact h _ (mem_parts.mpr k) _ (mem_parts.mpr l) (Or.inr
    ⟨v,u,w,m,t.mono (Nat.mul_le_mul_left _ (min_le_min s z))⟩)

lemma avoids (h : Avoids loc R L U X) : Avoids id R L (cell U) X := by
  rintro ⟨A,i,v,u,y,a,k⟩
  have e := mem_parts.mp i
  obtain ⟨P,l,p⟩ := lifting e.2.2 e.1 a
  obtain ⟨w,m,rfl⟩ := preimage (p a)
  have s : A.card ≤ P.card := (card_le_card p).trans card_image_le
  exact h ⟨_,mem_parts.mpr l,_,u,_,m,k.mono (Nat.mul_le_mul_left _ s)⟩

lemma far (h : Separated loc R L U V) (i : R ≤ L) :
    Apart R (cell U) (cell V) := (separate h).remote i

lemma miss (h : Avoids loc R L U X) (i : R ≤ L) : Apart R X (cell U) := by
  intro x a y b t
  obtain ⟨C,k,u⟩ := piece (grid id R) b
  exact avoids h ⟨C,mem_parts.mpr k,x,a,y,u,
    t.mono (i.trans (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨y,u⟩)))⟩

lemma disjoint (h : Separated loc R L U V) (i : R ≤ L) :
    Disjoint (cell U) (cell V) := ((separate h).remote i).disjoint

lemma flags_disjoint (h : Separated loc R L U V) (i : R ≤ L) :
    Disjoint U V := (h.remote i).disjoint


end Gibbs.Bicolor
