import Magnets.Load.Bundles

/-! # Rooted connected sets with an odd number of vertices

Every nontrivial such set can be split into a smaller rooted set and
two more vertices, each attached to the vertices already reached.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

namespace Chiral
variable {ι : Type} [DecidableEq ι] {G G' : ι → ι → Prop} {S T U : Finset ι} {i j k : ι}
  {n : ℕ}

def Rooted (G : ι → ι → Prop) (i : ι) (U : Finset ι) :=
  ∀ p : ι → Prop, p i → (∀ x ∈ U, ∀ y ∈ U, p x → G x y → p y) → ∀ x ∈ U, p x

def frontier (G : ι → ι → Prop) (S : Finset ι) (i : ι) :=
  ∃ j ∈ S, G j i

lemma Rooted.next (p : Rooted G i U) (r : i ∈ S) (t : S ⊆ U) (u : S ≠ U) :
    ∃ j ∈ U, j ∉ S ∧ frontier G S j := by
  by_contra! v
  refine u (Subset.antisymm t fun x h => p (· ∈ S) r ?_ x h)
  intro y _ z m k g
  by_contra e
  exact v z m e ⟨y,k,g⟩

omit [DecidableEq ι] in
lemma Rooted.single (i : ι) (G : ι → ι → Prop) : Rooted G i {i} :=
  fun _ q _ _ m => (mem_singleton.mp m).symm ▸ q

lemma Rooted.more (p : Rooted G i U) (m : frontier G U j) : Rooted G i (insert j U) := by
  intro q a l
  have t := p q a (fun x u y v => l x (mem_insert_of_mem u) y (mem_insert_of_mem v))
  obtain ⟨y,k,h⟩ := m
  intro x u
  rcases mem_insert.mp u with rfl|v
  · exact l _ (mem_insert_of_mem k) _ (mem_insert_self ..) (t _ k) h
  exact t x v

inductive Tract (G : ι → ι → Prop) (i : ι) : Finset ι → Prop
  | single : Tract G i {i}
  | pair {S : Finset ι} {a b : ι} (t : Tract G i S)
      (j : a ∉ S) (k : b ∉ insert a S)
      (u : frontier G S a) (v : frontier G (insert a S) b) :
      Tract G i (insert b (insert a S))

lemma Tract.root (p : Tract G i U) : i ∈ U := by
  induction p with
  | single => exact mem_singleton_self _
  | pair _ _ _ _ _ p => exact mem_insert_of_mem (mem_insert_of_mem p)

lemma Tract.connected (p : Tract G i U) : Rooted G i U := by
  induction p with
  | single => exact Rooted.single _ _
  | pair _ _ _ a b p => exact (p.more a).more b

lemma Rooted.grow (p : Rooted G i U) (q : Odd U.card)
    {S : Finset ι} (s : Tract G i S) (t : S ⊆ U) (o : Odd S.card) : Tract G i U := by
  by_cases h : S = U
  · exact h ▸ s
  obtain ⟨a,g,j,u⟩ := p.next s.root t h
  have b := insert_subset g t
  have f := card_insert_of_notMem j
  have d : insert a S ≠ U := by
    intro e
    rw [e] at f
    obtain ⟨_,z⟩ := q
    obtain ⟨_,l⟩ := o
    omega
  obtain ⟨w,y,k,v⟩ := p.next (mem_insert_of_mem s.root) b d
  have e := card_insert_of_notMem k
  apply Rooted.grow p q (s.pair j k u v) (insert_subset y b)
  obtain ⟨m,z⟩ := o
  exact ⟨m+1,by omega⟩
termination_by U.card - S.card
decreasing_by
  have m := card_le_card (insert_subset y b)
  omega

lemma Rooted.tract (p : Rooted G i U) (q : Odd U.card) (j : i ∈ U) : Tract G i U :=
  p.grow q .single (singleton_subset_iff.mpr j) (by simp)

end Chiral
end Magnets
