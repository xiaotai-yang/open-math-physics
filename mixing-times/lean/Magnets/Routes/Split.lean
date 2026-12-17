import Magnets.Routes.Chain

/-! # Splitting the last two vertices while keeping the original root -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

namespace Chiral
variable {ι : Type} [DecidableEq ι] {G G' : ι → ι → Prop} {S T U : Finset ι} {i j k : ι}
  {n : ℕ}

def stub (i : ι) (R : Finset ι) (k : ι) := if k=i then R else {k}

def allows (U : ι → Finset ι) (G : ι → ι → Prop) (x y : ι) :=
  ∃ a ∈ U x, ∃ b ∈ U y, G a b

structure Split (G : ι → ι → Prop) (i : ι) (U : Finset ι) (n : ℕ)
    (S R : Finset ι) : Prop where
  sub : S ⊆ U
  root : i ∈ S
  cover : U ⊆ S ∪ R
  rest : R ⊆ U
  overlap : ∀ j ∈ S, j ∈ R → j=i
  tract : Tract G i R
  small : R.card ≤ n+1
  form : S = {i} ∨ ∃ a b, ∃ m : Bool, i ≠ a ∧ i ≠ b ∧ a ≠ b ∧ S = {i,a,b} ∧
    allows (stub i R) G i a ∧ allows (stub i R) G (if m then i else a) b

lemma allow_left (h : i ≠ j) (q : frontier G S j) : allows (stub i S) G i j := by
  obtain ⟨k,u,v⟩ := q
  exact ⟨k,by simpa [stub],j,by simp [stub,h.symm],v⟩

lemma Tract.split (p : Tract G i U) (w : U.card ≤ n+1+1) :
    ∃ S R, Split G i U n S R := by
  cases p with
  | single =>
    exact ⟨{i},{i},Subset.refl _,mem_singleton_self _,subset_union_left,Subset.refl _,
      fun _ h _ => mem_singleton.mp h,.single,by simp,Or.inl rfl⟩
  | @pair R a b q j k u v =>
    have d : i ≠ a := fun e => j (e ▸ q.root)
    have e : i ≠ b := fun e => k (e ▸ mem_insert_of_mem q.root)
    have h : a ≠ b := fun e => k (e ▸ mem_insert_self ..)
    refine ⟨{i,a,b},R,?_,mem_insert_self ..,?_,?_,?_,q,?_,Or.inr ?_⟩
    · simp [insert_subset_iff,q.root]
    · simp [insert_subset_iff]
      exact (subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _))
    · exact (subset_insert _ _).trans (subset_insert _ _)
    · intro l t r
      simp only [mem_insert,mem_singleton] at t
      rcases t with rfl|rfl|rfl
      · rfl
      · exact False.elim (j r)
      exact False.elim (k (mem_insert_of_mem r))
    · rw [card_insert_of_notMem k,card_insert_of_notMem j] at w
      omega
    obtain ⟨l,m,t⟩ := v
    rcases mem_insert.mp m with rfl|r
    · exact ⟨_,_,false,d,e,h,rfl,allow_left d u,_,by simp [stub,d.symm],_,
        by simp [stub,e.symm],t⟩
    exact ⟨_,_,true,d,e,h,rfl,allow_left d u,allow_left e ⟨_,r,t⟩⟩

end Chiral
end Magnets
