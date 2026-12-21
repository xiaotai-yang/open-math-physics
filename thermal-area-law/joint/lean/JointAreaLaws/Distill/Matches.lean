import JointAreaLaws.Distill.Characters
import JointAreaLaws.Lower.Addresses

/-!
Pair the labels into columns of two. Cyclically translate the second
row through all possible shifts. Each pair of labels of opposite
colors occurs together exactly once. Two sets occupying almost
complementary halves share many columns on average.
-/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

namespace Matches
variable {C J : Type} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J] [AddCommGroup J]

def slide (r : C ≃ J × B2) (t : J) : C ≃ J × B2 :=
  r.trans
    { toFun := fun x => (if x.2=0 then x.1 else x.1-t,x.2)
      invFun := fun x => (if x.2=0 then x.1 else x.1+t,x.2)
      left_inv := fun x => by rcases x with ⟨x,i⟩;by_cases h : i=0 <;> simp [h]
      right_inv := fun x => by rcases x with ⟨x,i⟩;by_cases h : i=0 <;> simp [h] }

def seen (e : C ≃ J × B2) (L : Finset C) := L.image (fun c => (e c).1)
def shared (e : C ≃ J × B2) (L R : Finset C) := seen e L ∩ seen e R

def row (r : C ≃ J × B2) (L : Finset C) (u : B2) := univ.filter fun j => r.symm (j,u) ∈ L

omit [Fintype C] [Fintype J] [DecidableEq C] [DecidableEq J] in
theorem same_shift (r : C ≃ J × B2) (x y : C) (hxy : x ≠ y)
    {t s : J} (ht : (slide r t x).1 = (slide r t y).1)
    (hs : (slide r s x).1 = (slide r s y).1) : t=s := by
  have hn : (r x).2 ≠ (r y).2 := by
    intro h
    apply hxy
    apply (slide r t).injective
    exact Prod.ext ht h
  simp only [slide,Equiv.trans_apply,Equiv.coe_fn_mk] at ht hs
  rcases binary (r x).2 with hx|hx <;> rcases binary (r y).2 with hy|hy <;>
    simp [hx,hy] at hn ht hs
  · exact sub_right_injective (ht.symm.trans hs)
  · exact sub_right_injective (ht.trans hs.symm)

omit [DecidableEq J] [AddCommGroup J] in
theorem rows_card (r : C ≃ J × B2) (L : Finset C) :
    (row r L 0).card + (row r L 1).card = L.card := by
  classical
  have h := Equiv.sum_comp r.symm (fun c => if c ∈ L then (1:ℕ) else 0)
  rw [Fintype.sum_prod_type,sum_comm,show (univ : Finset B2) = {0,1} by decide] at h
  simpa [row,← sum_filter] using h

omit [DecidableEq J] [AddCommGroup J] in
theorem missing_row (r : C ≃ J × B2) (L R : Finset C) (u : B2) :
    Fintype.card J ≤ (row r L u).card + (row r R u).card + missing L R := by
  classical
  let s := row r L u ∪ row r R u
  let f (j : J) := r.symm (j,u)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst (r.symm.injective h)
  have hh : sᶜ.image f ⊆ (L ∪ R)ᶜ := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    simp [f,s,row] at *
    tauto
  have he := card_le_card hh
  rw [card_image_of_injective _ hf, card_compl] at he
  have hs : s.card ≤ _ := card_union_le (row r L u) (row r R u)
  unfold missing
  omega

omit [Fintype C] in
theorem matches_one (r : C ≃ J × B2) (L R : Finset C) :
    (row r L 0).card * (row r R 1).card ≤ ∑ t, (shared (slide r t) L R).card := by
  let u (j k : J) := (k-j,j)
  have hu : Function.Injective (Function.uncurry u) := by
    rintro ⟨j,k⟩ ⟨j',k'⟩ h
    change (k-j,j) = (k'-j',j') at h
    simp at h
    obtain ⟨hh,rfl⟩ := h
    exact Prod.ext rfl (sub_left_injective hh)
  let S := (row r L 0) ×ˢ (row r R 1)
  let T : Finset (J × J) := univ.filter fun p => p.2 ∈ shared (slide r p.1) L R
  have hT : T.card = ∑ t, (shared (slide r t) L R).card := by
    have he : ∑ _ ∈ T, (1:ℕ) = ∑ t,(shared (slide r t) L R).card := by
      unfold T
      rw [sum_filter,Fintype.sum_prod_type]
      simp
    simpa using he
  rw [← hT,← card_product,← card_image_of_injective _ hu]
  apply card_le_card
  intro p hp
  obtain ⟨⟨j,k⟩,h,rfl⟩ := mem_image.mp hp
  change (k-j,j) ∈ T
  obtain ⟨hj,hk⟩ := mem_product.mp h
  refine mem_filter.mpr ⟨mem_univ _,mem_inter.mpr ⟨?_,?_⟩⟩
  · exact mem_image.mpr ⟨r.symm (j,0),(mem_filter.mp hj).2,by simp [slide]⟩
  · exact mem_image.mpr ⟨r.symm (k,1),(mem_filter.mp hk).2,by simp [slide]⟩

end Matches
end JointAreaLaws.Distill
