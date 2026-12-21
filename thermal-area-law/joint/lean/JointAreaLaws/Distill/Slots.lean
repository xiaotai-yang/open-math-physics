import JointAreaLaws.Distill.Matches
/-! Use one register of each color pair present on this side of the
cut. The choice of register depends only on pair indices. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

namespace Slots
variable {H C J : Type} [DecidableEq H] [Inhabited H] [DecidableEq C] [DecidableEq J]
  (S : Finset H) (e : C ≃ J × B2) (d : H → C)

def key (e : C ≃ J × B2) (d : H → C) (i : H) := (e (d i)).1
def live := Matches.seen e (S.image d)
def avail (j : J) := S.filter fun i => key e d i = j

def pick (j : J) : H :=
  if h : (avail S e d j).Nonempty then h.choose else default

def output : Str J := fun j => if j ∈ live S e d then (e (d (pick S e d j))).2 else 0

def replace (b : Str J) (i : H) : C :=
  if i ∈ S ∧ pick S e d (key e d i) = i then e.symm (key e d i,b (key e d i)) else d i

omit [Inhabited H] [DecidableEq H] in
theorem live_eq : live S e d = S.image (key e d) := by
  rw [live,Matches.seen,image_image];rfl

omit [DecidableEq H] in
theorem pick_spec {j : J} (h : j ∈ live S e d) :
    pick S e d j ∈ S ∧ key e d (pick S e d j) = j := by
  rw [live_eq] at h
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  have ht : (avail S e d j).Nonempty := ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  rw [pick,dif_pos ht]
  exact mem_filter.mp ht.choose_spec

omit [DecidableEq C] [DecidableEq H] in
theorem pick_eq {d' : H → C} (h : ∀ i ∈ S,key e d i = key e d' i) (j : J) :
    pick S e d j = pick S e d' j := by
  have he : avail S e d j = avail S e d' j :=
    filter_congr fun i hi => by rw [h i hi]
  unfold pick;rw [he]

omit [Inhabited H] [DecidableEq H] in
theorem live_ext {d' : H → C} (h : ∀ i ∈ S,key e d i = key e d' i) :
    live S e d = live S e d' := by rw [live_eq,live_eq];exact image_congr h

omit [DecidableEq H] in
theorem out_ext {d' : H → C} (h : ∀ i ∈ S,d i = d' i) : output S e d = output S e d' := by
  have hk : ∀ i ∈ S,key e d i = key e d' i := fun i hi => congrArg (fun x => (e x).1) (h i hi)
  funext j
  by_cases hj : j ∈ live S e d
  · rw [output,output,← live_ext S e d hk,if_pos hj,if_pos hj,h _ (pick_spec S e d hj).1,
      pick_eq S e d hk]
  rw [output,output,← live_ext S e d hk,if_neg hj,if_neg hj]

omit [DecidableEq C] in
theorem replace_out (b : Str J) {i : H} (hi : i ∉ S) :
    replace S e d b i = d i := if_neg (fun h => hi h.1)

omit [DecidableEq C] in
theorem replace_local {d' : H → C} (h : ∀ i ∈ S,d i = d' i) (b : Str J) (i : H) (hi : i ∈ S) :
    replace S e d b i = replace S e d' b i := by
  have hk : ∀ i ∈ S,key e d i = key e d' i := fun i hi => congrArg (fun x => (e x).1) (h i hi)
  rw [replace,replace,hk i hi,pick_eq S e d hk,h i hi]

theorem reset : replace S e d (output S e d) = d := by
  funext i
  rw [replace]
  split
  · rename_i h
    have ht : key e d i ∈ live S e d := by rw [live_eq];exact mem_image_of_mem _ h.1
    rw [output,if_pos ht,h.2]
    exact e.symm_apply_apply _
  rfl

omit [DecidableEq C] in
theorem replace_key (b : Str J) (i : H) :
    key e (replace S e d b) i = key e d i := by
  unfold key
  rw [replace]
  split
  · rw [Equiv.apply_symm_apply]; rfl
  rfl

omit [DecidableEq C] in
theorem replace_twice (a b : Str J) : replace S e (replace S e d a) b = replace S e d b := by
  have hk := fun i (_ : i ∈ S) => replace_key S e d a i
  funext i
  rw [replace,replace_key,pick_eq S e _ hk]
  by_cases h : i ∈ S ∧ pick S e d (key e d i) = i
  · rw [if_pos h,replace,if_pos h]
  rw [if_neg h,replace,if_neg h,replace,if_neg h]

theorem output_replace (a : Str J) (ha : ∀ j,j ∉ live S e d → a j = 0) :
    output S e (replace S e d a) = a := by
  have hk := fun i (_ : i ∈ S) => replace_key S e d a i
  funext j
  rw [output,live_ext S e _ hk]
  split
  · rename_i h
    obtain ⟨hs,he⟩ := pick_spec S e d h
    rw [pick_eq S e _ hk,replace,he,if_pos ⟨hs,rfl⟩,Equiv.apply_symm_apply]
  exact (ha j ‹_›).symm

theorem replace_single {j : J} (hj : j ∈ live S e d) (b : B2) :
    replace S e d (Function.update (output S e d) j b) =
      Function.update d (pick S e d j) (e.symm (j,b)) := by
  funext i
  by_cases h : i=pick S e d j
  · subst i
    obtain ⟨hs,he⟩ := pick_spec S e d hj
    rw [Function.update_self,replace,he,if_pos ⟨hs,rfl⟩,Function.update_self]
  rw [Function.update_of_ne h]
  trans replace S e d (output S e d) i
  · rw [replace,replace]
    split
    · rename_i hh
      rw [Function.update_of_ne (show key e d i ≠ j by intro he;rw [he] at hh;exact h hh.2.symm)]
    rfl
  rw [reset]

end Slots
end JointAreaLaws.Distill
