import JointAreaLaws.Distill.Slots
import JointAreaLaws.Distill.Reserve

/-!
A coherent readout, local to one party. Its classical tag records a
table of all local basis configurations obtained by filling the selected
slots with possible binary outputs. Because filling twice overwrites
the first assignment, the tag reveals none of the selected bits.
-/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

namespace Slots
variable {H C J W A B : Type} [DecidableEq H] [Inhabited H] [DecidableEq C] [DecidableEq J]
  {S T : Finset H} {f : W × (H → C) → A}

structure Access (S T : Finset H) (f : W × (H → C) → A) : Prop where
  visible : ∀ p q, f p=f q → ∀ i ∈ S,p.2 i = q.2 i
  stable : ∀ p q, f p=f q → ∀ d d' : H → C,
    (∀ i ∈ S,d i=d' i) →
    (∀ i,i ∉ S → i ∉ T → d i=p.2 i ∧ d' i=q.2 i) →
    f (p.1,d) = f (q.1,d')

abbrev Tag (J A : Type) := Finset J × (Str J → A)

def data (S : Finset H) (f : W × (H → C) → A) (e : C ≃ J × B2) (p : W × (H → C)) :
    Tag J A × Str J :=
  ((live S e p.2,fun b => f (p.1,replace S e p.2 b)),output S e p.2)

variable (h : Access S T f) (e : C ≃ J × B2)
include h

theorem local_data (p q) (hpq : f p=f q) : data S f e p=data S f e q := by
  have h₀ := h.visible p q hpq
  refine Prod.ext (Prod.ext ?_ ?_) (out_ext S e _ h₀)
  · exact live_ext S e _ fun i hi => congrArg (fun x => (e x).1) (h₀ i hi)
  funext b
  exact h.stable p q hpq _ _ (replace_local S e _ h₀ b)
    (fun _ hi _ => ⟨replace_out _ _ _ _ hi,replace_out _ _ _ _ hi⟩)

omit h in
theorem restore (p) : (data S f e p).1.2 (data S f e p).2 = f p := by
  simp only [data,reset]

open Classical in
def mapSide (S : Finset H) (f : W × (H → C) → A) (e : C ≃ J × B2) (x : A) :
    Tag J A × Str J :=
  if h : x ∈ Set.range f then data S f e h.choose else ((∅,fun _ => x),0)

omit h in
theorem undo (x : A) : (mapSide S f e x).1.2 (mapSide S f e x).2 = x := by
  unfold mapSide
  split
  · rename_i hx; exact (restore _ _).trans hx.choose_spec
  rfl

def embed (S : Finset H) (f : W × (H → C) → A) (e : C ≃ J × B2) :
    A ↪ Tag J A × Str J where
  toFun := mapSide S f e
  inj' := fun x y h => by
    have hh := undo (f := f) (S := S) e x
    rw [h,undo] at hh
    exact hh.symm

theorem embed_data (p) : embed S f e (f p) = data S f e p := by
  have he := Set.mem_range_self (f := f) p
  change mapSide S f e (f p) = _
  rw [mapSide,dif_pos he]
  exact local_data h e _ _ he.choose_spec

theorem visible_flip (p : W × (H → C)) (j : J) (hj : j ∈ live S e p.2) (b : B2)
    (d : H → C)
    (hin : ∀ i ∈ S,d i = Function.update p.2 (pick S e p.2 j) (e.symm (j,b)) i)
    (hout : ∀ i,i ∉ S → i ∉ T → d i = p.2 i) :
    embed S f e (f (p.1,d)) = ((data S f e p).1, Function.update (output S e p.2) j b) := by
  let a := Function.update (output S e p.2) j b
  have he : f (p.1,d)=f (p.1,replace S e p.2 a) := h.stable p p rfl _ _
    (fun i hi => by rw [hin i hi,show a = Function.update _ _ _ from rfl,replace_single S e _ hj])
    (fun i hi ht => ⟨hout i hi ht,replace_out _ _ _ _ hi⟩)
  have ha (i) (hi : i ∉ live S e p.2) : a i = 0 := by
    rw [show a = Function.update _ _ _ from rfl,Function.update_of_ne
      (show i ≠ j from fun h => hi (h.symm ▸ hj)),output,if_neg hi]
  rw [he,embed_data h]
  exact Prod.ext (Prod.ext (live_ext S e _ (fun i _ => replace_key S e _ a i))
    (funext fun v => congrArg (fun d => f (p.1,d)) (replace_twice _ _ _ a v)))
    (output_replace S e _ a ha)
end Slots
end JointAreaLaws.Distill
