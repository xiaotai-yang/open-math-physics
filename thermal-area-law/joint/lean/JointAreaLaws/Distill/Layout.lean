import JointAreaLaws.Distill.Side

/-! Shared columns. A simultaneous swap of the two registered bits
is induced on the physical code by exchanging their two labels. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

namespace Slots
variable {H C J W A B : Type} [DecidableEq H] [Inhabited H] [DecidableEq C] [DecidableEq J]
  {S T : Finset H} {a : W × (H → C) ↪ A × B}

structure Layout (S T : Finset H) (a : W × (H → C) ↪ A × B) : Prop where
  dis : Disjoint S T
  left : Access S T (fun p => (a p).1)
  right : Access T S (fun p => (a p).2)

def decoder (S T : Finset H) (a : W × (H → C) ↪ A × B) (e : C ≃ J × B2) :
    Decoder A B (Tag J A) (Tag J B) J where
  fst := embed S (fun p => (a p).1) e
  snd := embed T (fun p => (a p).2) e
  keep z := z.1.1 ∩ z.2.1

def hits (S T : Finset H) (e : C ≃ J × B2) (d : H → C) := live S e d ∩ live T e d

def swapPair (S T : Finset H) (e : C ≃ J × B2) (j : J) (d : H → C) :=
  if j ∈ hits S T e d then exchange (pick S e d j) (pick T e d j) d else d

def act (S T : Finset H) (e : C ≃ J × B2) (j : J) (p : W × (H → C)) :
    W × (H → C) := (p.1,swapPair S T e j p.2)

variable (h : Layout S T a) (e : C ≃ J × B2)
include h

theorem selected (p) : (decoder S T a e).selected a p = hits S T e p.2 := by
  change (embed S _ e ((a p).1)).1.1 ∩ (embed T _ e ((a p).2)).1.1 = _
  rw [embed_data h.left e p,embed_data h.right e p]
  rfl

omit h in
theorem exchanged (d : H → C) {j : J} (_hx : j ∈ live S e d) (hy : j ∈ live T e d)
    (hd : Disjoint S T) {i : H} (hi : i ∈ S) :
    exchange (pick S e d j) (pick T e d j) d i =
      Function.update d (pick S e d j) (e.symm (j,output T e d j)) i := by
  by_cases hh : i = pick S e d j
  · rw [hh,exchange,Function.comp_apply,Equiv.swap_apply_left,Function.update_self,
      output,if_pos hy]
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (pick_spec T e d hy).2 rfl
  have hne : i ≠ pick T e d j :=
    fun he => disjoint_left.mp hd hi (he.symm ▸ (pick_spec T e d hy).1)
  rw [exchange,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hh hne,Function.update_of_ne hh]

theorem turn (j : J) (p : W × (H → C)) :
    (decoder S T a e).record (a (act S T e j p)) =
      (decoder S T a e).step j ((decoder S T a e).record (a p)) := by
  rw [Decoder.step,← Decoder.selected,selected h]
  by_cases hu : j ∈ hits S T e p.2
  · rw [if_pos hu]
    obtain ⟨hs,ht⟩ := mem_inter.mp hu
    let d := exchange (pick S e p.2 j) (pick T e p.2 j) p.2
    have hm : act S T e j p = (p.1,d) := Prod.ext rfl (if_pos hu)
    have ho (i) (hi : i ∉ S) (hi' : i ∉ T) : d i = p.2 i := by
      change p.2 (Equiv.swap _ _ i) = _
      have hu₁ : i ≠ pick S e p.2 j := fun he => hi (he.symm ▸ (pick_spec S e p.2 hs).1)
      have hu₂ : i ≠ pick T e p.2 j := fun he => hi' (he.symm ▸ (pick_spec T e p.2 ht).1)
      rw [Equiv.swap_apply_of_ne_of_ne hu₁ hu₂]
    have h₁ := visible_flip h.left e p j hs (output T e p.2 j) d
      (fun _ hi => exchanged e p.2 hs ht h.dis hi) ho
    have h₂ := visible_flip h.right e p j ht (output S e p.2 j) d
      (fun _ hi => by
        unfold d exchange
        rw [Equiv.swap_comm]
        exact exchanged e p.2 ht hs h.dis.symm hi)
      (fun i hi hj => ho i hj hi)
    rw [hm]
    simp only [Decoder.record,coord,Function.Embedding.coeFn_mk,decoder]
    rw [h₁,h₂,embed_data h.left e p,embed_data h.right e p]
    rfl
  rw [if_neg hu,show act S T e j p = p from Prod.ext rfl (if_neg hu)]

end Slots
end JointAreaLaws.Distill
