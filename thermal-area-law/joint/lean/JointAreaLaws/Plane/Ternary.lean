import JointAreaLaws.Plane.Factors

/-! Relating the three tensor factors of a model to the actual lattice
regions, including sites of dimension one. -/
noncomputable section
namespace JointAreaLaws.Plane
open Equiv Matrix Gibbs CkgGap Finset
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

def outer : (A × B) × C ≃ (B × C) × A :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodComm _ _)

def middle : (A × B) × C ≃ B × (A × C) :=
  (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

theorem outer_left (ρ : State ((A × B) × C)) :
    (left (ρ.relabel outer.symm)).mat = (right (orient ρ)).mat := by
  rw [left_mat,State.relabel_mat,right_mat,orient,State.relabel_mat]
  rfl

theorem middle_left (ρ : State ((A × B) × C)) :
    (left (ρ.relabel middle.symm)).mat = (right (left ρ)).mat := by
  rw [left_mat,State.relabel_mat,right_mat,left_mat]
  ext x y
  rw [matPtrace2,Fintype.sum_prod_type]
  rfl

variable {D d : ℕ} {Λ : Box D d} {P Q : Λ.Region}

theorem agree_union (x y : Λ.Config) :
    Λ.Agree (P ∪ Q) x y ↔ Λ.Agree P x y ∧ Λ.Agree Q x y := by
  simp only [Box.Agree,mem_union,or_imp,forall_and]

structure Matches (e : ((A × B) × C) ≃ Λ.Config) (P Q : Λ.Region) : Prop where
  dis : Disjoint P Q
  first : ∀ x y, Λ.Agree P (e x) (e y) ↔ x.1.1 = y.1.1
  last : ∀ x y, Λ.Agree Q (e x) (e y) ↔ x.2 = y.2
  mid : ∀ x y, Λ.Agree (P ∪ Q)ᶜ (e x) (e y) ↔ x.1.2 = y.1.2

theorem cmi_transport [Nonempty A] [Nonempty B] [Nonempty C] (ρ : State ((A × B) × C))
    (e : ((A × B) × C) ≃ Λ.Config) (h : Matches e P Q) :
    Λ.cmi (ρ.relabel e.symm) P Q = conditional ρ := by
  have hass (S T : Λ.Region) (hs : Disjoint S T) :
      Tᶜ = S ∪ (S ∪ T)ᶜ := by
    ext i
    have hn : i ∈ S → i ∈ T → False := fun hi => disjoint_left.mp hs hi
    simp only [mem_union,mem_compl];tauto
  have hl : Λ.regionEntropy (ρ.relabel e.symm) Qᶜ = S (left ρ) := by
    have ht := region_eq ρ e Qᶜ (Equiv.refl _) (fun x y => by
      rw [hass _ _ h.dis,agree_union,h.first,h.mid]
      exact Prod.ext_iff.symm) (fun x y => by rw [compl_compl];exact h.last _ _)
    have hr : (left (ρ.relabel (Equiv.refl _).symm)).mat = (left ρ).mat := by
      rw [left_mat,State.relabel_mat,left_mat];rfl
    exact ht.trans (S_congr hr)
  have hr : Λ.regionEntropy (ρ.relabel e.symm) Pᶜ = S (right (orient ρ)) := by
    refine (region_eq ρ e Pᶜ outer ?_ ?_).trans (S_congr (outer_left _))
    · intro x y
      rw [hass _ _ h.dis.symm,union_comm Q P,agree_union,h.last,h.mid,and_comm]
      change _ ↔ (x.1.2,x.2) = (y.1.2,y.2)
      rw [Prod.mk.injEq]
    · intro x y;rw [compl_compl];exact h.first _ _
  have hm : Λ.regionEntropy (ρ.relabel e.symm) (P ∪ Q)ᶜ = S (right (left ρ)) := by
    refine (region_eq ρ e (P ∪ Q)ᶜ middle (fun x y => h.mid _ _) ?_).trans (S_congr (middle_left _))
    intro x y
    rw [compl_compl,agree_union,h.first,h.last]
    change _ ↔ (x.1.1,x.2) = (y.1.1,y.2)
    rw [Prod.mk.injEq]
  rw [Box.cmi,hl,hr,hm,S_relabel,conditional]

end JointAreaLaws.Plane
