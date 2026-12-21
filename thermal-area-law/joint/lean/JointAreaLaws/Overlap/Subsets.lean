import JointAreaLaws.Plane.Ternary
import JointAreaLaws.Decode.Embed
import JointAreaLaws.Endpoints

/-! Entropy of a cut inside a larger subsystem. The equivalence can freely reorder the coordinates on each side of the cut. -/
noncomputable section
namespace JointAreaLaws.Overlap
open Real Finset Gibbs Matrix CkgGap Equiv Plane
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {D d : ℕ} {Λ : Box D d} {A B C U : Λ.Region}
variable {X Y J : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype J] [DecidableEq J]

def same (A : Λ.Region) (u v : Λ.Basis U) :=
  ∀ i : ↥U,i.val ∈ A → u i = v i

theorem same_union (u v : Λ.Basis U) :
    same (A ∪ B) u v ↔ same A u v ∧ same B u v := by
  simp only [same,mem_union,or_imp,forall_and]

theorem left_iff (he : A ∪ B = U) (hd : Disjoint A B) (u v : Λ.Basis U) :
    ((Λ.partition he hd).symm u).1 = ((Λ.partition he hd).symm v).1 ↔ same A u v := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  intro h;funext i
  exact h ⟨i,he ▸ mem_union_left _ i.property⟩ i.property

theorem right_iff (he : A ∪ B = U) (hd : Disjoint A B) (u v : Λ.Basis U) :
    ((Λ.partition he hd).symm u).2 = ((Λ.partition he hd).symm v).2 ↔ same B u v := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  intro h;funext i
  exact h ⟨i,he ▸ mem_union_right _ i.property⟩ i.property

theorem subsystem (ρ : State Λ.Config) (he : A ∪ B = U) (hd : Disjoint A B)
    (e : Λ.Basis U ≃ J) (p : J ≃ X × Y)
    (ha : ∀ u v,same A u v ↔ (p (e u)).1 = (p (e v)).1)
    (hb : ∀ u v,same B u v ↔ (p (e u)).2 = (p (e v)).2) :
    S (left (((Λ.reduce ρ U).relabel e.symm).relabel p.symm)) = Λ.regionEntropy ρ A := by
  let t := p.symm.trans (e.symm.trans (Λ.partition he hd).symm)
  have hl (x y) : (t x).1 = (t y).1 ↔ x.1 = y.1 := by
    simp only [t,Equiv.trans_apply,left_iff,ha,Equiv.apply_symm_apply]
  have hr (x y) : (t x).2 = (t y).2 ↔ x.2 = y.2 := by
    simp only [t,Equiv.trans_apply,right_iff,hb,Equiv.apply_symm_apply]
  let σ := (Λ.reduce ρ U).relabel (Λ.partition he hd)
  have hm : (σ.relabel t).mat = (((Λ.reduce ρ U).relabel e.symm).relabel p.symm).mat := by
    ext;simp [σ,State.relabel_mat,t]
  rw [S_congr (show (left (((Λ.reduce ρ U).relabel e.symm).relabel p.symm)).mat =
      (left (σ.relabel t)).mat by rw [left_mat,left_mat,hm]),entropy_transport σ t hl hr]
  exact S_congr (Λ.reduce_partition ρ he hd)

theorem triple (h₁ : Disjoint A B) (h₂ : Disjoint (A ∪ B) C) (he : (A ∪ B) ∪ C = U) :
    ∃ e : Λ.Basis U ≃ (Λ.Basis A × Λ.Basis B) × Λ.Basis C,
      (∀ u v,same A u v ↔ (e u).1.1 = (e v).1.1) ∧
      (∀ u v,same B u v ↔ (e u).1.2 = (e v).1.2) ∧
      (∀ u v,same C u v ↔ (e u).2 = (e v).2) := by
  let e := (Λ.partition he h₂).symm.trans
    (prodCongr (Λ.partition rfl h₁).symm (Equiv.refl _))
  refine ⟨e,?_,?_,fun _ _ => (right_iff he h₂ ..).symm⟩
  · intro u v
    constructor
    · intro h;funext i;exact h ⟨i,he ▸ mem_union_left _ (mem_union_left _ i.property)⟩ i.property
    intro h i hi;exact congrFun h ⟨i,hi⟩
  intro u v
  constructor
  · intro h;funext i;exact h ⟨i,he ▸ mem_union_left _ (mem_union_right _ i.property)⟩ i.property
  intro h i hi;exact congrFun h ⟨i,hi⟩


end JointAreaLaws.Overlap
