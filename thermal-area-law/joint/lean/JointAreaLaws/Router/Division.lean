import JointAreaLaws.Router.Floor

/-! Identifying the three physical regions, with or without extra lanes. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv Finset Plane Gibbs Matrix Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {R : Type} [Fintype R] [DecidableEq R] {m n l : ℕ} {P : Floor R m n l}
variable {A Z : P.grid.Region}

structure Division (P : Floor R m n l) (A Z : P.grid.Region) : Prop where
  dis : Disjoint A Z
  inner : ∀ c,P.cell c ∈ A ↔ interior c.1.2
  outer : ∀ c,P.cell c ∉ Z
  leaves : ∀ a,P.lead a ∉ A
  endAt : ∀ a j,P.lead (a,j) ∈ Z ↔ j = Fin.last l

namespace Division

variable (h : Division P A Z)
include h

theorem first (x y : System R m n l) :
    P.grid.Agree A (P.pack x) (P.pack y) ↔
      (halves R m n x.1).1 = (halves R m n y.1).1 := by
  have he : P.observes A = fun c : Cell R m n => Device.interior c.1.2 := funext fun _ => propext (h.inner _)
  have ht : P.covers A x.2 y.2 := fun a j hj => (h.leaves (a,j) hj).elim
  rw [P.agree,he,and_iff_left ht,inner_eq,same_iff]

theorem last (x y : System R m n l) :
    P.grid.Agree Z (P.pack x) (P.pack y) ↔ x.2.2 = y.2.2 := by
  have he : Same (P.observes Z) x.1 y.1 := fun _ hc => (h.outer _ hc).elim
  rw [P.agree,and_iff_right (same_iff.mp he)]
  constructor
  · intro hv
    funext a
    have hy := hv a _ ((h.endAt a _).mpr rfl)
    rw [node_end,node_end] at hy;exact hy
  intro hv a j hj
  rw [(h.endAt a j).mp hj,node_end,node_end,tailAt,tailAt,hv]

theorem middle (x y : System R m n l) :
    P.grid.Agree (A ∪ Z)ᶜ (P.pack x) (P.pack y) ↔
      (halves R m n x.1).2 = (halves R m n y.1).2 ∧ x.2.1 = y.2.1 := by
  have he : P.observes (A ∪ Z)ᶜ = fun c => ¬interior c.1.2 := by
    funext c;apply propext
    unfold Floor.observes
    exact mem_compl.trans (not_congr (mem_union.trans ((or_iff_left (h.outer c)).trans (h.inner c))))
  rw [P.agree,he,outer_eq,same_iff]
  apply and_congr_right
  intro _
  constructor
  · intro hv
    funext a j
    have hy := hv a j.castSucc (mem_compl.mpr fun hk =>
      (Fin.castSucc_ne_last j) ((h.endAt _ _).mp ((mem_union.mp hk).resolve_left (h.leaves _))))
    rw [node_inner,node_inner] at hy;exact hy
  intro hv a j hj
  cases j using Fin.lastCases with
  | last => exact (mem_compl.mp hj (mem_union_right _ ((h.endAt _ _).mpr rfl))).elim
  | cast j => rw [node_inner,node_inner,tailAt,tailAt,hv]

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  {k : ℕ} (L : Extra P.grid I W k) (ha : ∀ i,L.loc i ∉ A ∪ Z)

abbrev regroup (R : Type) (m n l : ℕ) (W : Type) :=
  (cut R m n).assemble (Address R m → Mid l) (Address R m → Bool) W

include ha

omit [Fintype W] [DecidableEq W] in
theorem physical :
    Matches ((regroup R m n l W).trans (L.join P.pack)) A Z := by
  have hf (x y : W) : L.agrees A x y := fun i hi => (ha i (mem_union_left _ hi)).elim
  have hz (x y : W) : L.agrees Z x y := fun i hi => (ha i (mem_union_right _ hi)).elim
  have hm (x y : W) : L.agrees (A ∪ Z)ᶜ x y ↔ x = y :=
    ⟨fun hh => L.code.injective (funext fun i => hh i (mem_compl.mpr (ha i))),
     fun hh _ _ => by rw [hh]⟩
  refine ⟨h.dis,?_,?_,?_⟩
  · rintro ⟨⟨x,u,v,w⟩,q⟩ ⟨⟨x',u',v',w'⟩,q'⟩
    rw [trans_apply,trans_apply,L.agree,h.first,and_iff_left (hf _ _)]
    change (halves R m n ((halves R m n).symm (x,v))).1 =
      (halves R m n ((halves R m n).symm (x',v'))).1 ↔ x = x'
    rw [apply_symm_apply,apply_symm_apply]
  · intro x y
    rw [trans_apply,trans_apply,L.agree,h.last,and_iff_left (hz _ _)]
    rfl
  rintro ⟨⟨x,u,v,w⟩,q⟩ ⟨⟨x',u',v',w'⟩,q'⟩
  rw [trans_apply,trans_apply,L.agree]
  erw [h.middle,hm]
  change ((halves R m n ((halves R m n).symm (x,v))).2 =
    (halves R m n ((halves R m n).symm (x',v'))).2 ∧ u = u') ∧ w = w' ↔
      (u,v,w) = (u',v',w')
  rw [apply_symm_apply,apply_symm_apply,Prod.mk.injEq,Prod.mk.injEq];tauto

theorem transfer [Nonempty W] (ρ : State (System R m n l × W)) :
    L.grid.cmi (ρ.relabel (L.join P.pack).symm) A Z = conditional (ρ.relabel (regroup R m n l W)) := by
  have hh := cmi_transport (ρ.relabel (regroup R m n l W)) _ (h.physical L ha)
  have he : (ρ.relabel (regroup R m n l W)).relabel
      ((regroup R m n l W).trans (L.join P.pack)).symm =
      ρ.relabel (L.join P.pack).symm := by
    exact congrArg (fun σ => State.relabel σ (L.join P.pack).symm)
      (ρ.relabel_cancel (regroup R m n l W))
  rwa [he] at hh

end Division

end JointAreaLaws.Router
