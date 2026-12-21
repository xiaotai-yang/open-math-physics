import JointAreaLaws.Interlace.Routes

/-! The lane label from a single array remains injective at each lattice point after changing the column spacing and stretching the vertical path segments. -/
noncomputable section
namespace JointAreaLaws.Interlace
open Real Finset Gibbs CkgGap Equiv Tree Clock Router Cells Plan
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m n s l D : ℕ}
namespace Color
variable (C : Color m D)

theorem left_range {a b z : ℕ} (hp : 0 < D)
    (h₁ : line D m s a ≤ z) (h₂ : z < line D m s (a+1))
    (g₁ : line D m s b ≤ z) (g₂ : z < line D m s (b+1)) : a=b := by
  have hu := (line_strict hp _ _).lt_iff_lt.mp (h₁.trans_lt g₂)
  have hv := (line_strict hp _ _).lt_iff_lt.mp (g₁.trans_lt h₂)
  omega

theorem right_range {a b z : ℕ} (hp : 0 < D)
    (h₁ : line D m s a < z) (h₂ : z ≤ line D m s (a+1))
    (g₁ : line D m s b < z) (g₂ : z ≤ line D m s (b+1)) : a=b := by
  have hu := (line_strict hp _ _).lt_iff_lt.mp (h₁.trans_le g₂)
  have hv := (line_strict hp _ _).lt_iff_lt.mp (g₁.trans_le h₂)
  omega

theorem path_id (hn : n+1 ≤ s) {a b : Trace m}
    {t : Fin (C.travel n s a+1)} {u : Fin (C.travel n s b+1)}
    (h : (C.path n s a).path t.val = (C.path n s b).path u.val)
    (ha : C.marking n s ⟨a,t⟩ = C.marking n s ⟨b,u⟩) : a = b := by
  obtain ⟨hp,ht,hw⟩ := show (C.path n s a).part t.val = (C.path n s b).part u.val ∧
      Router.tag (arc n a.1) = Router.tag (arc n b.1) ∧ a.2 = b.2 from
    ⟨(Prod.mk.inj ha).1,(Prod.mk.inj (Prod.mk.inj ha).2)⟩
  cases hx : (C.path n s b).part u.val with
  | rise =>
    have hA := rise_range (hp.trans hx)
    have hB := rise_range hx
    rw [h] at hA
    have hd := left_range C.pos hA.1 hA.2 hB.1 hB.2
    rw [Route.first_part (Route.rise_iff.mp (hp.trans hx)),Route.first_part (Route.rise_iff.mp hx)] at h
    have hey : begins n s a = begins n s b :=
      Prod.ext (C.column_inj (Prod.mk.inj h).1) (by rw [begin_y,begin_y,hd])
    exact Prod.ext ((arc_inj n) (first_tag _ _ (pos_inj hn hey) ht)) hw
  | across =>
    obtain ⟨h₁,h₂⟩ := Route.across_iff.mp (hp.trans hx)
    obtain ⟨h₃,h₄⟩ := Route.across_iff.mp hx
    rw [Route.middle_part h₁.le h₂,Route.middle_part h₃.le h₄] at h
    exact C.high_inj s (Prod.mk.inj h).2
  | drop =>
    have hA := final_range (Nat.le_of_lt_succ t.isLt) (hp.trans hx)
    have hB := final_range (Nat.le_of_lt_succ u.isLt) hx
    rw [h] at hA
    have hc : climbs a = climbs b := (Prod.mk.inj ht).2
    have hd : depthAt a = depthAt b := by
      cases hC : climbs b
      · exact left_range C.pos (hA.2 (hc.trans hC)).1 (hA.2 (hc.trans hC)).2 (hB.2 hC).1 (hB.2 hC).2
      exact right_range C.pos (hA.1 (hc.trans hC)).1 (hA.1 (hc.trans hC)).2 (hB.1 hC).1 (hB.1 hC).2
    rw [Route.final_part (Route.drop_iff.mp (hp.trans hx)).le,Route.final_part (Route.drop_iff.mp hx).le] at h
    have hey : ends n s a = ends n s b :=
      Prod.ext (C.column_inj (Prod.mk.inj h).1) (by rw [end_y,end_y,hd,hc])
    exact Prod.ext ((arc_inj n) (second_tag _ _ (pos_inj hn hey) ht)) hw

theorem pin_inj (hn : n+1 ≤ s) (a b : C.Pin n s)
    (h : C.whereAt n s a = C.whereAt n s b) (ht : C.marking n s a = C.marking n s b) :
    a = b := by
  rcases a with ⟨a,t⟩;rcases b with ⟨b,u⟩
  have he := C.path_id hn (a := a) (b := b) (t := t) (u := u) h ht
  subst b
  have hp : (C.path n s a).part t.val = (C.path n s a).part u.val := (Prod.mk.inj ht).1
  have hu := Route.unique (Nat.le_of_lt_succ t.isLt) (Nat.le_of_lt_succ u.isLt) hp h
  rw [Fin.ext hu]

end Color


end JointAreaLaws.Interlace
