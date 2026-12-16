import Gibbs.Blocks.Plane

/-! # A nearby obstruction lies on the same line -/
noncomputable section
open Finset Real
namespace Gibbs.Blocks
open Exchange

variable {R s k w n : ℕ} {Λ G X Y : Region 2} {K c : ℝ}
  {B C E M N : Finset (Region 2)} {m L : Finset ℤ}
  {f : Finset (Region 2) → ℂ}

namespace Chart
variable {q : Chart}

lemma Fits.contact (e : q.Fits Λ G E m R w) (u : R ≤ s) (v : s ≤ w)
    (a : X ∈ E) (b : Y ∈ E) (p : far m (100*s) (q.along X))
    (h : ¬Disjoint Y (hood Λ X (15*s))) :
    q.axis X = q.axis Y ∧ q.normal X = q.normal Y ∧ close (17*s) (q.along X) (q.along Y) := by
  obtain ⟨y,t,l⟩ := not_disjoint_iff.mp h
  obtain ⟨_,x,r,f⟩ := mem_hood.mp l
  have k : Near (17*s) (q.point X) (q.point Y) :=
    (((e.support _ a x r).trans f).trans (e.support _ b y t).symm).mono (by omega)
  have z : q.axis Y = q.axis X := by
    apply (axis_or _ _).resolve_right
    intro d
    apply p _ (e.mark Y b)
    unfold along normal
    rw [d]
    exact k.mono (by omega : 17*s ≤ 100*s) _
  refine ⟨z.symm,e.parallel _ a _ b z.symm ?_,?_⟩
  · unfold normal
    rw [z]
    exact k.mono (by omega : 17*s ≤ 17*w) _
  unfold along
  rw [z]
  exact k _

lemma Fits.disjoint (e : q.Fits Λ G E m R w) (u : R ≤ s) (v : s ≤ w)
    (a : X ∈ E) (b : Y ∈ E) (p : far m (100*s) (q.along X)) (h : 0 < s)
    (col : (slot s (q.along X) % 2 = 0) ↔ (slot s (q.along Y) % 2 = 0))
    (t : q.label s X ≠ q.label s Y) : Disjoint Y (hood Λ X (15*s)) := by
  by_contra o
  obtain ⟨j,z,r⟩ := e.contact u v a b p o
  exact t (Prod.ext j (Prod.ext z (same_color h r col)))

end Chart

end Gibbs.Blocks
