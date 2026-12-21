import JointAreaLaws.Plan.Regions

/-! A nearest-neighbor planar witness. Only numerical parameter inequalities remain at this point. -/
noncomputable section
namespace JointAreaLaws.Plan
open Tree Clock Equiv Finset Router Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

set_option maxHeartbeats 250000
def Witness (d : ℕ) (B : ℝ) (r s : ℕ) (value : ℝ) : Prop :=
  ∃ (Λ : Box 2 d) (H : Λ.Local 1 B) (A Z : Λ.Region),
    Λ.Square A ∧ Λ.boundary A = 2*(s+1) ∧ Λ.Gap A Z r ∧ value ≤ Λ.cmi H.σ A Z

variable {m n l k s r : ℕ} {B t q b h T v ε g u a : ℝ}
  {P : Floor (Copies m) m n l} {L : Trace m → ℕ}

theorem shape {d y : ℕ} {Λ : Box 2 d} {I Y : Type} [Fintype I] [DecidableEq I]
    (Q : Extra Λ I Y k) (H : Q.grid.Local 1 B) {value : ℝ} (hr : 1 ≤ r)
    (hx : s+r ≤ Λ.side 0) (hy : s < Λ.side 1) (hz : s+r ≤ y)
    (hi : value ≤ Q.grid.cmi H.σ (Λ.corner s) (endSet Λ s r y)) :
    Witness (d*2^k) B r s value := by
  have hw : s < Λ.side 0 := by omega
  refine ⟨Q.grid,H,Q.grid.corner s,endSet Q.grid s r y,Box.corner_square hw hy,
    Box.corner_boundary hw hy,far_gap _ hx hz,?_⟩
  exact hi

theorem from_paths (Q : Paths P.grid L k) (hr : 1 ≤ r) (hl : l = 4*r)
    (hx : s+r ≤ P.grid.side 0) (hy : s < P.grid.side 1)
    (hp : Adjacent P) (hd : Division P (P.grid.corner s) (endSet P.grid s r (lastY m s l)))
    (hj : joins Q) (ha : ∀ i,Q.extra.loc i ∉ P.grid.corner s ∪ endSet P.grid s r (lastY m s l))
    (hv : Ready m n k B t q b h T v ε g u a)
    (hz : ∀ j,Board.admissible t ε g u (L j) (Floor.mulRate m T * traffic n j.1) (traffic n j.1)) :
    Witness (siteDim*2^k) B r s (delivered (Copies m) m n l k t q b h T v ε g u a) := by
  obtain ⟨H,hH⟩ := Router.information Q hp hd hj ha hv hz hl hr
  exact shape Q.extra H hr hx hy (last_high m s (show r ≤ l by omega)) hH

end JointAreaLaws.Plan
