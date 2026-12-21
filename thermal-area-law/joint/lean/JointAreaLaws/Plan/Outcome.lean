import JointAreaLaws.Plan.Witness

/-! A nearest-neighbor planar witness. Only numerical parameter inequalities remain at this point. -/
noncomputable section
namespace JointAreaLaws.Plan
open Tree Clock Equiv Finset Router Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

set_option maxHeartbeats 80000
variable {m n l k s r : ℕ} {B t q b h T v ε g u a : ℝ}
  {P : Floor (Copies m) m n l} {L : Trace m → ℕ}

def dimension := siteDim * 2^laneCount

theorem construct (hn : n+1 ≤ s) (hw : N m * (m+1) ≤ s) (hr : 1 ≤ r)
    (hv : Ready m n laneCount B t q b h T v ε g u a)
    (hz : ∀ (j : Trace m),Board.admissible t ε g u (duration n s j)
      (Floor.mulRate m T * traffic n j.1) (traffic n j.1)) :
    Witness dimension B r s
      (delivered (Copies m) m n (4*r) laneCount t q b h T v ε g u a) := by
  let W := window hn hw (4*r) r
  have hx : r ≤ 4*r := Nat.le_mul_of_pos_left _ (by decide)
  exact from_paths (P := W.floor) (L := duration n s) (k := laneCount) (s := s)
    W.wires hr rfl W.slack W.high W.adjacent (W.partition hr hx)
    W.joined W.extra_out hv hz


end JointAreaLaws.Plan
