import JointAreaLaws.Segment.Align

/-! Three blocks per group. The second window is reversed, so the outer end of either window is its first register. -/
noncomputable section
namespace JointAreaLaws.Segment
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Step Cells Stitch Search
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {k u : ℕ}
    {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)]
    {b : ℝ}

abbrev Cell (A : Type) (W : Fin k → Type) := Space A A W
abbrev Triple (A : Type) (W : Fin k → Type) := Cell A W × Cell A W × Cell A W

structure Row (A : Type) (W : Fin k → Type) where
  first : Terms (Cell A W)
  core : Terms (Cell A W)
  last : Terms (Cell A W)
  west : Op (A × A)
  east : Op (A × A)
  bond : Op (A × A)

def blockOK (L : Terms (Cell A W)) (b : ℝ) :=
  Local L ∧ (mat L).IsHermitian ∧ mass L ≤ b

def linkOK (P : Op (A × A)) (b : ℝ) := P.IsHermitian ∧ ‖P‖ ≤ b

namespace Row
variable (r : Row A W)

structure Valid (r : Row A W) (b : ℝ) : Prop where
  first : blockOK r.first b
  core : blockOK r.core b
  last : blockOK r.last b
  west : linkOK r.west b
  east : linkOK r.east b
  bond : linkOK r.bond b

def endBlock (L : Terms (Cell A W)) (M : Op (A × A)) :=
  leftOp (Cell A W) A (mat L) + flip (Cell A W) A (extend A (sndView A A W) M)

def group : Field.Group (Cell A W) (Cell A W) A A W :=
  ⟨endBlock r.first r.west,endBlock r.last r.east,r.core⟩

def inter := edge (fstView A A W) (fstView A A W) r.bond

def left := leftOp (Cell A W) (Cell A W) (mat r.core) +
  couple (edge (fstView A A W) (sndView A A W) r.west) (mat r.first)

def right := couple (edge (sndView A A W) (sndView A A W) r.east) (mat r.last)

omit [Nonempty A] [∀ (i : Fin k), Nonempty (W i)] in
theorem value : r.group.value = Search.center r.left r.right := by
  rw [left,right,← compose,← compose,center_piece];rfl

variable {r}

theorem end_cost {L : Terms (Cell A W)} {M : Op (A × A)} (hl : blockOK L b)
    (hm : linkOK M b) : ‖endBlock L M‖ ≤ 2*b := by
  unfold endBlock
  apply (norm_add_le _ _).trans
  rw [two_mul]
  exact add_le_add ((embed_norm _ _).trans (hl.1.norm.trans hl.2.2))
    ((embed_norm _ _).trans ((embed_norm _ _).trans hm.2))

theorem Valid.cost (h : r.Valid b) : r.group.Cost (2*b) :=
  ⟨h.core.1,end_cost h.first h.west,end_cost h.last h.east,
    h.core.2.2.trans (by linarith [(mass_pos r.core).trans h.core.2.2])⟩

omit [Nonempty A] [∀ (i : Fin k), Nonempty (W i)] in
theorem Valid.adjoint (h : r.Valid b) : r.group.value.IsHermitian := by
  rw [value]
  apply center_h
  · exact (embed_hermitian _ h.core.2.1).add
      (couple_h (embed_hermitian _ h.west.1) h.first.2.1)
  exact couple_h (embed_hermitian _ h.east.1) h.last.2.1

omit [Nonempty A] [∀ (i : Fin k), Nonempty (W i)] in
theorem Valid.edgeOK (h : r.Valid b) : r.inter.IsHermitian ∧ ‖r.inter‖ ≤ b :=
  ⟨embed_hermitian _ h.bond.1,(embed_norm _ _).trans h.bond.2⟩

theorem Valid.right_port (h : r.Valid b) (hu : 0 < u) (hk : k = 8*(2*u)) :
    Admits (fstView A A W) r.right (allowance (Cell A W) b u) :=
  admits (embed_hermitian ((flip (Cell A W) A).comp ((extend A (sndView A A W)).comp (flip A A))) h.east.1) h.last.2.1 (h.last.1.sum.mono h.last.2.2)
    (h.last.1.norm.trans h.last.2.2) hu hk

theorem Valid.left_port (h : r.Valid b) (hu : 0 < u) (hk : k = 8*(2*u)) :
    Admits (fstView A A W) r.left (allowance (Cell A W) b u) := by
  let N := flip (Cell A W) A (extend A (fstView A A W) (flip _ _ r.west))
  have hN : N.IsHermitian := embed_hermitian _ (embed_hermitian _ (embed_hermitian _ h.west.1))
  have he : r.left = couple (extend _ (sndView A A W) (leftOp _ A (mat r.core) + N))
      (mat r.first) := by
    rw [left,couple,couple,map_add,extend_left,add_assoc]
    rfl
  rw [he]
  exact admits ((embed_hermitian _ h.core.2.1).add hN) h.first.2.1
    (h.first.1.sum.mono h.first.2.2) (h.first.1.norm.trans h.first.2.2) hu hk

end Row


end JointAreaLaws.Segment
