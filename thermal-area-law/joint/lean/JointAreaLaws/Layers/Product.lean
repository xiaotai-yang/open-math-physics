import JointAreaLaws.Layers.Entropy

/-! Adding two independent Hamiltonians at a common set of coordinates. The per-site cost of the product is bounded by the sum of the two actual per-site costs. -/
noncomputable section
namespace JointAreaLaws.Layers
open Real Finset Gibbs Matrix CkgGap Equiv Plane Cells Overlap
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {w : ℕ} {b c : ℝ}

structure System (w : ℕ) (b : ℝ) where
  plane : Sheet w
  H : plane.box.Local 1 b

namespace System
variable (P : System w b) (Q : System w c)
def load (z : Pixel w) := incident P.plane.box P.H.term z
def size (z : Pixel w) := P.plane.spin z + 1
def info (s r : ℕ) := P.plane.box.cmi P.H.σ (P.plane.box.corner s)
  (exterior _ (P.plane.box.corner s) r)
theorem info_nn (s : ℕ) {r : ℕ} (hr : 1 ≤ r) : 0 ≤ P.info s r :=
  Overlap.nonneg _ (away _ _ hr)

theorem size_le (z) : P.size z ≤ P.plane.d := P.plane.bound _
theorem load_le (z) : P.load z ≤ b := P.H.strength z

def thin : System w b := ⟨P.plane,Layers.restrict P.H⟩

theorem load_thin (z : Pixel w) : P.thin.load z ≤ if P.size z = 1 then 0 else b := by
  have h := compressed_cost P.H z
  simpa only [size,Sheet.box,Nat.succ_eq_add_one,Nat.add_eq_right] using h

def terms (Z : Area w) : Op (P.plane.join Q.plane).Conf :=
  renameOp (P.plane.pack Q.plane).symm (leftOp _ Q.plane.Conf (P.H.term Z) +
    rightOp P.plane.Conf _ (Q.H.term Z))

def energy : Energy (P.plane.join Q.plane).Conf :=
  (P.H.E.pair Q.H.E).relabel (P.plane.pack Q.plane).symm

theorem total : (P.energy Q).mat = ∑ Z,P.terms Q Z := by
  rw [energy,Energy.relabel_mat,Energy.pair_mat]
  change renameOp (P.plane.pack Q.plane).symm
    (P.H.E.mat ⊗ₖ (1:Op Q.plane.Conf)+(1:Op P.plane.Conf) ⊗ₖ Q.H.E.mat) = _
  rw [← left_eq,← right_eq,P.H.total,Q.H.total,map_sum,map_sum]
  simp only [terms,map_add,map_sum,sum_add_distrib];rfl

theorem adj (Z : Area w) : (P.terms Q Z).IsHermitian :=
  embed_hermitian _ ((embed_hermitian (leftOp _ _) (P.H.hermitian _)).add
    (embed_hermitian (rightOp _ _) (Q.H.hermitian _)))

theorem support (Z : Area w) : (P.plane.join Q.plane).box.Supported Z (P.terms Q Z) := by
  rw [terms,map_add,left_eq,right_eq]
  exact Box.Supported.add
    (P.plane.support_join Q.plane (P.H.support _) (Box.Supported.one _))
    (P.plane.support_join Q.plane (Box.Supported.one _) (Q.H.support _))

theorem local_range (Z : Area w) (h : P.terms Q Z ≠ 0) :
    (P.plane.join Q.plane).box.InRange Z 1 := by
  by_cases hp : P.H.term Z=0
  · have hq : Q.H.term Z ≠ 0 := by
      intro hq;apply h;rw [terms,hp,hq,map_zero,map_zero,zero_add,map_zero]
    exact Q.H.range Z hq
  exact P.H.range Z hp

theorem expense (Z : Area w) :
    ‖P.terms Q Z‖ ≤ ‖P.H.term Z‖ + ‖Q.H.term Z‖ :=
  (embed_norm _ _).trans ((norm_add_le _ _).trans
    (add_le_add (embed_norm _ _) (embed_norm _ _)))

theorem actual (z : Pixel w) :
    incident (P.plane.join Q.plane).box (P.terms Q) z ≤ P.load z + Q.load z := by
  change (∑ Z : Area w with z ∈ Z,‖P.terms Q Z‖) ≤
    (∑ Z : Area w with z ∈ Z,‖P.H.term Z‖) + ∑ Z : Area w with z ∈ Z,‖Q.H.term Z‖
  rw [← sum_add_distrib];exact sum_le_sum fun _ _ => P.expense Q _

def stack : System w (b+c) where
  plane := P.plane.join Q.plane
  H := ⟨P.energy Q,P.terms Q,P.total Q,P.adj Q,P.support Q,P.local_range Q,
    fun z => (P.actual Q z).trans (add_le_add (P.load_le z) (Q.load_le z))⟩

theorem stack_size (z : Pixel w) : (P.stack Q).size z = P.size z * Q.size z :=
  P.plane.dimension Q.plane z
theorem stack_load (z : Pixel w) : (P.stack Q).load z ≤ P.load z + Q.load z :=
  P.actual Q z

theorem stack_info (s r : ℕ) : (P.stack Q).info s r = P.info s r + Q.info s r := by
  let L := P.plane.join Q.plane
  have he : (P.stack Q).H.σ = (P.H.σ.prod Q.H.σ).relabel (P.plane.pack Q.plane).symm := by
    change (P.energy Q).gibbs = _
    rw [energy,Energy.relabel_gibbs,Energy.pair_gibbs]
  rw [info,he]
  exact P.plane.cmi Q.plane P.H.σ Q.H.σ (L.box.corner s) (exterior _ (L.box.corner s) r)

end System


end JointAreaLaws.Layers
