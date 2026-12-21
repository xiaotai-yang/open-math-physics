import JointAreaLaws.Port.Products
import JointAreaLaws.Port.Local

/-! The two trace contractions use the same four-layer transfer construction. Identity labels give a lower bound on a local pivot without any lower bound on the probes. -/
noncomputable section
namespace JointAreaLaws.Port
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Loop
variable {I J K X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Nonempty X]
    {p : Perm I} {P Q : Op X} {C M N u v κ : ℝ}

omit [Nonempty X] in
theorem Inverse.adjoint (h : Inverse P u) : Inverse Pᴴ u := by
  obtain ⟨D,hd,hu⟩ := h
  exact ⟨Dᴴ,by rw [← conjTranspose_mul,mul_eq_one_comm.mp hd,conjTranspose_one],
    by rwa [l2_opNorm_conjTranspose]⟩

omit [Nonempty X] in
theorem Inverse.mul (h : Inverse P u) (g : Inverse Q v) : Inverse (P*Q) (u*v) := by
  obtain ⟨A,ha,hu⟩ := h
  obtain ⟨B,hb,hv⟩ := g
  exact ⟨B*A,by rw [Matrix.mul_assoc,← Matrix.mul_assoc A,ha,one_mul,hb],
    (norm_mul_le _ _).trans (by rw [mul_comm u];exact mul_le_mul hv hu (norm_nonneg _) ((norm_nonneg _).trans hv))⟩

theorem trace_pivot (h : Inverse P κ) (g : Inverse Q κ) :
    1 ≤ κ^4 * ‖trace (P*Pᴴ*(Q*Qᴴ))‖ := by
  have he : trace ((Qᴴ*P)ᴴ * (Qᴴ*P)) = trace (P*Pᴴ*(Q*Qᴴ)) := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc P Pᴴ,trace_mul_comm P]
    simp only [Matrix.mul_assoc]
  have hu := (g.adjoint.mul h).lower
  have ht : matHsNorm (Qᴴ*P)^2 ≤ ‖trace (P*Pᴴ*(Q*Qᴴ))‖ := by
    rw [← he,matHsNorm_sq]
    exact Complex.re_le_norm _
  apply le_trans (one_le_pow₀ (n := 2) hu)
  rw [mul_pow,show (κ*κ)^2=κ^4 by ring]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

namespace Operator

abbrev Double (J : Type) := Bool × ((J × Bool) × J)

def side (P : Operator I J X) (V W : I → Op X) : Operator I (Double J) X :=
  (probe V).pair ((P.pair (probe W)).pair P.adjoint)

omit [DecidableEq J] [Nonempty X] in
theorem side_value (P : Operator I J X) (V W : I → Op X) (p : Perm I) :
    (P.side V W).value p = tensor V * (P.value p * tensor W * (P.value p)ᴴ) := by
  simp only [side,pair_value,probe_value,adjoint_value]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty X] in
theorem side_idle (P : Operator I J X) (V W : I → Op X) (i : I) :
    (P.side V W).idleEntry i = P.idleEntry i * (P.idleEntry i)ᴴ := by
  simp only [side,pair_idle,probe_idle,adjoint_idle,one_mul,mul_one]

variable {H : Operator I J X} {G : Operator I K X}
    {V W V' W' : I → Op X}

theorem Limit.side (h : Limit H p (1/4) C M u) (hv : ∀ i, ‖V i‖ ≤ 1) (hw : ∀ i, ‖W i‖ ≤ 1) :
    Limit (H.side V W) p (1/2) (C^2) (M^2) (u^2) := by
  have he := ((h.pair (probe_limit p hw) (by norm_num) le_rfl (by norm_num)).pair
    h.adjoint (by norm_num) (by norm_num) (by norm_num))
  have hh := (probe_limit p hv).pair he le_rfl (by norm_num) (by norm_num)
  simpa only [zero_add,add_zero,show (1:ℝ)/4+1/4=1/2 by norm_num,mul_one,one_mul,sq] using hh

theorem Limit.four (h : Limit H p (1/4) C M u) (g : Limit G p (1/4) C N u)
    (hv : ∀ i,‖V i‖ ≤ 1) (hw : ∀ i,‖W i‖ ≤ 1)
    (hv' : ∀ i,‖V' i‖ ≤ 1) (hw' : ∀ i,‖W' i‖ ≤ 1) :
    Limit ((H.side V W).pair (G.side V' W')) p 1 (C^4) (M^2*N^2) (u^4) := by
  have he := (h.side hv hw).pair (g.side hv' hw') (by norm_num) (by norm_num) (by norm_num)
  rwa [show (1:ℝ)/2+1/2=1 by norm_num,show C^2*C^2=C^4 by ring,show u^2*u^2=u^4 by ring] at he

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem side_pivot (h : ∀ i, Inverse (H.idleEntry i) κ) (g : ∀ i,Inverse (G.idleEntry i) κ)
    (V W V' W' : I → Op X) (i : I) :
    1 ≤ κ^4 * ‖trace (((H.side V W).pair (G.side V' W')).idleEntry i)‖ := by
  rw [pair_idle,side_idle,side_idle]
  exact trace_pivot (h _) (g _)

end Operator


end JointAreaLaws.Port
