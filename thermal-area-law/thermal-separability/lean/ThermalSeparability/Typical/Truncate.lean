import ThermalSeparability.Typical.Profile
import ThermalSeparability.Recovery.Basic

/-! A projection on the image of the previously accumulated operator
removes the large singular values of the next factor, while preserving
the state up to a uniform small error. -/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] {X Y : Op A} {ρ : State A}

variable {ε u k : ℝ} {P : Powers.Site A}

theorem under (P : Powers.Site A) (g : P.Contains X) :
    P.Contains (1-X) := by
  obtain ⟨M,rfl⟩ := g
  exact ⟨1-M,by rw [map_sub,map_one]⟩

theorem trim (hp : Quiet (P.red ρ) k ε) {C : Op P.L} (hc : C.PosDef)
    (hu : 0 < u) (hr : P.Contains X) :
    ∃ Q : Op A, Projection Q ∧ P.Contains Q ∧ (ρ.mean Q).re ≤ ε^2 ∧
      ‖(1-Q) * (X * P.inc C)‖ ≤ ‖X‖ * exp (fee u C - u*k) := by
  obtain ⟨M,rfl⟩ := hr
  obtain ⟨E,he,ht,hl⟩ := cutoff hc hu k
  obtain ⟨Q,hq,eq,hq'⟩ := he.support (M*C*E) (by rw [Matrix.mul_assoc,he.sq])
  refine ⟨P.inc Q,hq.lift _,⟨Q,rfl⟩,by rw [P.mean];exact hp _ hq (hq'.trans ht),?_⟩
  have h : (1-P.inc Q) * (P.inc M * P.inc C) =
      (1-P.inc Q) * (P.inc M * P.inc (C * (1-E))) := by
    rw [←map_one P.inc,←map_sub,←map_mul,←map_mul,←map_mul,←map_mul]
    apply congrArg P.inc
    rw [←Matrix.mul_assoc M C, Matrix.mul_sub (M*C) 1 E,mul_one,Matrix.mul_sub,
      Matrix.sub_mul 1 Q (M*C*E),one_mul,eq,sub_self,sub_zero]
  rw [h]
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) (hq.lift P.inc).compl.contract).trans
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((embed_norm _ _).trans hl) (norm_nonneg _))

omit [DecidableEq B] in
theorem left_error {V : Matrix A B ℂ} (hv : gram V = ρ.mat)
    (h : Projection X) (he : (ρ.mean X).re ≤ ε^2) (hp : 0 ≤ ε) :
    matHsNorm (V - (1-X)*V) ≤ ε := by
  rw [Matrix.sub_mul,Matrix.one_mul,sub_sub_cancel]
  apply le_of_sq_le_sq _ hp
  rw [←gram_trace,gram_rotate,hv,h.herm.eq,trace_mul_cycle,h.sq,trace_mul_comm]
  exact he

theorem left_contract {V : Matrix A B ℂ} (h : ‖X‖ ≤ 1) :
    matHsNorm (X * V) ≤ matHsNorm V :=
  (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans (mul_le_of_le_one_left (matHsNorm_nonneg _) h)

theorem right_contract {V : Matrix B A ℂ} (h : ‖X‖ ≤ 1) :
    matHsNorm (V * X) ≤ matHsNorm V :=
  (matHsNorm_mul_le_hsNorm_mul_opNorm _ _).trans (mul_le_of_le_one_right (matHsNorm_nonneg _) h)

theorem cascade {V : Matrix A B ℂ} (h : ‖X‖ ≤ 1) (Y : Op A) :
    matHsNorm (V - X*Y*V) ≤ matHsNorm (V-X*V) + matHsNorm (V-Y*V) := by
  rw [Matrix.mul_assoc]
  apply (hs_triangle V (X*V) _).trans
  rw [← Matrix.mul_sub]
  exact add_le_add le_rfl (left_contract h)

end ThermalSeparability.Typical
