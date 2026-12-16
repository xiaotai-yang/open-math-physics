import Gibbs.Parent.Orbit

/-! # An integrable frequency envelope for the row and its reflected term -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable {Q : Op κ} {r : ℝ}
open Alignment

def Decay (D : Energy μ) (P : Op μ) (r : ℝ) : Prop :=
  ∀ u, ‖band D P u‖ ≤ front r * exp (-r*|u|)

def envelopeR (r u : ℝ) := front r * (tail r u + tail r (u+1))

lemma envelopeR_nonneg (r u : ℝ) : 0 ≤ envelopeR r u :=
  mul_nonneg (front_pos _).le (add_nonneg (tail_nonneg _ _) (tail_nonneg _ _))

lemma envelopeR_int (p : 0 < r) : Integrable (envelopeR r) :=
  ((tail_finite p).add ((tail_finite p).comp_add_right 1)).const_mul _

lemma Decay.bound (a : Decay D P r) (p : 0 < r) (t u : ℝ) :
    ‖evolved D P t u‖ ≤ front r * tail r u := by
  refine (D.rotate_norm _ _).trans ?_
  rw [jump,norm_smul,Complex.norm_real,Real.norm_of_nonneg (accept_pos _).le]
  apply ((mul_le_of_le_one_left (norm_nonneg _) (accept_le _)).trans (a u)).trans
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by nlinarith [abs_nonneg u])) (front_pos _).le

lemma Decay.row_bound (a : Decay D P r) (p : 0 < r) (h : P.IsHermitian) (t u : ℝ) :
    ‖vector D.freq (channel D P) t u‖ ≤ envelopeR r u := by
  rw [assembled,partner_eq D h]
  apply (difference_norm _ _).trans
  rw [l2_opNorm_conjTranspose,envelopeR,mul_add]
  refine add_le_add (a.bound p t u) ((a.bound p t (-1-u)).trans_eq ?_)
  rw [show -1-u = -(u+1) by ring,tail,tail,abs_neg]

lemma Orbit.row_close (a : Orbit F D P H Q b) (p : 0 ≤ b) (h : P.IsHermitian)
    (k : Q.IsHermitian) (m : RealForm F) (t u : ℝ) :
    ‖both F (vector D.freq (channel D P) t u) - vector H.freq (channel H Q) t u‖ ≤
      2*multiplier*b*exp |t| := by
  have e (A B : Op μ) : both F (difference A B) = difference (F A) (F B) := by
    rw [difference,map_sub,left_test,right_test,both,tensor_test,tensor_test,map_one,
      difference,left_test,right_test,m]
  rw [assembled,assembled,e,difference_sub,partner_eq D h,partner_eq H k,embed_star,
    ←conjTranspose_sub]
  apply (difference_norm _ _).trans
  rw [l2_opNorm_conjTranspose]
  exact (add_le_add (a.close p _ _) (a.close p _ _)).trans_eq (by ring)

end Parent
end Gibbs
