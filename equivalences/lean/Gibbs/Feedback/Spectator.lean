import Gibbs.Feedback.Error
import Gibbs.Contraction.Adjoint
import Gibbs.Alignment.Normalized

/-! # A bounded test on a commuting register gives a bounded KMS test -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
open Recovery
local instance : CStarAlgebra (Op μ) where

lemma order_upper (x : X.IsHermitian) (k : ‖X‖ ≤ 1) : X ≤ 1 := by
  have h : IsSelfAdjoint X := x
  apply h.le_algebraMap_norm_self.trans
  have u := (psd_real_smul (sub_nonneg.mpr k) (PosSemidef.one (n := μ) (R := ℂ))).nonneg
  rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,
    Complex.coe_smul,sub_nonneg] at u
  rw [Algebra.algebraMap_eq_smul_one]
  exact u

lemma unit_ball (l : (1+X).PosSemidef) (r : (1-X).PosSemidef) : ‖X‖ ≤ 1 := by
  have e := l.isHermitian.eq
  rw [conjTranspose_add,conjTranspose_one,add_right_inj] at e
  have u : Commute (1+X) (1-X) :=
    (Commute.one_left _).add_left ((Commute.one_right _).sub_right (Commute.refl _))
  have q := u.mul_nonneg l.nonneg r.nonneg
  rw [Matrix.mul_sub,mul_one,Matrix.add_mul,one_mul,add_comm X (X*X),add_sub_add_right_eq_sub,
    sub_nonneg] at q
  have s := (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (posSemidef_conjTranspose_mul_self X).nonneg).mpr (by rw [e];exact q)
  rw [l2_opNorm_conjTranspose_mul_self] at s
  nlinarith

lemma compress_commuting (f : Op κ →⋆ₐ[ℂ] Op μ) (p : A.PosSemidef) (x : X.PosSemidef)
    (c : ∀ Z, Commute X (f Z)) : (compress f (A*X)).PosSemidef := by
  apply psd_of_pairings
  intro B b
  have s := (c B).mul_nonneg x.nonneg (Channel.embed_positive f b).nonneg
  obtain ⟨R,r⟩ := CKG.psd_factor (Matrix.nonneg_iff_posSemidef.mp s)
  rw [compress_trace,Matrix.mul_assoc,r,←Matrix.mul_assoc,trace_mul_cycle]
  exact (p.mul_mul_conjTranspose_same _).trace_nonneg

lemma dominated (f : Op κ →⋆ₐ[ℂ] Op μ) (p : A.PosSemidef) (x : X.IsHermitian)
    (k : ‖X‖ ≤ 1) (c : ∀ Z, Commute X (f Z)) :
    (compress f A + compress f (A*X)).PosSemidef ∧
    (compress f A - compress f (A*X)).PosSemidef := by
  have n : (1 + X).PosSemidef := by
    simpa using (sub_nonneg.mpr (order_upper x.neg (by simpa using k))).posSemidef
  have l := compress_commuting f p n (fun Z => (Commute.one_left _).add_left (c Z))
  have r := compress_commuting f p ((sub_nonneg.mpr (order_upper x k)).posSemidef)
    (fun Z => (Commute.one_left _).sub_left (c Z))
  rw [Matrix.mul_add,mul_one,compress_add] at l
  rw [Matrix.mul_sub,mul_one,compress_sub] at r
  exact ⟨l,r⟩

end Gibbs.Feedback

