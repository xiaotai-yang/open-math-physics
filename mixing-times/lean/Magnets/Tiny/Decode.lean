import Magnets.Tiny.Select

/-! # A real local decoding on a spare qubit -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Purity Double


def decoder : Op Five := (1 - disagree) + flip * disagree

lemma decoder_self : decoderᴴ = decoder := by
  rw [decoder,conjTranspose_add,conjTranspose_sub,conjTranspose_one,select_proj.herm.eq,
    conjTranspose_mul,select_proj.herm.eq,flip_self,flip_comm]

lemma decoder_sq : decoder * decoder = 1 := by
  have e : (1 - disagree) * (flip * disagree) = 0 := by
    rw [flip_comm,←Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,select_proj.sq,
      sub_self,Matrix.zero_mul]
  have f : flip * disagree * (1-disagree) = 0 := by
    rw [Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,select_proj.sq,sub_self,Matrix.mul_zero]
  have g : flip * disagree * (flip * disagree) = disagree := by
    rw [←Matrix.mul_assoc,Matrix.mul_assoc flip disagree,←flip_comm,←Matrix.mul_assoc,flip_sq,
      select_vac,select_proj.sq]
  rw [decoder,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,select_proj.other.sq,e,f,g]
  abel

lemma decoder_unitary : decoder ∈ unitary (Op Five) := by
  rw [Unitary.mem_iff,Matrix.star_eq_conjTranspose,decoder_self]
  exact ⟨decoder_sq,decoder_sq⟩

lemma decoder_real : Lee.Plain decoder := by
  have h : Lee.Plain disagree := by
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      ((p_plain.kron (Lee.Plain.one (κ:=Bool))).add (o_plain.kron (mat_plain j))).scale (1/2)
  exact (Lee.Plain.one.sub h).add ((z_plain.kron (mat_plain z)).mul h)

lemma decode_intertwine : decoder * input = output * decoder := by
  rw [decoder,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc flip,selects,
    Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc output,flipping,
    Matrix.neg_mul,Matrix.mul_assoc flip,selected,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_sub,Matrix.mul_sub]
  module

lemma decoder_on_vacuum : decoder * vacuum = vacuum * decoder := by
  have t : disagree * vacuum = disagree := by
    rw [disagree,Matrix.smul_mul,Matrix.add_mul,both_vac,vac_sq]
  rw [decoder,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.one_mul,t,select_vac,Matrix.mul_assoc,t,flip_comm,←Matrix.mul_assoc,select_vac]

lemma decoder_on_penalty : decoder * leftOp Four Bool coreD = leftOp Four Bool coreD * decoder := by
  have q : leftOp Four Bool coreD * vacuum = 0 := by
    rw [left_test,vacuum,←mul_kronecker_mul,kill,zero_kronecker]
  have h : leftOp Four Bool coreD * decoder = leftOp Four Bool coreD := by
    have e : leftOp Four Bool coreD * disagree = 0 := by
      rw [←select_vac,←Matrix.mul_assoc,q,Matrix.zero_mul]
    rw [decoder,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,e,flip_comm,←Matrix.mul_assoc,e,
      Matrix.zero_mul,add_zero,sub_zero]
  have r := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,decoder_self,(embed_hermitian _ core_gap.nn.isHermitian).eq] at r
  exact r.trans h.symm

end Chiral.Tiny
end Magnets
