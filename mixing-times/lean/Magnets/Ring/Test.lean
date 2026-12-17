import Magnets.Ward.Cross
import Gibbs.Quantum.Columns

/-!
# An approximately positive functional

A dimension-free estimate follows by subtracting a Hermitian observable
from a scalar. Applying it to a phase times an arbitrary matrix avoids a
dimension-dependent expansion in basis elements.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C P Q U V : Op ι} {z w : ℂ}
variable {M δ u K : ℝ} {F G H J : Source ι} {m : Test ι}
open scoped ComplexOrder MatrixOrder
variable {η : ℝ}

local instance : CStarAlgebra (Op ι) where

lemma positive_product (p : A.PosSemidef) (q : B.PosSemidef) (v : Commute A B) :
    (A*B).PosSemidef := (v.mul_nonneg p.nonneg q.nonneg).posSemidef

lemma shift_positive (h : A.IsHermitian) :
    ((‖A‖:ℂ) • (1:Op ι) - A).PosSemidef := by
  have q : IsSelfAdjoint A := h
  have u := q.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at u
  rw [Complex.coe_smul]
  exact (sub_nonneg.mpr u).posSemidef

omit [DecidableEq ι] in
lemma joint_positive (A : Op ι) : (A ◇ₘ Aᴴ).PosSemidef := by
  have q := psd_real_smul (by norm_num : (0:ℝ) ≤ 1/2)
    ((posSemidef_self_mul_conjTranspose A).add (posSemidef_conjTranspose_mul_self A))
  push_cast at q
  exact q

variable [Nonempty ι]

def Deficient (m : Test ι) (δ : ℝ) :=
  ∀ B : Op ι, B.PosSemidef → -(δ*‖B‖) ≤ (m B).re

lemma Deficient.upper (p : Deficient m δ) (i : 0 ≤ δ) (q : (m 1).re ≤ η)
    (h : A.IsHermitian) : (m A).re ≤ (η+2*δ)*‖A‖ := by
  have b := p _ (shift_positive h)
  rw [map_sub,map_smul,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul] at b
  have c := norm_sub_le ((‖A‖:ℂ) • (1:Op ι)) A
  rw [norm_smul,norm_one,mul_one,Complex.norm_real,norm_norm] at c
  linarith only [b,mul_le_mul_of_nonneg_left c i,mul_le_mul_of_nonneg_left q (norm_nonneg A)]

lemma Deficient.control (p : Deficient m δ) (i : 0 ≤ δ) (v : RealTest m)
    (h : 0 ≤ η) (q : (m 1).re ≤ η) : Controlled m (η+2*δ) δ := by
  constructor
  · intro B
    let Y := conj (m B) • B
    have t := p.upper i q (A:=Y+Yᴴ) (by simp [IsHermitian,add_comm])
    have d : m Y = (↑(‖m B‖^2):ℂ) := by
      rw [show Y = _ from rfl,map_smul,smul_eq_mul,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [map_add,v,d,Complex.conj_ofReal,Complex.add_re,Complex.ofReal_re] at t
    have c := norm_add_le Y Yᴴ
    rw [l2_opNorm_conjTranspose] at c
    have r : ‖Y‖ = ‖m B‖ * ‖B‖ := by rw [show Y = _ from rfl,norm_smul,RCLike.norm_conj]
    rw [r] at c
    rcases (norm_nonneg (m B)).eq_or_lt with a|a
    · rw [← a];positivity
    apply le_of_mul_le_mul_left _ a
    linarith only [t,mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ η+2*δ)]
  intro B
  have c := norm_joint B Bᴴ
  rw [l2_opNorm_conjTranspose,← sq] at c
  exact (neg_le_neg (mul_le_mul_of_nonneg_left c i)).trans (p _ (joint_positive B))

end Magnets.Ward
