import Magnets.Dress.Exp
import Magnets.Decode.Real

/-! # A product rule for the derivative of a circuit

The remainder bound is deliberately insensitive to the number of
untouched spins and to the order of the gates.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a : ℝ}

open Purity
variable {L N R T X Y P V W Z C : Op μ} {δ ε c m t k w : ℝ} {v u : Gate μ}


namespace Dress

structure Tangent (u : Gate μ) (A : Op μ) (δ k : ℝ) : Prop where
  near : ‖u.val - 1‖ ≤ k*δ
  diff : ‖u.val - 1 - (δ:ℂ) • A‖ ≤ k*δ^2

local instance rational : NormedAlgebra ℚ (Op μ) := NormedAlgebra.restrictScalars ℚ ℂ _

def pulse (A : Op μ) (sk : Aᴴ = -A) (δ : ℝ) : Gate μ :=
  ⟨NormedSpace.exp ((δ:ℂ) • A),NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    (skewAdjoint.mem_iff.mpr (by rw [Matrix.star_eq_conjTranspose,conjTranspose_smul,
      sk,(self_real _).star_eq,smul_neg]))⟩

lemma pulse_real (sk : Aᴴ = -A) (p : Lee.Plain A) (δ : ℝ) :
    Lee.Plain (pulse A sk δ).val := (p.scale _).exp

lemma pulse_tangent [Nonempty μ] (sk : Aᴴ = -A) (n : ‖A‖ ≤ m) (s : 0 ≤ δ) (t : δ ≤ 1) :
    Tangent (pulse A sk δ) A δ (exp m) := ⟨short_exp A n s t,exp_error A n s t⟩

namespace Tangent

lemma one (δ : ℝ) : Tangent (1:Gate μ) 0 δ 0 := by
  constructor <;> simp

lemma up (h : Tangent u A δ k) (s : 0 ≤ δ) (n : k ≤ m) : Tangent u A δ m :=
  ⟨h.near.trans (mul_le_mul_of_nonneg_right n s),
    h.diff.trans (mul_le_mul_of_nonneg_right n (sq_nonneg _))⟩

lemma mul (h : Tangent u A δ k) (p : Tangent v B δ m) (s : 0 ≤ δ) :
    Tangent (u*v) (A+B) δ (k+m+k*m) := by
  constructor
  · have e : (u*v).val - 1 = u.val * (v.val-1) + (u.val-1) := by
      rw [Submonoid.coe_mul,Matrix.mul_sub,Matrix.mul_one];abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ u.property]
    refine (add_le_add p.near h.near).trans ?_
    by_cases z : δ = 0
    · simp [z]
    have i : 0 ≤ k := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h.near) (lt_of_le_of_ne s (Ne.symm z))
    have j : 0 ≤ m := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans p.near) (lt_of_le_of_ne s (Ne.symm z))
    nlinarith only [mul_nonneg (mul_nonneg i j) s]
  have e : (u*v).val - 1 - (δ:ℂ) • (A+B) =
      (u.val - 1 - (δ:ℂ) • A) + (v.val - 1 - (δ:ℂ) • B) + (u.val-1)*(v.val-1) := by
    rw [Submonoid.coe_mul,smul_add]
    noncomm_ring
  rw [e]
  exact (norm_plus (norm_plus h.diff p.diff) (norm_chain h.near p.near)).trans_eq (by ring)

lemma vacuum (h : Tangent u A δ k) (s : Aᴴ = -A) (q : Projection P)
    (m : A*P = L*P) : ‖miss u P L δ‖ ≤ k*δ^2 := by
  have i := (trim q _).trans (norm_adj h.diff)
  rw [conjTranspose_sub,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,
    (self_real _).star_eq,s,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,
    smul_mul_assoc,Matrix.neg_mul,m,smul_neg] at i
  rw [miss,guess,sub_sub_eq_add_sub]
  rw [sub_neg_eq_add,sub_add_eq_add_sub] at i
  exact i

end Tangent
end Dress
end Chiral
end Magnets
