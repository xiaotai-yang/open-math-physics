import JointAreaLaws.Wire.Order

/-! Spectral projections for two commuting binary controls. -/
noncomputable section
namespace JointAreaLaws.Wire
open Gibbs Matrix CkgGap Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {X : Type} [Fintype X] [DecidableEq X]

structure Control (X : Type) [Fintype X] [DecidableEq X] where
  op : Op X
  adj : opᴴ = op
  sq : op*op = 1

def sgn (b : Bool) : ℝ := if b then 1 else -1
theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]
theorem sign_eq (b : Bool) : (sgn b:ℂ) = sign b := by cases b <;> simp [sign,sgn]

namespace Control
variable (A : Control X)

def P (a : Bool) := (1/2:ℂ) • ((1:Op X) + sign a • A.op)

theorem unit : A.op ∈ unitary _ := by constructor <;> rw [star_eq_conjTranspose,A.adj,A.sq]
theorem norm [Nonempty X] : ‖A.op‖ = 1 := opNorm_unitary A.unit

theorem raise (a : Bool) : A.op * A.P a = sign a • A.P a := by
  rw [P,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_smul,A.sq,mul_one,
    smul_comm (sign a),smul_add (sign a),smul_smul (sign a),sign_sq,one_smul,add_comm]

theorem adjP (a : Bool) : (A.P a)ᴴ = A.P a := by
  rw [P,conjTranspose_smul,conjTranspose_add,conjTranspose_one,conjTranspose_smul,
    A.adj,sign_star,Complex.star_def,map_div₀,map_one,map_ofNat]

theorem total : ∑ a, A.P a = 1 := by
  rw [Fintype.sum_bool,P,P,← smul_add]
  simp only [sign,if_true,Bool.false_eq_true,if_false,neg_smul,one_smul]
  module

theorem reconstruct : ∑ a, sign a • A.P a = A.op := by
  rw [Fintype.sum_bool,P,P]
  simp only [sign,if_true,Bool.false_eq_true,if_false,neg_smul,one_smul]
  module

theorem orth (a b : Bool) : A.P a * A.P b = if a = b then A.P a else 0 := by
  by_cases he : a = b
  · subst b
    conv_lhs => lhs; rw [P]
    rw [Matrix.smul_mul,Matrix.add_mul,one_mul,Matrix.smul_mul,raise,
      smul_smul,sign_sq,one_smul,if_pos rfl]
    module
  have hn : sign a = -sign b := by cases a <;> cases b <;> simp_all [sign]
  conv_lhs => lhs;rw [P]
  rw [Matrix.smul_mul,Matrix.add_mul,one_mul,Matrix.smul_mul,raise,
    smul_smul,hn,neg_mul,sign_sq,neg_one_smul,add_neg_cancel,smul_zero,if_neg he]

theorem commute {M : Op X} (h : Commute M A.op) (i : Bool) : Commute M (A.P i) :=
  ((Commute.one_right _).add_right (h.smul_right _)).smul_right _

end Control

abbrev Index := Bool × Bool

structure Ends (X : Type) [Fintype X] [DecidableEq X] where
  A : Control X
  B : Control X
  commute : Commute A.op B.op

namespace Ends
variable (F : Ends X)

def P (i : Index) := F.A.P i.1 * F.B.P i.2
theorem swap (a b) : Commute (F.A.P a) (F.B.P b) :=
  F.B.commute (F.A.commute F.commute.symm _).symm _

theorem adjP (i : Index) : (F.P i)ᴴ = F.P i := by
  rw [P,conjTranspose_mul,Control.adjP,Control.adjP,(F.swap _ _).eq.symm]

theorem total : ∑ i,F.P i = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [P,← Matrix.mul_sum,Control.total,mul_one]

theorem orth (i j : Index) : F.P i * F.P j = if i = j then F.P i else 0 := by
  rw [P,P,Matrix.mul_assoc,← Matrix.mul_assoc (F.B.P _),(F.swap _ _).eq.symm,
    Matrix.mul_assoc (F.A.P j.1),← Matrix.mul_assoc,Control.orth,Control.orth]
  split_ifs <;> first | rfl | (simp; done) | grind

theorem proj (i : Index) : F.P i * F.P i = F.P i := by rw [F.orth,if_pos rfl]

theorem positive (i : Index) : (F.P i).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (F.P i)
  rwa [F.adjP,F.proj] at h

theorem norm (i : Index) : ‖F.P i‖ ≤ 1 := projection_norm (F.adjP i) (F.proj i)

theorem onA (i : Index) : F.A.op * F.P i = sign i.1 • F.P i := by
  rw [P,← Matrix.mul_assoc,Control.raise,Matrix.smul_mul]

theorem onB (i : Index) : F.B.op * F.P i = sign i.2 • F.P i := by
  rw [P,← Matrix.mul_assoc,(F.A.commute F.commute.symm _).eq,Matrix.mul_assoc,Control.raise,
    Matrix.mul_smul]

theorem onAB (i : Index) : (F.A.op*F.B.op) * F.P i = (sign i.1*sign i.2) • F.P i := by
  rw [Matrix.mul_assoc,onB,Matrix.mul_smul,onA,smul_smul,mul_comm]

end Ends
end JointAreaLaws.Wire
