import Gibbs.Marked.Picture

/-! # Exact separation of two changes at commuting pieces of the reference -/
noncomputable section
open Finset Gibbs.Mask Gibbs.Dilute Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.Marked
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D V H W : Op ι} {a b s t : ℝ}

lemma time_commute (h : Commute D H) (a b : ℝ) : Commute (time a D) (time b H) :=
  ((h.smul_left a).smul_right b).exp_left.exp_right

lemma move_drop (c : Commute D H) (f : Commute V H) (t : ℝ) :
    move (D+H) t V = move D t V := by
  have g : Commute (time t H) V := (f.smul_right t).exp_right.symm
  rw [move,time_add c,add_comm D H,time_add c.symm,Matrix.mul_assoc _ _ V,
    g.eq,← Matrix.mul_assoc,
    ← Matrix.mul_assoc _ V (time t H),Matrix.mul_assoc _ (time t H),opposite,Matrix.mul_one]
  rfl

lemma pair (a : Commute D H) (b : Commute D W) (c : Commute V H) (e : Commute V W) :
    relative (D+H) (V+W) = relative D V * relative H W := by
  have h := (a.add_right b).add_left (c.add_right e)
  have u : Commute (time (1/2) H) (exp (-(D+V))) :=
    (((a.symm.add_right c.symm).neg_right.smul_left _).exp_left.exp_right)
  have v : Commute (exp (-(H+W))) (time (1/2) D) :=
    (((a.add_right b).symm.neg_left.smul_right _).exp_left.exp_right)
  rw [relative,time_add a,add_add_add_comm,neg_add,
    Matrix.exp_add_of_commute _ _ h.neg_left.neg_right,u.mul_mul_mul_comm,
    ((time_commute a.symm _ _).mul_left v).mul_mul_mul_comm]
  rfl

lemma rel_drop (c : Commute D H) (f : Commute V H) :
    relative (D+H) V = relative D V := by
  simpa only [add_zero,rel_nil,Matrix.mul_one] using pair c (Commute.zero_right _)
    f (Commute.zero_right _)


end Gibbs.Marked
