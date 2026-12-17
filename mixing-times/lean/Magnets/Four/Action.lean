import Magnets.Four.Spin

/-! # Infinitesimal rotations in a real basis -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y i j : Λ} {A B C D U V X Y : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}
variable {p q : Direction}

def action {κ : Type} [Fintype κ] (U X : Op κ) := U*X-X*U

lemma action_prod {κ : Type} [Fintype κ] (U X Y : Op κ) :
    action U (X*Y) = action U X * Y + X * action U Y := by
  simp only [action,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  abel

lemma action_trace {κ : Type} [Fintype κ] (U X : Op κ) :
    trace (action U X) = 0 := by rw [action,trace_sub,trace_mul_comm,sub_self]

lemma action_smul {κ : Type} [Fintype κ] (U X : Op κ) (z : ℂ) :
    action U (z • X) = z • action U X := by
  rw [action,action,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

lemma action_zero {κ : Type} [Fintype κ] {U X : Op κ} (p : Commute U X) :
    action U X = 0 := sub_eq_zero.mpr p.eq

def charge (Λ : Finset ι) (Y : Op Bool) := ∑ i : Λ, atSite i Y

lemma site_commute (h : x ≠ y) (Y Z : Op Bool) : Commute (atSite x Y) (atSite y Z) :=
  localOp_disjoint (singleton_subset_iff.mpr x.property) (singleton_subset_iff.mpr y.property)
    (disjoint_singleton.mpr (fun v => h (Subtype.ext v))) _ _

lemma charge_site (x : Λ) (Y Z : Op Bool) :
    action (charge Λ Y) (atSite x Z) = atSite x (action Y Z) := by
  rw [action,charge,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,sum_eq_single x]
  · rw [action,map_sub,map_mul,map_mul]
  · exact fun i _ h => sub_eq_zero.mpr (site_commute h _ _).eq
  · simp

def height (Λ : Finset ι) := charge Λ (pauli 2)
def shift (Λ : Finset ι) := charge Λ (north.mark 1)

lemma height_plus (s : ι → ℝ) (x : Λ) :
    action (height Λ) (plus s x) = (2:ℂ) • plus s x := by
  have e : action (pauli 2) (north.mark 1) = (2:ℂ) • north.mark 1 := by
    ext i j : 1
    cases i <;> cases j <;> norm_num [north,Direction.mark,Direction.perp,Direction.vec,rot,
      vecMulVec_apply,pauli,action,Matrix.mul_apply,
      show (2:Axis) ≠ 0 by decide, show (2:Axis) ≠ 1 by decide]
  rw [height,plus,insert_mark,action_smul,charge_site,e,map_smul,smul_comm]

lemma height_minus (s : ι → ℝ) (x : Λ) :
    action (height Λ) (minus s x) = (-2:ℂ) • minus s x := by
  have e : action (pauli 2) (south.mark 1) = (-2:ℂ) • south.mark 1 := by
    ext i j : 1
    cases i <;> cases j <;> norm_num [south,Direction.mark,Direction.perp,Direction.vec,rot,
      vecMulVec_apply,pauli,action,Matrix.mul_apply,
      show (2:Axis) ≠ 0 by decide, show (2:Axis) ≠ 1 by decide]
  rw [height,minus,insert_mark,action_smul,charge_site,e,map_smul,smul_comm]

lemma shift_plus (s : ι → ℝ) (x : Λ) : action (shift Λ) (plus s x) = 0 := by
  rw [shift,plus,insert_mark,action_smul,charge_site,action_zero (Commute.refl _),
    map_zero,smul_zero]

lemma shift_minus (s : ι → ℝ) (x : Λ) : action (shift Λ) (minus s x) = -pole s x := by
  have e : action (north.mark 1) (south.mark 1) = -pauli 2 := by
    ext i j : 1
    cases i <;> cases j <;> norm_num [south,north,Direction.mark,Direction.perp,Direction.vec,
      rot,vecMulVec_apply,pauli,action,Matrix.mul_apply,
      show (2:Axis) ≠ 0 by decide, show (2:Axis) ≠ 1 by decide]
  rw [shift,minus,insert_mark,action_smul,charge_site,e,map_neg,smul_neg]
  rfl

lemma shift_pole (s : ι → ℝ) (x : Λ) :
    action (shift Λ) (pole s x) = (-2:ℂ) • plus s x := by
  have e : action (north.mark 1) (pauli 2) = (-2:ℂ) • north.mark 1 := by
    ext i j : 1
    cases i <;> cases j <;> norm_num [north,Direction.mark,Direction.perp,Direction.vec,rot,
      vecMulVec_apply,pauli,action,Matrix.mul_apply,
      show (2:Axis) ≠ 0 by decide, show (2:Axis) ≠ 1 by decide]
  rw [shift,pole,basis,onsite,plus,insert_mark,action_smul,charge_site,e,map_smul,smul_comm]

end Magnets.Lee
