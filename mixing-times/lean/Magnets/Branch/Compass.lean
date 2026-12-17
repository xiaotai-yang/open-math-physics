import Magnets.Branch.State

/-!
# Four real directions

Writing the oriented nilpotents as positive multiples of J ± X and
J ± Z will control both signs of a real covariance.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}

def Facing (s : ι → ℝ) (i : Λ) (A : Op (Bits Λ)) :=
  ∃ (p : Direction) (t : ℝ), 0 < t ∧ (t:ℂ) • insert s i p = (s i.val:ℂ) • (J i + A)

lemma facing_of (s : ι → ℝ) (i : Λ) (p : Direction) {Y : Op Bool} (h : 0 < t)
    (e : (t:ℂ) • p.mark 1 = pauli 2 * pauli 0 + Y) : Facing s i (atSite i Y) := by
  refine ⟨p,t,h,?_⟩
  rw [insert_mark,smul_comm,← map_smul,e,map_add,map_mul]
  rfl

lemma face_x (s : ι → ℝ) (i : Λ) : Facing s i (σX i) := by
  apply facing_of s i north (by norm_num : (0:ℝ)<2)
  ext a b : 1
  cases a <;> cases b <;> norm_num [north,Direction.mark,Direction.perp,Direction.vec,
    rot,vecMulVec_apply,pauli,Matrix.mul_apply,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]

lemma face_nx (s : ι → ℝ) (i : Λ) : Facing s i (-σX i) := by
  rw [σX,onsite,← map_neg]
  apply facing_of s i south (by norm_num : (0:ℝ)<2)
  ext a b : 1
  cases a <;> cases b <;> norm_num [south,Direction.mark,Direction.perp,Direction.vec,
    rot,vecMulVec_apply,pauli,Matrix.mul_apply,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]

lemma face_z (s : ι → ℝ) (i : Λ) : Facing s i (σZ i) := by
  apply facing_of s i ⟨1,1,by norm_num⟩ (by norm_num : (0:ℝ)<1)
  ext a b : 1
  cases a <;> cases b <;> norm_num [Direction.mark,Direction.perp,Direction.vec,
    rot,vecMulVec_apply,pauli,Matrix.mul_apply,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]

lemma face_nz (s : ι → ℝ) (i : Λ) : Facing s i (-σZ i) := by
  rw [σZ,onsite,← map_neg]
  apply facing_of s i ⟨1,-1,by norm_num⟩ (by norm_num : (0:ℝ)<1)
  ext a b : 1
  cases a <;> cases b <;> norm_num [Direction.mark,Direction.perp,Direction.vec,
    rot,vecMulVec_apply,pauli,Matrix.mul_apply,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]

end Magnets.Lee
