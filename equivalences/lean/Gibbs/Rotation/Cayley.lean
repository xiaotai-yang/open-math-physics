import Gibbs.Rotation.Column

/-! # A unitary rotation by the Cayley transform -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ σ ω : State μ} {P Q A B Y X U V : Op μ} {δ ε η : ℝ}

/-- Solving a linear equation suffices. No matrix exponential estimates
or dimension-dependent approximations are needed. -/
lemma solve_skew (h : Bᴴ = -B) :
    ∃ U : Op μ, U ∈ unitary _ ∧ U - 1 = (U+1)*B := by
  let A := 1-B
  have a : Aᴴ = 1+B := by rw [show A = _ from rfl,conjTranspose_sub,
    conjTranspose_one,h,sub_neg_eq_add]
  have b : Aᴴ*A = 1+Bᴴ*B := by
    change Aᴴ*(1-B) = _
    rw [a,h,Matrix.add_mul,one_mul,Matrix.mul_sub,mul_one,neg_mul]
    abel
  have e : Aᴴ*A = A*Aᴴ := by
    unfold A
    rw [conjTranspose_sub,conjTranspose_one,h,sub_neg_eq_add,Matrix.add_mul,
      Matrix.sub_mul,one_mul,one_mul,Matrix.mul_sub,Matrix.mul_add,mul_one]
    abel
  have v : IsUnit (Aᴴ*A) := by
    rw [b]
    exact (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self B)).isUnit
  have l : IsUnit A := isUnit_of_mul_isUnit_right v
  have r : IsUnit Aᴴ := isUnit_of_mul_isUnit_left v
  let U := Aᴴ * (↑(l.unit⁻¹) : Op μ)
  have t : U*A = Aᴴ := by
    unfold U
    rw [Matrix.mul_assoc,show (↑(l.unit⁻¹) : Op μ)*A = 1 from l.unit.inv_val,mul_one]
  have z : Uᴴ*U = 1 := by
    apply r.mul_left_cancel
    apply l.mul_right_cancel
    have x := congrArg conjTranspose t
    rw [conjTranspose_mul,conjTranspose_conjTranspose] at x
    rw [← Matrix.mul_assoc Aᴴ Uᴴ,x,Matrix.mul_assoc,t,mul_one,e]
  refine ⟨U,⟨z,mul_eq_one_comm.mp z⟩,?_⟩
  rw [a] at t
  change U*(1-B) = _ at t
  rw [Matrix.mul_sub,mul_one] at t
  rw [Matrix.add_mul,one_mul]
  nth_rw 1 [sub_eq_iff_eq_add.mp t]
  abel

end Rotation
end Gibbs
