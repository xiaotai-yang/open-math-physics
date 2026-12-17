import Magnets.Replica.Transfer

/-! # The physical correlation controlling both copies -/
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

lemma ladder (s : ι → ℝ) (x : Λ) : (s x.val:ℂ) • J x = plus s x + minus s x := by
  have e : pauli 2 * pauli 0 = north.mark 1 + south.mark 1 := by
    ext i j : 1
    cases i <;> cases j <;> norm_num [north,south,Direction.mark,Direction.perp,
      Direction.vec,rot,vecMulVec_apply,pauli,Matrix.mul_apply,show (2:Axis) ≠ 0 by decide,
      show (2:Axis) ≠ 1 by decide]
  rw [J,σZ,σX,onsite,onsite,← map_mul,e,map_add,smul_add,plus,minus,insert_mark,insert_mark]

lemma ladder_pair (h : Fixed A) (Z : ℝ) (s : ι → ℝ) (x y : Λ) :
    -(s x.val*s y.val)*av Z (A*(J x*J y)) = 2*g Z s A 1 x y := by
  have u : ((s x.val*s y.val:ℝ):ℂ) • (J x * J y) =
      (plus s x + minus s x)*(plus s y + minus s y) := by
    rw [← ladder,← ladder,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_mul]
  have n := ((h.wt.mul (Weight.plus s x)).mul (Weight.plus s y)).vanish (by norm_num) Z
  have m := ((h.wt.mul (Weight.minus s x)).mul (Weight.minus s y)).vanish (by norm_num) Z
  have k := g_alt h Fixed.one Z s x y
  rw [neg_mul,← av_smul,← Matrix.mul_smul,u,← Matrix.mul_assoc]
  simp only [Matrix.mul_add,Matrix.add_mul,av_add,g,mul_one] at k ⊢
  linarith only [k,n,m]

end Magnets.Lee
