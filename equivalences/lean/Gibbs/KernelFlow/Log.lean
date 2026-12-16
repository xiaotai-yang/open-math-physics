import Gibbs.KernelFlow.Vary

/-! # Differentiate the matrix logarithm without differentiating a choice of eigenvectors -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.KernelFlow
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}

lemma cancel (p : D.PosDef) (t : Segment) :
    ((t:ℝ):ℂ) • (resolvent D t * (D-1)) = 1 - resolvent D t := by
  have w := Loewner.left p t.property
  have l : Loewner.line D t = ((t:ℝ):ℂ) • (D-1) + 1 := by
    rw [Loewner.line,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,smul_sub]
    abel
  rw [l,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul] at w
  exact eq_sub_of_add_eq w

lemma regular (p : D.PosDef) (F : Op μ) :
    vary D 1 (D-1) F 0 F = K D D F := by
  rw [formula (invertible p) (invertible p),vary]
  have idK : kernel (1 : Op μ) = 1 := ContinuousMap.ext fun u =>
    (kernel_at (invertible PosDef.one) u).trans (Loewner.one _)
  simp only [tangent,map_zero,idK,mul_zero,neg_zero,add_zero,mul_one]
  apply congrArg average
  apply ContinuousMap.ext
  intro t
  simp only [ContinuousMap.add_apply,ContinuousMap.neg_apply,ContinuousMap.mul_apply,
    place_at,shift_at,kernel_at (invertible p)]
  rw [neg_mul,Matrix.mul_assoc _ (resolvent D t),Matrix.mul_assoc,
    Matrix.smul_mul,←Matrix.mul_smul,cancel p t]
  noncomm_ring

theorem logarithm (d : HasDerivAt f F s) (p : (f s).PosDef) :
    HasDerivAt (fun t => lg (f t)) (K (f s) (f s) F) s := by
  rw [←regular p]
  exact hasDeriv d (hasDerivAt_const s 1) (d.sub_const 1) p PosDef.one

end Gibbs.KernelFlow
