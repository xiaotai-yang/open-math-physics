import Magnets.Four.Window
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Differentiating a noncommuting exponential along a line

The exact difference quotient is an integral with two different
generators. Sending one generator to the other gives the derivative.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
namespace Interpolate
variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]
  {X Y H W : M} {x y t u v r Z K : ℝ}

def flow (H : M) (t : ℝ) := NormedSpace.exp (t • H)

omit [CompleteSpace M] in
lemma flow_zero (H : M) : flow H 0 = 1 := by simp [flow]

lemma flow_cont : Continuous (fun z : M × ℝ => flow z.1 z.2) := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ M
  exact NormedSpace.exp_continuous.comp (continuous_snd.smul continuous_fst)

lemma move (H W : M) (x t r : ℝ) :
    HasDerivAt (fun u => flow (H+x • W) u * flow H (t-u))
      (x • (flow (H+x • W) r * W * flow H (t-r))) r := by
  have a := hasDerivAt_exp_smul_const (H+x • W) r
  have b := (hasDerivAt_exp_smul_const' H (t-r)).scomp r ((hasDerivAt_id' r).const_sub t)
  convert a.fun_mul b using 1
  unfold flow
  simp only [Function.comp_apply,neg_smul,one_smul,mul_add,mul_smul_comm,add_mul,smul_mul_assoc,
    mul_neg,← mul_assoc]
  abel

def mix (H W : M) (t x r : ℝ) := flow (H+x • W) r * W * flow H (t-r)

lemma mix_cont (H W : M) (t : ℝ) : Continuous (Function.uncurry (mix H W t)) := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ M
  have := NormedSpace.exp_continuous (𝔸:=M)
  unfold Function.uncurry mix flow
  fun_prop

lemma mix_diff (H W : M) (t x : ℝ) :
    flow (H+x • W) t - flow H t = x • ∫ r in (0:ℝ)..t, mix H W t x r := by
  have m : Continuous (mix H W t x) :=
    (mix_cont H W t).comp (continuous_const.prodMk continuous_id')
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=t) (f':=fun r => x • mix H W t x r)
    (fun r _ => move H W x t r) ((continuous_const.smul m).intervalIntegrable 0 t)
  simpa only [intervalIntegral.integral_smul,sub_self,sub_zero,flow_zero,mul_one,one_mul]
    using e.symm

end Interpolate
end Magnets.Lee
