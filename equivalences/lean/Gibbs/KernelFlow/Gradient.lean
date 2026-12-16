import Gibbs.KernelFlow.AverageOrder

/-! # The derivative in the first denominator as a single positive test -/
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

def integrandD (D S A : Op μ) :=
  kernel D * (shift A * kernel S * place Aᴴ) * kernel D

def gradient (D S A : Op μ) := average (integrandD D S A)

lemma at_time (p : D.PosDef) (q : S.PosDef) (A : Op μ) (t : Segment) :
    integrandD D S A t = resolvent D t *
      (((t:ℝ):ℂ) • (A * resolvent S t * Aᴴ)) * resolvent D t := by
  simp only [integrandD,ContinuousMap.mul_apply,kernel_at (invertible p),
    kernel_at (invertible q),shift_at,place_at,Matrix.smul_mul]

omit [DecidableEq μ] in
lemma cyclic (n : X.IsHermitian) (m : U.IsHermitian) (A F : Op μ) (s : ℝ) :
    pair A (X * ((s:ℂ) • F) * X * A * U) =
      pair F (X * ((s:ℂ) • (A * U * Aᴴ)) * X) := by
  rw [Skew.symm F,pair,pair]
  simp only [conjTranspose_mul,conjTranspose_smul,n.eq,m.eq,conjTranspose_conjTranspose,
    Complex.star_def,Complex.conj_ofReal,Matrix.mul_smul,Matrix.smul_mul,trace_smul,
    Matrix.mul_assoc]
  rw [trace_mul_cycle' Aᴴ X,Matrix.mul_assoc F,trace_mul_comm F]
  simp only [Matrix.mul_assoc]

lemma derivative_D (p : D.PosDef) (q : S.PosDef) (A F : Op μ) :
    pair A (average (tangent D F * place A * kernel S)) = -pair F (gradient D S A) := by
  rw [gradient,←pair_neg,←map_neg]
  apply swap
  intro t
  rw [ContinuousMap.neg_apply,at_time p q]
  simp only [tangent,ContinuousMap.mul_apply,ContinuousMap.neg_apply,kernel_at (invertible p),
    kernel_at (invertible q),place_at,shift_at,neg_mul,pair_neg]
  exact congrArg Neg.neg (cyclic (floor_pos p t.property).isHermitian
    (floor_pos q t.property).isHermitian _ _ _)

end Gibbs.KernelFlow
