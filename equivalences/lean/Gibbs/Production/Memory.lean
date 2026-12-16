import Gibbs.Production.Balance
import Gibbs.Remote.Tensor

/-! # Detailed balance with an arbitrary independent memory -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

lemma root_prod (B : State μ) (T : State κ) :
    (B.prod T).eval sqrt = B.eval sqrt ⊗ₖ T.eval sqrt := by
  simp only [State.prod,State.eval,conjTranspose_kronecker,mul_kronecker_mul,
    diagonal_kronecker_diagonal,Real.sqrt_mul (B.pos _),Complex.ofReal_mul]

lemma tilt_prod (B : State μ) (T : State κ) (A : Op μ) (C : Op κ) :
    tilt (B.prod T) (A ⊗ₖ C) = tilt B A ⊗ₖ tilt T C := by
  simp only [tilt,root_prod,mul_kronecker_mul]

lemma tilt_swap (B : State μ) (A C : Op μ) : trace (tilt B A * C) = trace (tilt B C * A) := by
  rw [tilt,tilt,cyclic,trace_mul_comm A]

lemma tilt_add (B : State μ) (A C : Op μ) : tilt B (A+C) = tilt B A + tilt B C := by
  rw [tilt,tilt,tilt,Matrix.mul_add,Matrix.add_mul]

lemma Balanced.extend (h : Balanced L B) (T : State κ) : Balanced (amplify L κ) (B.prod T) := by
  intro A C
  induction A using Remote.tensor_induction with
  | zero => simp [tilt]
  | add A A' a b => rw [tilt_add,map_add,Matrix.add_mul,Matrix.mul_add,trace_add,trace_add,a,b]
  | tensor X Y =>
    induction C using Remote.tensor_induction with
    | zero => simp [tilt]
    | add C C' a b => rw [tilt_add,map_add,Matrix.add_mul,Matrix.mul_add,trace_add,trace_add,a,b]
    | tensor W Z =>
      simp only [tilt_prod,amplify_tensor,←mul_kronecker_mul,trace_kronecker]
      rw [h X W,tilt_swap T Y Z]

end Gibbs.Production
