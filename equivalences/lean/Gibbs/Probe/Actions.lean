import Gibbs.Probe.Functional

/-! # Left and right multiplication shift the two Gibbs endpoints -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Probe
open Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement Insertion Triple
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q H : Op μ} {ξ : State ι} {Y : Op (μ × μ)}
  {X U V : Op ((μ × μ) × ι)} {a b c δ ε K J γ θ : ℝ}

lemma tensor (H : Op μ) (ξ : State ι) (h : U ∈ unitary _) (A B : Op μ) :
    test H ξ h (X * pull h (leftOp (μ × μ) ι (A ⊗ₖ B))) =
      vary H ξ h X (A*halfGibbs H*Bᵀ) := by
  rw [evaluate,varying,map_mul,turn_pull,←Matrix.mul_assoc,trace_mul_comm _
    (leftOp _ _ _),←Matrix.mul_assoc,left_test,←mul_kronecker_mul,one_mul,dyad_tensor]

lemma left (H : Op μ) (ξ : State ι) (h : U ∈ unitary _) (X : Op ((μ × μ) × ι)) (A : Op μ) :
    test H ξ h (X * pull h (leftOp _ _ (leftOp μ μ A))) =
      vary H ξ h X (A*halfGibbs H) := by
  rw [left_test A,tensor,transpose_one,mul_one]

lemma right (H : Op μ) (ξ : State ι) (h : U ∈ unitary _) (X : Op ((μ × μ) × ι)) (A : Op μ) :
    test H ξ h (X * pull h (leftOp _ _ (rightOp μ μ Aᵀ))) =
      vary H ξ h X (halfGibbs H*A) := by
  rw [right_test,tensor,transpose_transpose,one_mul]

lemma residual (H : Op μ) (ξ : State ι) (h : U ∈ unitary _) (X : Op ((μ × μ) × ι)) (A B : Op μ) :
    test H ξ h (X * pull h (leftOp _ _ (Parent.difference A B))) =
      vary H ξ h X (A*halfGibbs H - halfGibbs H*B) := by
  rw [Parent.difference,map_sub,map_sub,Matrix.mul_sub,map_sub,left,right,map_sub]

end Gibbs.Probe
