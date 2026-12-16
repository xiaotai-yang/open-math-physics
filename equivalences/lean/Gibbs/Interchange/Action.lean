import Gibbs.Interchange.Involution
import Gibbs.Direct.Input

/-! # The same involution exchanges arbitrary amplitudes and fixes the reference -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Interchange
open Register Purity Alignment Double Remote Refinement
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]
  {A B : Op μ} {W V : Op (μ × κ)} {X : Op (μ × μ × κ)} {a b c C ε δ : ℝ}


lemma front (W : Op (μ × κ)) (A : Op μ) (Y : Op (μ × κ)) :
    act (mounted W) (A ⊗ₖ Y) = A ⊗ₖ act W Y := by
  rw [mounted,act,act,right_test,conjTranspose_kronecker,conjTranspose_one,
    ←mul_kronecker_mul,←mul_kronecker_mul,one_mul,mul_one]

lemma formula_on_input {Ω : Op (μ × κ)} {T : Op κ} (h : act W Ω = B ⊗ₖ T)
    (A : Op μ) : act (change W) (A ⊗ₖ Ω) = B ⊗ₖ back W (A ⊗ₖ T) := by
  rw [formula,front,h,exchange,mounted,back_tensor]

lemma preserves_reference {Ω : Op (μ × κ)} {T : Op κ}
    (w : W ∈ unitary _) (h : act W Ω = B ⊗ₖ T) :
    act (change W) (B ⊗ₖ Ω) = B ⊗ₖ Ω := by
  rw [formula_on_input h,←h,Direct.undo_act w]

lemma read {Ω : Op (μ × κ)} {T : Op κ} (h : act W Ω = B ⊗ₖ T)
    (A : Op μ) (Y : Op (μ × κ)) :
    trace ((A ⊗ₖ Ω) * act (change W) (mounted Y)) =
      trace B * trace ((A ⊗ₖ T) * act W Y) := by
  have e {ι : Type} [Fintype ι] [DecidableEq ι] (X Z U : Op ι) :
      trace (X * act U Z) = trace (back U X * Z) := by
    rw [act,back,←Matrix.mul_assoc,trace_mul_comm _ Uᴴ]
    simp only [Matrix.mul_assoc]
  have y : back (change W) (A ⊗ₖ Ω) = act (change W) (A ⊗ₖ Ω) := by
    rw [back,act,herm]
  rw [e,y,formula_on_input h,mounted,right_test,←mul_kronecker_mul,mul_one,trace_kronecker]
  rw [e (A ⊗ₖ T) Y W]

end Gibbs.Interchange
