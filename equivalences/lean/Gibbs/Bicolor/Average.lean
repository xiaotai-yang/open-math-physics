import Gibbs.Bicolor.Probe

/-! # Identifying the normalized insertion with the Gibbs expectation -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}
variable {U V P Q : Flags d} {x y : Site d}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {Z : Code Λ} {p q c : ℝ} {H J E : Op (Bits Λ)} {F : Region d → Op (Bits Λ)}
open Marked Mask
variable {D W : Interaction d} {g : ℝ}

lemma shadow_trace (d : H.IsHermitian) (v : ∀ U ⊆ Λ, 0 ≤ F U) (Q : Op (Bits Λ)) (p : ℝ) :
    trace (NormedSpace.exp (-H) * Dilute.Z (pay p (probe (columns H F) Q)) Λ) =
      trace (shadow H Q * Dilute.Z (pay p F) Λ) := by
  rw [Dilute.Z,Dilute.Z,Finset.mul_sum,Finset.mul_sum,trace_sum,trace_sum]
  refine sum_congr rfl fun U i => ?_
  rw [pay,pay,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul,probe,columns,
    column_trace d (v _ (mem_powerset.mp i))]

end Gibbs.Bicolor

