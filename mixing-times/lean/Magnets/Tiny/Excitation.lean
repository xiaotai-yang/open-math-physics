import Magnets.Tiny.Codes

/-! # A single spin maps singlets to the unit excitation sector -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

set_option maxHeartbeats 2000000

theorem p6_spin (i : Two) (a : Axis) :
    mul p6 (mul (port i (atAxis a)) singlets) = zeros Four Bool := by
  rcases i with ⟨_|_,_|_⟩ <;> fin_cases a <;> apply eq_of_check <;> decide +kernel

theorem q12_spin (i : Two) (a : Axis) :
    mul q12 (mul (port i (atAxis a)) singlets) = zeros Four Bool := by
  rcases i with ⟨_|_,_|_⟩ <;> fin_cases a <;> apply eq_of_check <;> decide +kernel

end Chiral.Tiny
end Magnets
