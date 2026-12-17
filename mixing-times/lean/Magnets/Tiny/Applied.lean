import Magnets.Tiny.Rows

/-! # Verification of each intermediate column -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

set_option maxHeartbeats 2000000

theorem verifyV : vecV = oneV :=
  eq_of_check (by decide +kernel)

theorem verifyW : vecW = oneW :=
  eq_of_check (by decide +kernel)

theorem verifyVV : sparse coeffV oneV = twoV :=
  eq_of_check (by decide +kernel)

end Chiral.Tiny
end Magnets
