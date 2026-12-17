import Magnets.Tiny.Rows

/-! # Quadratic and cubic coefficients on the nonorthogonal singlet basis -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

set_option maxHeartbeats 2000000

theorem normed : wedge oneV oneV = times 768 (wedge basis basis) :=
  eq_of_check (by decide +kernel)

theorem cubic_form : sub (wedge oneV twoV)
    (times 16 (plus (wedge oneV oneW) (wedge oneW oneV))) = plus (times (-92160) (wedge basis basis))
      (times 1024 (wedge basis vecC)) :=
  eq_of_check (by decide +kernel)

end Chiral.Tiny
end Magnets
