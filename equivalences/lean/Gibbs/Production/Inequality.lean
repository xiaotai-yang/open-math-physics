import Gibbs.Production.Strip
import Gibbs.Production.Derivative
import Gibbs.Production.Dissipation

/-! # Entropy dissipation controls the square-root Dirichlet energy -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

/-- The sharp strip constant follows directly at generator level. -/
theorem endpoint (p : B.Faithful) (q : S.Faithful) (d : Square L)
    (u : L 1 = 0) (r : Balanced L B) :
    π * mid L B S ≤ rate L B S :=
  Endpoint.slope (path_diff L B S) (strip L B S) (path_symm r S)
    (fun _ => edge_sign p q d u) (path_zero u B S) (derivative p q u)

end Gibbs.Production
