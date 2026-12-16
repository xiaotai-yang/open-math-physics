import Gibbs.Production.Inequality
import Gibbs.Production.Memory

/-! # Endpoint estimates for the exact CKG generator -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

open CKG
variable {ι : Type} [Fintype ι] [Nonempty μ] {P : ι → Op μ}

theorem ckg (D : Energy μ) (h : ∀ i, (P i).IsHermitian) (q : S.Faithful) :
    π * mid (generator D P) D.gibbs S ≤ rate (generator D P) D.gibbs S :=
  endpoint D.faithful q (ckg_square D P) (unital D P) (ckg_balance D h)

theorem idle (D : Energy μ) (h : ∀ i, (P i).IsHermitian) {T : State κ} (p : T.Faithful)
    {W : State (μ × κ)} (q : W.Faithful) :
    π * mid (amplify (generator D P) κ) (D.gibbs.prod T) W ≤
      rate (amplify (generator D P) κ) (D.gibbs.prod T) W :=
  endpoint (D.gibbs.prod_faithful T D.faithful p) q
    (ckg_extend D P) (amp_unit (unital D P)) ((ckg_balance D h).extend T)

end Gibbs.Production
