import Gibbs.Exchange.Payment

/-! # Placing two independent exterior registers in one space -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Exchange
open Double Remote Replica

variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {U X Y : Op μ}

open CompactChange

lemma first_register [Nonempty μ] [Nonempty κ] :
    CompactChange.Register ((leftOp (ι × κ) μ).comp (leftOp ι κ)) := by
  have e : (leftOp (ι × κ) μ).comp (leftOp ι κ) =
      (renameOp (Equiv.prodAssoc ι κ μ)).comp (leftOp ι (κ × μ)) := by
    ext A : 1
    ext ⟨⟨x,a⟩,s⟩ ⟨⟨y,b⟩,t⟩ : 1
    change A x y * (1:Op κ) a b * (1:Op μ) s t = A x y * (1:Op (κ × μ)) (a,s) (b,t)
    rw [←one_kronecker_one,kronecker_apply,mul_assoc]
  rw [e]
  exact register_left.transport _

lemma second_register [Nonempty μ] [Nonempty κ] :
    CompactChange.Register ((rightOp μ (ι × κ)).comp (leftOp ι κ)) :=
  first_register.transport (Equiv.prodComm μ (ι × κ))

lemma apart (A : Op ι) (B : Op μ) :
    Commute (leftOp ι μ A) (rightOp ι μ B) := by
  rw [Commute, SemiconjBy,left_test,right_test,←mul_kronecker_mul,←mul_kronecker_mul,
    one_mul,mul_one,mul_one,one_mul]

variable [Nonempty ι] [Nonempty μ]

lemma left_pair (D : Energy ι) (E : Energy μ) (X : Op ι) :
    (D.pair E).gibbs.mean (leftOp ι μ X) = D.gibbs.mean X := by
  rw [Energy.pair_gibbs,left_test,State.prod_mean,State.mean_one,mul_one]

lemma right_pair (D : Energy ι) (E : Energy μ) (X : Op μ) :
    (D.pair E).gibbs.mean (rightOp ι μ X) = E.gibbs.mean X := by
  rw [Energy.pair_gibbs,right_test,State.prod_mean,State.mean_one,one_mul]

end Gibbs.Exchange
