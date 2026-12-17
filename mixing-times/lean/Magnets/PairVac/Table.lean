import Magnets.Tiny.Exchange

/-! # Exact two-spin singlet correlations -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Purity Double

namespace PairVac
variable {i k : Bool} {a b : Axis}

def p4 := sub (idm Two) (dot (leg false) (leg true))

def parity (i k : Bool) : ℤ := if i=k then 1 else -1

def entry2 (i k : Bool) (a b : Axis) : ℤ :=
  if a=b then (if a=1 then -4 else 4) * parity i k else 0

lemma self_adj : adj p4 = p4 := by
  apply eq_of_check
  decide +kernel

lemma square : mul p4 p4 = times 4 p4 := by
  apply eq_of_check
  decide +kernel

lemma vanishes (i : Bool) (a : Axis) :
    mul (mul p4 (leg i (atAxis a))) p4 = zeros Two Two := by
  cases i <;> fin_cases a <;> apply eq_of_check <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
lemma pair (i k : Bool) (a b : Axis) :
    mul (mul p4 (mul (leg i (atAxis a)) (leg k (atAxis b)))) p4 =
      times (entry2 i k a b) p4 := by
  cases i <;> cases k <;> fin_cases a <;> fin_cases b <;>
    apply eq_of_check <;> decide +kernel

end PairVac
end Chiral.Tiny
end Magnets
