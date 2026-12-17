import Magnets.Spur.Basis

/-! # Logical Pauli matrices at all three ports -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Purity Double

namespace Spur
variable {m : Bool} {l : Option Bool} {a : Axis}

def coefficient (m : Bool) (l : Option Bool) : ℤ :=
  if l = (if m then none else some false) then -2 else 4

def gain (m : Bool) (l : Option Bool) : ℝ :=
  if l = (if m then none else some false) then -3 else 3/2

lemma normalization (m : Bool) (l : Option Bool) :
    (gain m l:ℂ) * coefficient m l = 6 ∧ |gain m l| ≤ 3 := by
  unfold gain coefficient
  split_ifs <;> norm_num

def low (m : Bool) : Sq Three := fun i k => if i.2 = a₀ then raw m i k else 0

lemma low_eq (m : Bool) : low m = mul (big flag) (raw m) := by
  cases m <;> apply eq_of_check <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
lemma signal (m : Bool) (l : Option Bool) (a : Axis) :
    mul (mul (low m) (site l (atAxis a))) (adj (low m)) =
      times (coefficient m l) (kron (atAxis a) (diag flag)) := by
  cases m <;> rcases l with _|(_|_) <;> fin_cases a <;>
    apply eq_of_check <;> decide +kernel

end Spur
end Chiral.Tiny
end Magnets
