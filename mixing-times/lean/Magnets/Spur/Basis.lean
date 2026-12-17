import Magnets.Tiny.Exchange

/-! # The eight eigenvectors of a three-spin exchange chain

The root is the first factor. It occupies the middle of the chain when
m is true. Rows are labelled by the logical spin and a two-bit energy flag.
-/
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

def line (m : Bool) (v : Three) : Three := if m then (v.2.1,v.1,v.2.2) else v

def row (f : Two) (u : Three) : ℤ :=
  if f.1 && f.2 then if u = (false,false,false) then 1 else 0 else
  if u = (true,false,false) then 1 else
  if u = (false,true,false) then (if f.1 then 1 else if f.2 then 0 else -2) else
  if u = (false,false,true) then (if f.2 then -1 else 1) else 0

def raw (m : Bool) : Sq Three := fun v u =>
  let y := line m u
  if v.1 then -row v.2 (!y.1,!y.2.1,!y.2.2) else row v.2 y

def weight (f : Two) : ℤ := if f.1 then (if f.2 then 1 else 3) else if f.2 then 2 else 6
def levels (f : Two) : ℤ := if f.1 then 6 else if f.2 then 4 else 0
def flag (f : Two) : ℤ := if f = a₀ then 1 else 0
def diag (w : Two → ℤ) : Sq Two := fun i k => if i=k then w i else 0
def big (w : Two → ℤ) : Sq Three := kron (idm Bool) (diag w)

def site : Option Bool → Sq Bool → Sq Three
  | none, A => kron A (idm Two)
  | some i, A => kron (idm Bool) (leg i A)

def chain (m : Bool) := plus (times 4 (idm Three)) (plus
  (dot (site none) (site (some false)))
  (dot (site (if m then none else some false)) (site (some true))))

set_option maxRecDepth 3000 in
lemma ortho (m : Bool) : mul (raw m) (adj (raw m)) = big weight := by
  cases m <;> apply eq_of_check <;> decide +kernel

set_option maxRecDepth 5000 in
lemma energy (m : Bool) : mul (raw m) (chain m) = mul (big levels) (raw m) := by
  cases m <;> apply eq_of_check <;> decide +kernel

end Spur
end Chiral.Tiny
end Magnets
