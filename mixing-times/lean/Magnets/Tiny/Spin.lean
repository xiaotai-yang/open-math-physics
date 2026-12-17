import Magnets.Tiny.Scan

/-! # Integer matrices for single spins and tetrahedra

The real antisymmetric matrix j is iY. In real arithmetic
XX + YY + ZZ therefore has a minus sign in its middle term.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def x : Sq Bool := fun i j => if i = j then 0 else 1
def j : Sq Bool := fun i j => if i = j then 0 else if i then -1 else 1
def z : Sq Bool := fun i j => if i = j then if i then -1 else 1 else 0
def leg (i : Bool) (A : Sq Bool) : Sq Two :=
  if i then kron (idm Bool) A else kron A (idm Bool)
def port (i : Two) (A : Sq Bool) : Sq Four :=
  if i.1 then kron (idm Two) (leg i.2 A) else kron (leg i.2 A) (idm Two)

def dot [Scan α] (A B : Sq Bool → Sq α) : Sq α :=
  plus (sub (mul (A x) (B x)) (mul (A j) (B j))) (mul (A z) (B z))

def inside (i k : Two) := dot (port i) (port k)
def vertex (a b : Bool) : Two := (a,b)
abbrev a₀ : Two := (false,false)
abbrev a₁ : Two := (false,true)
abbrev a₂ : Two := (true,false)
abbrev a₃ : Two := (true,true)

def subtotal {α β : Type} (f : Two → Table α β) : Table α β :=
  plus (plus (f a₀) (f a₁)) (plus (f a₂) (f a₃))

def tetra := plus (plus (inside a₀ a₁) (inside a₀ a₂))
  (plus (plus (inside a₀ a₃) (inside a₁ a₂)) (plus (inside a₁ a₃) (inside a₂ a₃)))
def d4 : Sq Four := plus (times 6 (idm Four)) tetra

def sign (a b : Bool) : ℤ := j a b
def singlets : Table Four Bool := fun a b =>
  if b then sign a.1.1 a.2.1 * sign a.1.2 a.2.2
  else sign a.1.1 a.1.2 * sign a.2.1 a.2.2

def metric : Sq Bool := fun a b => if a=b then 2 else -1
def p6 : Sq Four := mul (mul singlets metric) (adj singlets)
def chi4 := sub (mul (inside a₀ a₁) (inside a₀ a₂)) (mul (inside a₀ a₂) (inside a₀ a₁))

end Chiral.Tiny
end Magnets
