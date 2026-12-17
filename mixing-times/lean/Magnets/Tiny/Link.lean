import Magnets.Tiny.Codes

/-! # Two tetrahedra and the exact bond coefficients

An exchange XX + YY + ZZ acts as twice a transposition minus the
identity. The sparse formula below avoids dense 256 by 256 products.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}


def read (i : Two) (u : Four) :=
  if i.1 then if i.2 then u.2.2 else u.2.1
  else if i.2 then u.1.2 else u.1.1

def put (i : Two) (u : Four) (b : Bool) : Four :=
  if i.1 then (u.1,if i.2 then (u.2.1,b) else (b,u.2.2))
  else (if i.2 then (u.1.1,b) else (b,u.1.2),u.2)

def cross (i k : Two) (u : Eight) : Eight :=
  (put i u.1 (read k u.2),put k u.2 (read i u.1))

def coeffV (i k : Two) : ℤ :=
  if i = a₀ then if k = a₀ then 13 else 17
  else if k = a₀ then 17 else if i = k then 21 else 13

def coeffW (i k : Two) : ℤ := if i = k then -3 else 1

def sparse (f : Two → Two → ℤ) (A : Table Eight β) : Table Eight β :=
  subtotal fun i => subtotal fun k => fun u b =>
    f i k * (2 * A (cross i k u) b - A u b)

def basis := kron singlets singlets
def vecV := sparse coeffV basis
def vecW := sparse coeffW basis
def vecC := kron (mul c2 singlets) (mul c2 singlets)

def wedge (A B : Table Eight Two) := mul (adj A) B

end Chiral.Tiny
end Magnets
