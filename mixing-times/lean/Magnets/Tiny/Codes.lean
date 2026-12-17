import Magnets.Tiny.Spin

/-! # Two singlets and the symmetric subspace

The singlet Gram matrix is [[4,2],[2,4]]. Thus six times the
orthogonal projector is G [[2,-1],[-1,2]] Gᵀ. The fully symmetric
projection has constant entries within each Hamming weight.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}


def wt (a : Four) :=
  (a.1.1.toNat + a.1.2.toNat) + (a.2.1.toNat + a.2.2.toNat)
def q12 : Sq Four := fun a b =>
  if wt a = wt b then if wt a = 2 then 2 else if wt a = 1 || wt a = 3 then 3 else 12
  else 0

def c2 : Sq Four := fun a b =>
  singlets a false * singlets b true - singlets a true * singlets b false

def r6 : Sq Four := fun a b => p6 a b - 3 * singlets a false * singlets b false

def mount (i : Two) (A : Sq Bool) (B : Table Four β) : Table Four β :=
  mul (port i A) B

def atAxis (a : Axis) : Sq Bool := if a=0 then x else if a=1 then j else z

end Chiral.Tiny
end Magnets
