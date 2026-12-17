import Gibbs.Geometry.Pauli

/-! # Certified enumeration for the small integer spin calculations

The kernel only needs integer arithmetic and recursion on products of bits.
There is no external numerical oracle.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]


class Scan (α : Type) [Fintype α] where
  total : (α → ℤ) → ℤ
  test : (α → Bool) → Bool
  sum : ∀ f, total f = ∑ i, f i
  iff : ∀ f, test f = true ↔ ∀ i, f i = true

instance : Scan Bool where
  total f := f true + f false
  test f := f false && f true
  sum _ := (Fintype.sum_bool _).symm
  iff _ := by simp [Bool.forall_bool]

instance [Scan α] [Scan β] : Scan (α × β) where
  total f := Scan.total fun a => Scan.total fun b => f (a,b)
  test f := Scan.test fun a => Scan.test fun b => f (a,b)
  sum _ := by simp only [Scan.sum,Fintype.sum_prod_type]
  iff _ := by simp only [Scan.iff,Prod.forall]

abbrev Two := Bool × Bool
abbrev Three := Bool × Two
abbrev Four := Two × Two
abbrev Eight := Four × Four

abbrev Table (α β : Type) := α → β → ℤ
abbrev Sq (α : Type) := Table α α

def check [Scan α] [Scan β] (A B : Table α β) :=
  Scan.test fun i => Scan.test fun j => A i j == B i j

def plus (A B : Table α β) : Table α β := fun i j => A i j + B i j
def sub (A B : Table α β) : Table α β := fun i j => A i j - B i j
def times (z : ℤ) (A : Table α β) : Table α β := fun i j => z * A i j
def adj (A : Table α β) : Table β α := fun j i => A i j
def mul [Scan β] (A : Table α β) (B : Table β γ) : Table α γ :=
  fun i j => Scan.total fun k => A i k * B k j
def kron (A : Table α β) (B : Table ι κ) : Table (α × ι) (β × κ) :=
  fun i j => A i.1 j.1 * B i.2 j.2
def zeros (α β : Type) : Table α β := fun _ _ => 0
def idm (α : Type) [DecidableEq α] : Sq α := fun i j => if i=j then 1 else 0

omit [DecidableEq α] [DecidableEq β] in
lemma eq_of_check [Scan α] [Scan β] {A B : Table α β} (h : check A B = true) : A = B := by
  funext i j
  exact eq_of_beq ((Scan.iff _).mp ((Scan.iff _).mp h i) j)

end Chiral.Tiny
end Magnets
