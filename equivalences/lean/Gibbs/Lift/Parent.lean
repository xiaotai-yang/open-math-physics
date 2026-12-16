import Gibbs.Lift.Arms

/-! # The lifted drift is the negative generator on the cyclic family -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Lift
open Alignment CkgGap Double Production Binning
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {L : Generator μ} {A B C P X Y G : Op μ} {V : ι → Op μ}
  {M N Z : Op (μ × μ)}

def cross (D : Energy μ) (V : Op μ) := row Vᴴ * col D V

def parent (D : Energy μ) (G : Op μ) (V : ι → Op μ) :=
  row Gᴴ + col D G - ∑ i, cross D (V i)

def Implements (D : Energy μ) (L : Generator μ) (Z : Op (μ × μ)) [Nonempty μ] : Prop :=
  ∀ X, Z * ket D X = -ket D (L X)

variable [Nonempty μ]

theorem represents (D : Energy μ) (h : Jumps L G V) :
    Implements D L (parent D G V) := by
  intro X
  have a (V : Op μ) : cross D V * ket D X = ket D (Vᴴ * X * V) := by
    rw [cross,Matrix.mul_assoc,right,left,Matrix.mul_assoc]
  rw [parent,Matrix.sub_mul,Matrix.add_mul,left,right,Matrix.sum_mul,
    h X,Lift.sub,Lift.sub,Lift.sum]
  simp only [a]
  abel

lemma Implements.unique (h : Implements D L Z) (q : Implements D L M) : Z = M :=
  linear (D:=D) fun X => (h X).trans (q X).symm

lemma Implements.vacuum (h : Implements D L Z) (z : L 1 = 0) : Z * ket D 1 = 0 := by
  rw [h 1,z,zero,neg_zero]

end Gibbs.Lift
