import Gibbs.Lift.Product

/-! # The symmetric part follows from stationarity without a reflected-frequency calculation -/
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

variable [Nonempty μ]

lemma vacuum_average (h : Implements D L Z) (c : Stationary L D.gibbs) (X Y : Op μ) :
    trace ((ket D X)ᴴ * ((Z+Zᴴ)*ket D Y)) =
      D.gibbs.mean (L (Xᴴ*Y) - (L X)ᴴ*Y - Xᴴ*L Y) := by
  rw [Matrix.add_mul,Matrix.mul_add,←Matrix.mul_assoc (ket D X)ᴴ Zᴴ,←conjTranspose_mul,
    h Y,h X,conjTranspose_neg,Matrix.mul_neg,Matrix.neg_mul,trace_add,trace_neg,trace_neg,
    inner,inner,State.mean_diff,State.mean_diff,c]
  abel

lemma terms (D : Energy μ) (V : ι → Op μ) (X Y : Op μ) :
    trace ((ket D X)ᴴ * ((∑ i, (residualMap D (V i))ᴴ * residualMap D (V i)) * ket D Y)) =
      D.gibbs.mean (∑ i, (bracket (V i) X)ᴴ * bracket (V i) Y) := by
  rw [Matrix.sum_mul,Matrix.mul_sum,trace_sum,State.mean,Matrix.mul_sum,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc,←Matrix.mul_assoc (ket D X)ᴴ,←conjTranspose_mul,jump,jump,inner]
  rfl

theorem gram (h : Implements D L Z) (v : Jumps L G V) (z : L 1 = 0)
    (c : Stationary L D.gibbs) :
    Z + Zᴴ = ∑ i, (residualMap D (V i))ᴴ * residualMap D (V i) := by
  apply Lift.ext (D:=D)
  intro X Y
  rw [vacuum_average h c,terms,symmetric v z]

end Gibbs.Lift
