import Gibbs.Lift.Gram

/-! # The commutator relation follows by the same mixed product rule -/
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

lemma move (D : Energy μ) (X V : Op μ) :
    (residualMap D V)ᴴ * row X - row X * (residualMap D V)ᴴ =
    row (bracket Vᴴ X) := by
  have b := (commute D V Xᴴ).eq
  have a := congrArg Matrix.conjTranspose b
  rw [conjTranspose_mul,conjTranspose_mul,Lift.star,conjTranspose_conjTranspose] at a
  have u (P Q : Op μ) : row (P-Q) = row P-row Q := map_sub _ _ _
  rw [split,conjTranspose_sub,Lift.star,Matrix.sub_mul,Matrix.mul_sub,a,
    bracket,u,row_mul,row_mul]
  abel

theorem covariance [Nonempty μ] (h : Implements D L Z) (v : Jumps L G V)
    (z : L 1 = 0) (X : Op μ) :
    Z * row X + row (L X) = row X * Z +
      ∑ i, row (bracket (V i)ᴴ X) * residualMap D (V i) := by
  apply linear (D:=D)
  intro Y
  have a := congrArg (ket D) (rule v z X Y)
  rw [Lift.sub,Lift.add,Lift.sum] at a
  rw [Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    left,left,h _,h Y,Matrix.mul_neg,left,Matrix.sum_mul]
  simp only [Matrix.mul_assoc,jump,left]
  rw [←a]
  abel

end Gibbs.Lift
