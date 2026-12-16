import Gibbs.Lift.Parent

/-! # A mixed product rule for any unital jump representation -/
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

theorem rule (h : Jumps L G V) (z : L 1 = 0) (X Y : Op μ) :
    (L X)*Y + X*L Y - L (X*Y) =
      ∑ i, bracket (V i)ᴴ X * bracket (V i) Y := by
  have a : (L X)*Y + X*L Y - L (X*Y) =
      ∑ i, bracket (V i)ᴴ X * bracket (V i) Y + X*L 1*Y := by
    simp only [h X,h Y,h (X*Y),h 1,bracket,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc,Matrix.one_mul,Matrix.mul_one,
      sum_sub_distrib]
    abel
  rw [a,z,Matrix.mul_zero,Matrix.zero_mul,add_zero]

lemma symmetric (h : Jumps L G V) (z : L 1 = 0) (X Y : Op μ) :
    (∑ i, (bracket (V i) X)ᴴ * bracket (V i) Y) =
      L (Xᴴ*Y) - (L X)ᴴ*Y - Xᴴ*L Y := by
  have a := rule h z Xᴴ Y
  have b (U : Op μ) : (bracket U X)ᴴ = -bracket Uᴴ Xᴴ := by
    rw [bracket,bracket,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,neg_sub]
  rw [h.star]
  simp only [b,Matrix.neg_mul,sum_neg_distrib,←a]
  abel

end Gibbs.Lift
