import Gibbs.Lift.Evolution

/-! # Restriction of the lifted generator to the original row algebra -/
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

theorem restrict (h : Implements D L Z) (v : Jumps L G V) (z : L 1 = 0)
    (c : Stationary L D.gibbs) (X : Op μ) :
    evolution D Z V (row X) = row (L X) := by
  have a := covariance h v z X
  simp only [←move D X,Matrix.sub_mul,sum_sub_distrib,Matrix.mul_assoc (row X) _ _,
    ←Matrix.mul_sum,←gram h v z c,Matrix.mul_add] at a
  rw [formula]
  exact sub_eq_iff_eq_add.mpr (by
    have k := eq_sub_of_add_eq' a
    rw [k]
    abel)

lemma vacuum_star (h : Implements D L Z) (v : Jumps L G V) (z : L 1 = 0)
    (c : Stationary L D.gibbs) :
    Zᴴ * ket D 1 = 0 := by
  have b := congrArg (fun M => M * ket D 1) (gram h v z c)
  dsimp only at b
  have a (P : Op μ) : residualMap D P * ket D 1 = 0 := by
    rw [jump,bracket,Matrix.one_mul,Matrix.mul_one,sub_self,zero]
  simp only [Matrix.add_mul,h.vacuum z,zero_add,Matrix.sum_mul,Matrix.mul_assoc,
    a,Matrix.mul_zero,sum_const_zero] at b
  exact b

end Gibbs.Lift
