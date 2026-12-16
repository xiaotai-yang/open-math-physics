import Gibbs.Lift.Covariance

/-! # A Lindblad generator on the doubled system -/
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

def evolution (D : Energy μ) (Z : Op (μ × μ)) (V : ι → Op μ) :
    Generator (μ × μ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (∑ i, (residualMap D (V i))ᴴ * M * residualMap D (V i)) -
        Z*M-M*Zᴴ
      map_add' := by
        intro M N
        simp only [Matrix.add_mul,Matrix.mul_add,sum_add_distrib]
        abel
      map_smul' := by
        intro s M
        simp only [RingHom.id_apply,Matrix.smul_mul,Matrix.mul_smul,
          smul_sub,Finset.smul_sum] }

lemma formula (D : Energy μ) (Z : Op (μ × μ)) (V : ι → Op μ) (M : Op (μ × μ)) :
    evolution D Z V M =
    (∑ i, (residualMap D (V i))ᴴ * M * residualMap D (V i)) - Z*M-M*Zᴴ := rfl

lemma jumps (D : Energy μ) (Z : Op (μ × μ)) (V : ι → Op μ) :
    Jumps (evolution D Z V) Zᴴ (fun i => residualMap D (V i)) := by
  intro A
  rw [conjTranspose_conjTranspose,formula]

variable [Nonempty μ]

lemma unital (h : Implements D L Z) (v : Jumps L G V) (z : L 1 = 0)
    (c : Stationary L D.gibbs) : evolution D Z V 1 = 0 := by
  simp only [formula,Matrix.mul_one,Matrix.one_mul,←gram h v z c]
  abel

end Gibbs.Lift
