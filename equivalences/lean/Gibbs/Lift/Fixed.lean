import Gibbs.Lift.Restriction

/-! # The Gibbs purification is stationary for the lifted process -/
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

lemma killed (h : Implements D L Z) (v : Jumps L G V) (z : L 1 = 0)
    (c : Stationary L D.gibbs) :
    Zᴴ * (purification D.gibbs).mat = 0 := by
  have b := vacuum_star h v z c
  rw [ket,Matrix.one_mul] at b
  rw [←show _ = (purification D.gibbs).mat from vec_density _,
    ←Matrix.mul_assoc,b,Matrix.zero_mul]

lemma stationary (h : Implements D L Z) (v : Jumps L G V) (z : L 1 = 0)
    (c : Stationary L D.gibbs) :
    Stationary (evolution D Z V) (purification D.gibbs) := by
  intro M
  let σ := purification D.gibbs
  have b := killed h v z c
  have a : σ.mat * Z = 0 := by
    have q := congrArg Matrix.conjTranspose b
    rw [conjTranspose_mul,σ.psd.isHermitian.eq,conjTranspose_conjTranspose,conjTranspose_zero] at q
    exact q
  have f (P : Op μ) : σ.mat * (residualMap D P)ᴴ = 0 := by
    have q := congrArg Matrix.conjTranspose (Binning.kills D P)
    rw [conjTranspose_mul,σ.psd.isHermitian.eq,conjTranspose_zero] at q
    exact q
  change trace (σ.mat*evolution D Z V M) = 0
  rw [formula,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_sum,←Matrix.mul_assoc _ Z M,
    a,Matrix.zero_mul,trace_sub,trace_sub,trace_sum,trace_mul_cycle',←Matrix.mul_assoc,
    b,Matrix.zero_mul]
  simp only [←Matrix.mul_assoc,f,Matrix.zero_mul,trace_zero,sum_const_zero,sub_zero]

end Gibbs.Lift
