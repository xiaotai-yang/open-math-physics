import Gibbs.Grow.Blocks

/-! # Identification with the initial count and every instantaneous amplitude -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Grow
open Alignment Double Register Direct Purity CompactChange Rotation Sandwich Weight
open Smear Nearest
variable {d p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {C K b c a r u v : ℝ} {G : Layout d}
  {w : Vacuum ((Layout.data d).pair G)} {U : Op (Block H × G.V H.sites)}
  {τ : State (G.V H.sites)} {M : H.sites → Op (Block H)} {ρ : State (Block H)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def energy (M : H.sites → Op (Block H)) (R : State (Block H × κ)) :=
  wt R (leftOp (Block H) κ (meter M))

lemma initial (M : H.sites → Op (Block H)) (S : State (H.Space × κ)) :
    energy M (Lift.initial S) = Expense.failures H M (S.eval sqrt) := by
  rw [energy,wt,(Lift.start S).read,Lift.double_test,blocks]
  simp only [Complex.re_sum,Expense.failures,Expense.count,meter,Matrix.sum_mul,
    Matrix.mul_sum,trace_sum]

lemma amplitude (f : Direct.Frame w U (reference H) τ C c)
    (s : ∀ i : H.sites, Readout w U τ i.val (M i))
    {R : State (Block H × κ)} {Y : Matrix (H.Space × κ) (H.Space × ν) ℂ}
    (v : Lift.Amplitude R Y) :
    energy M R = totalCost w
      (LocalError.prepared (leftOp H.Space κ) (leftOp H.Space ν) v.unit f) := by
  unfold LocalError.prepared
  refine Eq.trans ?_ (read f s (LocalError.restrict
    (tensorOp (leftOp H.Space κ) (leftOp H.Space ν)) v.unit))
  rw [energy,wt,wt,v.read,Lift.double_test,LocalError.restrict,
    State.onAlgebra_mean,(renders_state _).mean]


end Gibbs.Grow
