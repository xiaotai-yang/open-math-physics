import Gibbs.Transport.Lift

/-! # Intertwining independent replacements with a channel on one factor -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {α β : State ι}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {T S : Generator ι} {L : Generator μ} {e : μ ≃ ι × κ}
  {a b c t δ ε : ℝ}
lemma Lift.transport (p : Lift f T L) (u : UCP T)
    (k : Push T α β) (X : Op μ) :
    replace f α (L X) = L (replace f β X) := by
  rw [entries f X]
  simp only [map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have c := entry_commutes f X i j
  rw [p.test _ _ c,replace_apply,replace_apply,reset_product _ _ _ c,
    reset_product _ _ _ c,map_smul,p.exterior u c,k]

lemma Lift.push (p : Lift f T L) (h : Push L ρ σ) :
    Push T (ρ.onAlgebra f) (σ.onAlgebra f) := by
  intro A
  rw [State.onAlgebra_mean,State.onAlgebra_mean,h,p.interior]

lemma Lift.pair (p : Lift f T L) (u : UCP T) (h : Push L ρ σ)
    (a : Push (replace f (ρ.onAlgebra f)) ρ τ)
    (b : Push (replace f (σ.onAlgebra f)) σ ν) : Push L τ ν := by
  intro A
  rw [a,b,h,p.transport u (p.push h)]

end Gibbs.Transport
