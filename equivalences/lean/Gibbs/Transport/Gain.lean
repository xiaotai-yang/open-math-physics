import Gibbs.Transport.Cost

/-! # Local entropy gain on any finite extension -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {α β : State ι}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {T S : Generator ι} {L : Generator μ} {e : μ ≃ ι × κ}
  {a b c t δ ε : ℝ}
lemma Lift.reads (p : Lift f T L) (r : Reads f ρ α) (k : Push T α β) (h : Push L ρ σ) :
    Reads f σ β := fun X => by rw [h,p.interior,k,r]

/-- An arbitrary exterior may be present. The lower bound only uses the two
interior density matrices. -/
theorem gain (p : Lift (onFactor e) T L) (u : UCP T)
    (r : Reads (onFactor e) ρ α) (k : Push T α β) (h : Push L ρ σ)
    (a : ρ.Faithful) (b : α.Faithful) (c : β.Faithful) :
    β.vonNeumann - α.vonNeumann ≤ σ.vonNeumann - ρ.vonNeumann := by
  obtain ⟨τ,g⟩ := (unital (onFactor e) α).process.output ρ
  obtain ⟨ν,j⟩ := (unital (onFactor e) β).process.output σ
  have l : Push L τ ν := by
    intro A
    rw [g,j,h,p.transport u k]
  have m := (p.ucp.process.dpi (State.covered_of_faithful _ _
    (keeps_positive a b g)) h l).2
  rw [cost r b g,cost (p.reads r k h) c j,State.vonNeumann_congr (p.second_eq u h)] at m
  linarith

end Gibbs.Transport
