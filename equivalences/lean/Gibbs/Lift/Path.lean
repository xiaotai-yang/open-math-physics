import Gibbs.Lift.Initial
import Gibbs.Decay.Support

/-! # A single consistent lifted path at every nonnegative time -/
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

variable [Nonempty μ] {T : Generator (μ × μ)}

theorem Doubled.run (h : Doubled D L T) (ρ : State ((μ × μ) × κ)) :
    ∃ R, Decay.Run (amplify T κ) ρ R := by
  let R (t : ℝ) := if i : 0 < t then (h.exists_output ρ i.le).choose else ρ
  refine ⟨R,by simp [R],?_⟩
  intro t m
  rcases m.eq_or_lt with e|e
  · subst t
    intro A
    simp [R]
  simp only [R,dif_pos e]
  exact (h.exists_output ρ e.le).choose_spec

lemma Doubled.preserved (h : Doubled D L T) (η : State κ) :
    Stationary (amplify T κ) ((purification D.gibbs).prod η) := by
  intro A
  induction A using Remote.tensor_induction with
  | zero => simp
  | add X Y a b => rw [map_add,State.mean_add,a,b,add_zero]
  | tensor X Y => rw [amplify_tensor,State.prod_mean,h.fixes,zero_mul]

lemma Doubled.reproduces (h : Doubled D L T) {t : ℝ} {S : State (μ × κ)}
    {σ : State ((μ × μ) × κ)} (m : Evolves (amplify T κ) t (initial S) σ) :
    Evolves (amplify L κ) t S (Lift.physical σ) := by
  intro A
  rw [h.output m A,State.mean,State.mean,original]

end Gibbs.Lift
