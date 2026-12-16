import Gibbs.Probe.Actions

/-! # A zero erases the spectator tests while a full test remains nonzero -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Probe
open Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement Insertion Triple
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q H : Op μ} {ξ : State ι} {Y : Op (μ × μ)}
  {X U V : Op ((μ × μ) × ι)} {a b c δ ε K J γ θ : ℝ}

lemma no_data [Nonempty μ] [Nonempty ι] (ξ : State ι) (h : U ∈ unitary _)
    (j : Fixed (leftOp (μ × μ) ι) (turn h X)) (p : partition H = 0) :
    test H ξ h X = 0 := by
  obtain ⟨B,b⟩ := Purity.place (f := rightOp _ _) (fun A B => (lr _ _ B A).symm)
    (Equiv.prodComm _ _) j
  rw [evaluate,←b,right_test,←mul_kronecker_mul,mul_one,trace_kronecker,
    dyad_partition,p,zero_mul]

lemma full_value (H : Op μ) (ξ : State ι) (h : U ∈ unitary _) :
    test H ξ h (pull h (leftOp (μ × μ) ι (leftOp μ μ (NormedSpace.exp H)))) =
      Fintype.card μ := by
  rw [evaluate,turn_pull,left_test,←mul_kronecker_mul,mul_one,trace_kronecker,ξ.trace_mat,
    mul_one,trace_mul_comm,left_test,dyad_tensor,transpose_one,mul_one,dyad_trace]
  rw [←Matrix.mul_assoc,trace_mul_cycle,half_sq,←Matrix.exp_add_of_commute _ _ (Commute.refl H).neg_left,
    neg_add_cancel,NormedSpace.exp_zero,trace_one]

lemma detected [Nonempty μ] (H : Op μ) (ξ : State ι) (h : U ∈ unitary _) :
    test H ξ h (pull h (leftOp (μ × μ) ι (leftOp μ μ (NormedSpace.exp H)))) ≠ 0 := by
  rw [full_value]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

end Gibbs.Probe
