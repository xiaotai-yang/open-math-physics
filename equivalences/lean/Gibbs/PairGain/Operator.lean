import Gibbs.PairGain.Memory
import Gibbs.MovingMetric.Volume

/-! # Identify the finite square sum with the correction for the physical CKG jumps -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.PairGain
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}
open Production KernelFlow TraceDual
variable {L T₀ : Generator μ}
open CommonFlow Synthesis
variable {V₀ : ι → Op μ} {B₀ : ι → Op κ}
  {D₀ : Energy μ} {P : Op μ} {ρ : State μ}
variable {R M₀ : Op μ} {T₁ : ι → Matrix μ κ ℂ}
open CompactChange
variable {d : ℕ} {H₀ : Sample d}
  {η : State (Block H₀ × κ)} {Y₀ : Matrix (H₀.Space × κ) (H₀.Space × ν) ℂ}
  {X₀ : Op (H₀.Space × κ)} {P₀ : Op H₀.Space} {i : H₀.sites}

lemma deposited (z : Lift.Amplitude η Y₀) (P : Op H₀.Space) :
    Deposit.gain κ H₀.energy P η.mat =
    error (jumps H₀.energy P κ) (companions H₀.energy P ν) Y₀ := by
  rw [Deposit.gain,ContinuousLinearMap.sum_apply,error,sq]
  refine sum_congr rfl fun k _ => ?_
  rw [TraceDual.square z,Start.square,Flux.place,Flux.finitePart,
    LocalError.apply_test _ RealForm.left]
  rfl

lemma actual (z : Lift.Amplitude η Y₀) (f : (Lift.physical η).Faithful)
    (j : P₀.IsHermitian) (n : ‖P₀‖ ≤ 1) (g : 0 ≤ X₀)
    (w : Deposit.gain κ H₀.energy P₀ η.mat ≤ X₀) :
    let S := (Lift.physical η).mat
    pair (Deposit.gain κ H₀.energy P₀ η.mat) (lg (S+X₀)-lg S) ≤
      2 * dissipation (amplify (CKG.single H₀.energy P₀) κ) S X₀ +
        12 * Envelope.mass X₀ := by
  have p := Flux.faithful f
  rw [z.physical] at p
  rw [deposited z] at w
  dsimp only
  rw [z.physical,deposited z]
  exact surplus ((frame _).jumps P₀).extend (amp_unit (CKG.single_unital _ _))
    (jumps_le H₀.energy n) (companions_le H₀.energy j n) g p w

end Gibbs.PairGain
