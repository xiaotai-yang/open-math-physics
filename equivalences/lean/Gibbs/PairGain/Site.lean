import Gibbs.PairGain.Add

/-! # Sum the three axes before changing the spatial center -/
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

variable {R₀ : H₀.sites → Op (H₀.Space × κ)}

lemma local_le (z : Lift.Amplitude η Y₀) (f : (Lift.physical η).Faithful)
    (i : H₀.sites) (w : Deposit.atSite H₀ κ i η.mat ≤ R₀ i) :
    Deposit.term H₀ η (Lift.physical η).mat R₀ i ≤
      2 * dissipation (amplify H₀.sampler κ) (Lift.physical η).mat (R₀ i) +
        36 * Envelope.mass (R₀ i) := by
  let X := fun j : Axis => Deposit.gain κ H₀.energy (onsite H₀.sites (i,j)) η.mat
  have g := (Deposit.site_nn η i).trans w
  rw [Deposit.atSite,ContinuousLinearMap.sum_apply] at w
  have m (j : Axis) : X j ≤ R₀ i :=
    (single_le_sum (f:=X) (fun _ _ => Deposit.positive _ _ η) (mem_univ j)).trans w
  have l := sum_le_sum (s:=univ) fun j _ => actual z f (onsite_hermitian H₀.sites (i,j))
    (onsite_norm _ _).le g (m j)
  rw [Deposit.term,Deposit.atSite,ContinuousLinearMap.sum_apply,Deposit.pairing]
  apply l.trans
  simp only [sum_add_distrib,←Finset.mul_sum,sum_const,nsmul_eq_mul,Axis,
    card_univ,Fintype.card_fin,Nat.cast_ofNat]
  exact add_le_add (mul_le_mul_of_nonneg_left (site_le (Flux.faithful f) g i) (by norm_num))
    (le_of_eq (by ring))

end Gibbs.PairGain
