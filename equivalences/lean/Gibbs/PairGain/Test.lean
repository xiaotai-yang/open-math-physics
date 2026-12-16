import Gibbs.PairGain.Compare

/-! # Test the gain and its error by the two positive logarithmic observables -/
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

lemma test_le (p : 0 ≤ X) (l : X ≤ A) (u : G ≤ 1) :
    pair X G ≤ Envelope.mass A := by
  rw [←KernelFlow.mass]
  exact (mono_pair p u).trans (by rw [Skew.symm X,Skew.symm A];exact mono_pair zero_le_one l)

omit [DecidableEq ι] in
lemma mass_out (m : (∑ i, (V₀ i)ᴴ * V₀ i) ≤ 1) (g : 0 ≤ R) :
    Envelope.mass (out V₀ R) ≤ Envelope.mass R := by
  have e : Envelope.mass (out V₀ R) = pair R (∑ i, (V₀ i)ᴴ * V₀ i) := by
    rw [pair,(Matrix.nonneg_iff_posSemidef.mp g).isHermitian.eq,Matrix.mul_sum,trace_sum,
      Envelope.mass,out,trace_sum]
    refine congrArg Complex.re (sum_congr rfl fun i _ => ?_)
    rw [Matrix.mul_assoc,trace_mul_comm (V₀ i)]
    simp only [Matrix.mul_assoc]
  rw [e,←KernelFlow.mass]
  exact mono_pair g m

lemma toll (p : S.PosDef) (g : 0 ≤ R) :
    pair S (slack (S+R) S) ≤ Envelope.mass R := by
  have z := p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp g)
  have m := le_add_of_nonneg_right (a:=S) g
  have u := (KernelFlow.order z p.posSemidef.nonneg m).1
  rw [Skew.symm]
  apply (mono_pair u m).trans
  rw [Skew.symm,slack,Skew.sub,KernelFlow.mass,radial z,Envelope.add]
  exact le_of_eq (by ring)

end Gibbs.PairGain
