import Gibbs.TraceDual.Testing

/-! # The corrected row and cross term depend only on the joint state -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.TraceDual
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
variable {L : Op κ →L[ℂ] Op μ} {f : Op κ →⋆ₐ[ℂ] Op μ}
variable {ν : Type} [Fintype ν] [DecidableEq ν]
  {ρ : State ((μ × μ) × κ)} {P : Matrix (μ × κ) (μ × ν) ℂ}

lemma state (ρ : State ((μ × μ) × κ)) :
    block κ 1 1 ρ.mat = (Lift.physical ρ).mat := by
  rw [block,map_one,input_one,subsystem];rfl

lemma cross (h : Lift.Amplitude ρ P) (B : Op (μ × μ)) :
    block κ B 1 ρ.mat = Start.cross P (Flux.place μ κ ν B) := by
  rw [test h,map_one,Start.cross]
  have m : act 1 P = P := by
    apply Shift.vec_inj
    rw [vec_act,Matrix.one_mul]
  rw [m]

lemma square (h : Lift.Amplitude ρ P) (B : Op (μ × μ)) :
    block κ B B ρ.mat = Start.square P (Flux.place μ κ ν B) := test h _ _

lemma positive (ρ : State ((μ × μ) × κ)) (B : Op (μ × μ)) :
    0 ≤ block κ B B ρ.mat := input_pos _ _ ρ.psd

lemma follows (K : Op μ →L[ℂ] Op κ) (L : Generator μ) (S : Op μ) (t : ℝ) :
    HasDerivAt (fun s => K (motion L S s)) (K (dual L (motion L S t))) t := by
  letI := IsScalarTower.restrictScalars ℝ ℂ (Op μ)
  letI := IsScalarTower.restrictScalars ℝ ℂ (Op κ)
  exact (K.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (derivative L S t)

end Gibbs.TraceDual
