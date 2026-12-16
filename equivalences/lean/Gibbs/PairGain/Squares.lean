import Gibbs.PairGain.Input

/-! # Use two sums of squares without paying for the number of Kraus operators -/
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

def sq (W : ι → Matrix μ κ ℂ) := ∑ i, W i * (W i)ᴴ

def error (V : ι → Op μ) (B : ι → Op κ) (Y : Matrix μ κ ℂ) :=
  sq (fun i => V i * Y - Y * B i)

omit [DecidableEq ι] [DecidableEq μ] [DecidableEq κ] in
lemma pos (W : ι → Matrix μ κ ℂ) : 0 ≤ sq W :=
  sum_nonneg fun _ _ => (posSemidef_self_mul_conjTranspose _).nonneg

omit [DecidableEq ι] [DecidableEq μ] [DecidableEq κ] in
lemma double (W Z : ι → Matrix μ κ ℂ) :
    sq (fun i => W i-Z i) ≤ (sq W + sq Z) + (sq W + sq Z) := by
  simp only [sq,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have m := (posSemidef_self_mul_conjTranspose (W i+Z i)).nonneg
  rw [←sub_nonneg,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
  rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add] at m
  convert m using 1
  abel

omit [DecidableEq μ] [DecidableEq ι] in
lemma cols (b : ∑ i, B₀ i*(B₀ i)ᴴ ≤ 1) (Y : Matrix μ κ ℂ) :
    sq (fun i => Y * B₀ i) ≤ Y*Yᴴ := by
  have k := KernelFlow.sandwich Y b
  simpa only [sq,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_one,Matrix.mul_assoc,conjTranspose_mul]
    using k

omit [DecidableEq μ] [DecidableEq κ] [DecidableEq ι] in
lemma input (V : ι → Op μ) (Y : Matrix μ κ ℂ) :
    sq (fun i => V i*Y) = out V (Y*Yᴴ) := by
  simp only [sq,out,conjTranspose_mul,Matrix.mul_assoc]

end Gibbs.PairGain
