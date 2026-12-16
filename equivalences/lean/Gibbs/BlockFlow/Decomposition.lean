import Gibbs.BlockFlow.Evolution

/-! # A finite expression on both sides of the intertwining relation -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.BlockFlow
open Alignment CkgGap Double TraceDual Shift
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {X Y S U V : Op μ} {N M T : Op κ}
  {s t a b c x y r : ℝ} {L : Generator μ} {Q : Generator κ}
  {A B C D J Z : Op (μ × μ)} {P : Op μ} {F : Energy μ}
  {ρ : State ((μ × μ) × κ)} {R : Op ((μ × μ) × κ)}
  {K : Generator (μ × μ)} {W : ι → Op (μ × μ)}
  {Y₀ : Matrix (μ × κ) (μ × ν) ℂ}

omit [DecidableEq ι] in
lemma generator (j : Production.Jumps K D W) (R : Op ((μ × μ) × κ)) :
    dual (amplify K κ) R =
      (∑ i, remove κ (W i) (W i) R) - remove κ D 1 R - remove κ 1 D R := by
  rw [PairGain.dual_eq j.extend,CommonFlow.drift_dual,PairGain.out,←sub_eq_add_neg,
    sub_add_eq_sub_sub]
  simp only [remove,map_one,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  rfl

lemma times (A B C D : Op (μ × μ)) (R : Op ((μ × μ) × κ)) :
    block κ A B (remove κ C D R) = block κ (A*C) (B*D) R := by
  simp only [strip,remove,map_mul,conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq ι] in
lemma first (j : Production.Jumps K D W) (R : Op ((μ × μ) × κ)) (B C : Op (μ × μ)) :
    block κ B C (dual (amplify K κ) R) =
      (∑ i, block κ (B*W i) (C*W i) R) - block κ (B*D) C R - block κ B (C*D) R := by
  simp only [generator j,map_sub,map_sum,times,Matrix.mul_one]

omit [DecidableEq ι] in
lemma second [Nonempty μ] (j : Production.Jumps K D W)
    (v : ∀ X, K (Lift.row X) = Lift.row (L X)) (R : Op ((μ × μ) × κ)) (B C : Op (μ × μ)) :
    dual (amplify L κ) (block κ B C R) =
      (∑ i, block κ (W i*B) (W i*C) R) - block κ (D*B) C R - block κ B (D*C) R := by
  rw [strip,transport v,generator j,map_sub,map_sub,map_sum]
  have a (X Y : Op (μ × μ)) :
      dual (embedding (channel μ κ)) (remove κ X Y (remove κ B C R)) =
      block κ (X*B) (Y*C) R := by rw [←strip,times]
  simp only [a,Matrix.one_mul]

end Gibbs.BlockFlow
