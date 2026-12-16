import Gibbs.BlockFlow.Decomposition

/-! # The exact commutator formula for one generator -/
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

lemma diff_left (B C D : Op (μ × μ)) (R : Op ((μ × μ) × κ)) :
    block κ (B-D) C R = block κ B C R - block κ D C R := by
  simp only [strip,remove,map_sub,Matrix.sub_mul]

lemma diff_right (B C D : Op (μ × μ)) (R : Op ((μ × μ) × κ)) :
    block κ B (C-D) R = block κ B C R - block κ B D R := by
  simp only [strip,remove,map_sub,conjTranspose_sub,Matrix.mul_sub]

def extra (R : Op ((μ × μ) × κ)) (B C J : Op (μ × μ)) :=
  block κ (Lift.bracket B J) (C*J) R + block κ (J*B) (Lift.bracket C J) R

lemma extra_eq (R : Op ((μ × μ) × κ)) (B C J : Op (μ × μ)) :
    extra R B C J = block κ (B*J) (C*J) R - block κ (J*B) (J*C) R := by
  rw [extra,Lift.bracket,Lift.bracket,diff_left,diff_right]
  abel

omit [DecidableEq ι] in
theorem rule [Nonempty μ] (j : Production.Jumps K D W)
    (v : ∀ X, K (Lift.row X) = Lift.row (L X)) (R : Op ((μ × μ) × κ)) (B C : Op (μ × μ)) :
    delta K L R (block κ B C) =
      block κ (Lift.bracket D B) C R + block κ B (Lift.bracket D C) R +
        ∑ i, extra R B C (W i) := by
  simp only [delta,first j,second j v,extra_eq,sum_sub_distrib,Lift.bracket,diff_left,diff_right]
  abel

end Gibbs.BlockFlow
