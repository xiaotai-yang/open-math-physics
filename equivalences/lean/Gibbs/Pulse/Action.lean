import Gibbs.Pulse.Flat

/-! # How the doubled Pauli displacement acts on an amplitude -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pulse
open Alignment CkgGap Double Loewner Shift
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {α : Type} [DecidableEq α] {Λ : Finset α}
  {ρ σ : State (Bits Λ × μ)} {η : State μ} {π₀ : State (Bits Λ)} {x : Λ}

lemma image (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op ι →⋆ₐ[ℂ] Op κ)
    (k : RealForm g) (P : Op ι) :
    tensorOp f g (displace P) = f P ⊗ₖ (g P)ᴴᵀ - 1 := by
  rw [displace,map_sub,map_one,tensor_test,k,embed_star]

lemma on_amplitude (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op ι →⋆ₐ[ℂ] Op κ)
    (k : RealForm g) (P : Op ι) (Y : Matrix μ κ ℂ) :
    tensorOp f g (displace P) * vec Y = vec (Ensemble.displacement (f P) (g P) Y) := by
  rw [image f g k,Matrix.sub_mul,Matrix.one_mul,vec_action,transpose_transpose]
  rfl

lemma on_spin (x : Λ) (j : Option Axis) (Y : Matrix (Bits Λ × μ) (Bits Λ × κ) ℂ) :
    tensorOp (leftOp (Bits Λ) μ) (leftOp (Bits Λ) κ) (displace (site x j)) * vec Y =
      vec (diff x j Y) := by
  rw [on_amplitude _ _ RealForm.left,left_test,left_test]
  rfl

lemma norm [Nonempty ι] (P : Op ι) (u : P ∈ unitary _) : ‖displace P‖ ≤ 2 := by
  have f : P * Pᴴ = 1 := u.2
  have z : P ⊗ₖ Pᴴᵀ ∈ unitary _ := by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,conjTranspose_kronecker,
      Twins.swap,conjTranspose_conjTranspose,←mul_kronecker_mul,←transpose_mul,f,
      transpose_one,one_kronecker_one]
  refine (norm_sub_le _ _).trans ?_
  rw [CStarRing.norm_of_mem_unitary z,norm_one]
  norm_num

end Gibbs.Pulse
