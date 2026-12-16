import Gibbs.BlockFlow.Collection

/-! # Uniform trace bounds for rectangular inputs -/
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

lemma sum_norm {α : Type} [Nonempty μ] (s : Finset α) (A : α → Op μ) :
    trNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, trNorm (A i) := by
  classical
  apply trNorm_le_of_forall_unitary
  intro U u
  rw [Matrix.mul_sum,trace_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans_eq (by rw [opNorm_unitary u,one_mul]))

abbrev length (Y : Matrix (μ × κ) (μ × ν) ℂ) (B : Op (μ × μ)) :=
  matHsNorm (Shift.act (Flux.place μ κ ν B) Y)

lemma length_mul (Y : Matrix (μ × κ) (μ × ν) ℂ) (B C : Op (μ × μ)) :
    length Y (B*C) ≤ ‖B‖ * length Y C := by
  rw [length,←Flux.transport,map_mul,Matrix.mul_assoc,←Shift.vec_act]
  refine (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans ?_
  have e := Flux.transport (Flux.place μ κ ν C) Y
  rw [←Shift.vec_act] at e
  rw [e]
  exact mul_le_mul_of_nonneg_right (embed_norm _ _) (matHsNorm_nonneg _)

lemma bound [Nonempty μ] [Nonempty κ] (z : Lift.Amplitude ρ Y₀) (B C : Op (μ × μ)) :
    trNorm (block κ B C ρ.mat) ≤ length Y₀ B * length Y₀ C := by
  rw [TraceDual.test z]
  apply trNorm_le_of_forall_unitary
  intro U u
  rw [←Matrix.mul_assoc]
  exact (norm_trace_mul_le_hsNorm _ _).trans_eq
    (by rw [matHsNorm_mul_unitary_left u,matHsNorm_conjTranspose])


end Gibbs.BlockFlow
