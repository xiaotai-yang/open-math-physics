import Gibbs.BlockFlow.Integration

/-! # Intertwining errors under integration of the jump list -/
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

lemma integrated [Nonempty μ] [Nonempty κ] (j : 0 < r) (l : 0 ≤ b)
    (f : Op (μ × μ) → Op (μ × κ))
    (a₀ : ∀ X, Sums F P (fun W => trace (f W * X)))
    (h : ∀ u, trNorm (f (Binning.row F P u)) ≤ (a*Reach.envelope r u)^2 * b) :
    trNorm (∑ k, f (Flux.finitePart F P k)) ≤ ApplyWeight.integralFee r a * b := by
  apply trNorm_le_of_forall_unitary
  intro X x
  rw [trace_mul_comm,Finset.sum_mul,trace_sum,←(a₀ X).2]
  refine (norm_integral_le_integral_norm _).trans
    (ApplyWeight.integrate j l (a₀ X).1.norm fun u => ?_)
  dsimp only
  rw [trace_mul_comm]
  exact (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
    ((mul_le_mul_of_nonneg_right (le_of_eq (opNorm_unitary x)) (trNorm_nonneg _)).trans
      (by rw [one_mul];exact h u))

lemma sum_extra (F : Energy μ) (P : Op μ) (R : Op ((μ × μ) × κ)) (B C : Op (μ × μ))
    (X : Op (μ × κ)) : Sums F P (fun W => trace (extra R B C W * X)) := by
  simp only [extra_eq,Matrix.sub_mul,trace_sub]
  exact (sums F P R X (LinearMap.mulLeft ℂ B) (LinearMap.mulLeft ℂ C)).sub
    (sums F P R X (LinearMap.mulRight ℂ B) (LinearMap.mulRight ℂ C))

lemma sum_delta (F : Energy μ) (P : Op μ) (K : Generator (μ × μ)) (L : Generator μ)
    (R : Op ((μ × μ) × κ)) (X : Op (μ × κ)) :
    Sums F P (fun W => trace (delta K L R (block κ W W) * X)) := by
  simp only [delta,Matrix.sub_mul,trace_sub,TraceDual.read]
  exact (sums F P (dual (amplify K κ) R) X .id .id).sub
    (sums F P R (amplify L κ X) .id .id)


end Gibbs.BlockFlow
