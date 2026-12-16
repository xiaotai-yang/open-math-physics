import Gibbs.Pulse.Four

/-! # Reading out the amplified Pauli average -/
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

lemma action (x : Λ) (X : Op (Bits Λ × μ)) :
    amplify (twirl x) μ X = ∑ j, (uniform j:ℂ) •
      ((row μ x j)ᴴ * X * row μ x j) := by
  apply block_ext
  intro a b
  simp only [herm]
  simp only [row,map_sum,map_smul,block_right,block_left,amplify_block,twirl_expand]
  rw [Fintype.sum_option]
  simp only [site,one_mul,mul_one,uniform,
    one_div,←Finset.smul_sum,smul_add]
  norm_num

lemma readout (h : Push (amplify (twirl x) μ) ρ σ) :
    σ.mat = Ensemble.average uniform (fun j => row μ x j * ρ.mat * (row μ x j)ᴴ) := by
  have f (X : Op (Bits Λ × μ)) :
      trace (σ.mat*X) = trace (Ensemble.average uniform
        (fun j => row μ x j * ρ.mat * (row μ x j)ᴴ)*X) := by
    change σ.mean X = _
    rw [h X,State.mean,action]
    simp only [Ensemble.average,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,
      Matrix.mul_smul,trace_sum,trace_smul]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_assoc (row μ x j),Matrix.mul_assoc (row μ x j),trace_mul_comm (row μ x j)]
    simp only [Matrix.mul_assoc]
  ext i j : 1
  simpa only [trace_mul_comm _ (Matrix.single _ _ _),trace_single_mul,one_smul]
    using f (Matrix.single j i 1)

end Gibbs.Pulse
