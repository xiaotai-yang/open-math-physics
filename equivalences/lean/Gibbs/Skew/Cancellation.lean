import Gibbs.Skew.Pairing

/-! # Pair the first-failure identity with its own adjoint -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Skew
open Alignment Double CkgGap FirstOrder
variable {μ κ ι : Type} [Fintype μ] [Fintype κ] [Fintype ι]
  {X Y Z P Q : Matrix μ κ ℂ} {L M A D B : Op μ} {a b c u v w : ℝ}

theorem cancellation (d : D.IsHermitian) (h : Aᴴ = -A) (L B : ι → Op μ)
    (e : A = ∑ i, (L i)ᴴ * B i) (P Q : Matrix μ κ ℂ) :
    2*|pair (A*P) Q| ≤ ∑ i, error D P Q (L i) * error D P Q (B i) := by
  have y : pair (Aᴴ*P) Q = -pair (A*P) Q := by
    rw [h,Matrix.neg_mul,pair,pair,conjTranspose_neg,Matrix.neg_mul,trace_neg,Complex.neg_re]
  have r : 2*|pair (A*P) Q| = |pair (A*P) Q - pair (Aᴴ*P) Q| := by
    rw [y,sub_neg_eq_add,←two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [r,e,conjTranspose_sum,sum_pair,sum_pair,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => cost d _ _ _ _)

lemma aux [DecidableEq ι] {ρ : State ι} (h : Alignment.Pure ρ)
    (X Y : Matrix μ κ ℂ) :
    pair (X ⊗ₖ ρ.mat) (Y ⊗ₖ ρ.mat) = pair X Y := by
  rw [pair,conjTranspose_kronecker,←mul_kronecker_mul,ρ.psd.isHermitian.eq,h.idempotent,
    trace_kronecker,State.trace_mat,mul_one]
  rfl

end Gibbs.Skew
