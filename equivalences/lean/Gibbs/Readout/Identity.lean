import Gibbs.Conditioning.Pairing
import Gibbs.Spectral.Center
import Gibbs.Separation.Threshold
import Gibbs.Response.All

/-! # A physical second moment from a square-root correlation -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Readout
open CkgGap Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {D : Energy μ} {X A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t : ℝ} {x y z : Site d}

abbrev smooth (D : Energy μ) (X : Op μ) := D.multiplierMap (multiplier 2) X

lemma scalar (u : ℝ) :
    multiplier 2 u * (1 + exp (u/2)*exp (u/2)) = 2*exp (u/2) := by
  rw [multiplier,CKG.sechWeight,neg_div,show 2*u/4=u/2 by ring,exp_neg]
  field_simp
  ring

variable [Nonempty μ]

lemma piece (D : Energy μ) (A X : Op μ) (k : μ × μ) :
    let W := (multiplier 2 (D.freq k):ℂ) • D.piece k X
    D.gibbs.mean (W * A) + D.gibbs.mean (A * W) = 2 * D.symmetric A (D.piece k X) := by
  dsimp only
  rw [Matrix.smul_mul, Matrix.mul_smul, State.mean_smul, State.mean_smul,
    D.mean_piece,D.symmetric_piece]
  have h := congrArg (fun u : ℝ => (u:ℂ)) (scalar (D.freq k))
  push_cast at h ⊢
  linear_combination D.gibbs.mean (D.piece k X * A) * h

theorem identity (D : Energy μ) (A X : Op μ) :
    D.gibbs.mean (smooth D X * A) + D.gibbs.mean (A * smooth D X) =
      2 * D.form Aᴴ X := by
  rw [D.form_symmetric]
  conv_rhs => rw [←D.pieces X]
  rw [smooth,Energy.multiplierMap,Finset.mul_sum,Finset.sum_mul,D.mean_sum,D.mean_sum,
    D.symmetric_sum,←sum_add_distrib,Finset.mul_sum]
  exact sum_congr rfl fun k _ => piece D A X k

lemma preserved (D : Energy μ) (X : Op μ) :
    D.gibbs.mean (smooth D X) = D.gibbs.mean X := by
  have h := identity D 1 X
  rw [one_mul,mul_one,conjTranspose_one,D.form_one,←two_mul] at h
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h

end Gibbs.Readout
