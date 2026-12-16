import Gibbs.Shift.Diagonal

/-! # An order comparison bounds the operator norm of the top mode -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shift
open Alignment Double Loewner CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

lemma norm_max (p : S.PosSemidef) (q : M.PosSemidef) (u : 0 < a) (v : 0 ≤ b)
    (h : (a:ℂ) • M + (b:ℂ) • (S*M+M*S) ≤ X) : a*‖M‖ ≤ ‖X‖ := by
  let L := Energy.ofHermitian M q.isHermitian
  have m : L.mat = M := Energy.ofHermitian_mat _ _
  rw [←le_div_iff₀' u,←m]
  conv_lhs => rw [←L.toBasis_norm,Energy.toBasis_mat,l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  exact (le_div_iff₀' u).mpr (diag_bound (L := L) p (by rwa [m]) v (by rwa [m]) i)

lemma squared (W : Matrix μ κ ℂ) : ‖W*Wᴴ‖ = ‖W‖^2 := by
  have e := l2_opNorm_conjTranspose_mul_self Wᴴ
  rw [conjTranspose_conjTranspose,l2_opNorm_conjTranspose] at e
  exact e.trans (sq _).symm

lemma action_bound (p : S.PosSemidef) (a₀ : 0 < a) (v : 0 ≤ b)
    (h : ((a^2:ℝ):ℂ) • (W*Wᴴ) + (b:ℂ) • (S*(W*Wᴴ)+(W*Wᴴ)*S) ≤ A*Aᴴ) :
    a * ‖W‖ ≤ ‖A‖ := by
  have e := norm_max p (posSemidef_self_mul_conjTranspose W) (sq_pos_of_pos a₀) v h
  rw [squared,squared,←mul_pow] at e
  exact le_of_sq_le_sq e (norm_nonneg _)

end Gibbs.Shift
