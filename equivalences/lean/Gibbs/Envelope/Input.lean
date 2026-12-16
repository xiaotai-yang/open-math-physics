import Gibbs.Envelope.Residual

/-! # Summing the amplitude estimate -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Envelope
open CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {X Z S T G U V A B K : Op μ} {Y : Matrix μ κ ℂ} {a b c r s t α ε : ℝ}
  {Φ : Op μ →L[ℂ] Op μ}
  [Fintype ι] {C : ι → Op μ} {D : ι → Op κ} {w : ι → ℝ} {i : ι}

omit [Fintype μ] [DecidableEq μ] in
lemma distribute (R : ι → Op μ) (w t : ι → ℝ) (X : Op μ) :
    (∑ i, (w i:ℂ) • (2:ℂ) • (R i + (t i:ℂ) • X)) =
      (2:ℂ) • (∑ i, (w i:ℂ) • R i) + ((2*(∑ i, w i*t i):ℝ):ℂ) • X := by
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sum,←smul_smul,
    sum_smul,smul_sum,smul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    rw [smul_comm (w i:ℂ) (2:ℂ),smul_add,smul_add,smul_smul (w i:ℂ),Complex.ofReal_mul]

lemma input (k : ∀ i, 0 ≤ w i) (v : load D w ≤ 1/2) (C : ι → Op μ) (Y : Matrix μ κ ℂ) :
    map C w (Y*Yᴴ) ≤ (2:ℂ) • defect C D w Y + Y*Yᴴ := by
  rw [apply_map]
  apply (sum_le_sum fun i _ => positive (k i) (term C D Y i)).trans
  rw [distribute (fun i => dif C D Y i * (dif C D Y i)ᴴ) w (fun i => ‖D i‖^2)]
  refine add_le_add le_rfl ?_
  have h := increase (show 2*load D w ≤ 1 by linarith)
    (posSemidef_self_mul_conjTranspose Y).nonneg
  rw [Complex.ofReal_one,one_smul] at h
  exact h

end Gibbs.Envelope
