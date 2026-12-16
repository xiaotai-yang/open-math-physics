import Gibbs.Detector.Selection

/-! # Two bounds on the weight of a selected state -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Detector
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {f : Op ι →⋆ₐ[ℂ] Op μ}
  {a b c x y δ ε : ℝ} {A B H P Q U X Y : Op μ} {ρ σ τ : State μ}

lemma Select.energy (q : Select ρ A τ) (p : 0 < amp ρ A) (h : amp ρ (H*A) ≤ δ * amp ρ A) :
    wt τ H ≤ δ := by
  apply le_of_mul_le_mul_left _ (pow_pos p 2)
  rw [←q]
  apply ((Complex.re_le_norm _).trans (cauchy ρ A (H*A))).trans
  apply (mul_le_mul_of_nonneg_left h p.le).trans
  exact le_of_eq (by ring)

lemma Select.prob (q : Select ρ A τ) (l : Projection P) :
    amp ρ (P*A)^2 = amp ρ A ^ 2 * wt τ P := by
  rw [amp_sq,conjTranspose_mul,l.herm.eq,Matrix.mul_assoc,←Matrix.mul_assoc P,
    l.sq,q]

lemma complement (τ : State μ) (P : Op μ) : wt τ (1-P) = 1 - wt τ P := by
  rw [wt,State.mean_diff,State.mean_one,Complex.sub_re,Complex.one_re]
  rfl

lemma Select.small (q : Select ρ A τ) (p : 0 < amp ρ A)
    (l : Projection P) (h : ‖P*A‖ ≤ amp ρ A / 2) :
    3/4 ≤ wt τ (1-P) := by
  have y := (bound ρ (P*A)).trans h
  have b := pow_le_pow_left₀ (nn _ _) y 2
  rw [q.prob l] at b
  rw [complement]
  have c : wt τ P ≤ 1/4 := le_of_mul_le_mul_left (by linarith only [b]) (pow_pos p 2)
  linarith

lemma rare (l : Projection Q) (h : amp σ Q ≤ 1/2) : wt σ Q ≤ 1/4 := by
  rw [←amp_pass σ l]
  nlinarith [nn σ Q]

end Gibbs.Detector
