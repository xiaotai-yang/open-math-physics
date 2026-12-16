import Gibbs.Insertion.Crossing
import Gibbs.Parent.Local
import Gibbs.Rows.Shift

/-! # A translated CKG jump is a bounded multiple of a Gaussian band -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cross
open Insertion CKG CkgGap Double Rows Parent Alignment Register Purity
variable {d R n m s k : ℕ} {Λ X Y S T B : Region d} {M : Sample d}
  {a b c u v x y t r J K L δ ε : ℝ} {V : Interaction d}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A P : Op μ} {H : Energy κ} {Q : Op κ} {F : Op μ →⋆ₐ[ℂ] Op κ}

lemma run_move (D : Energy μ) (A : Op μ) (t u : ℝ) :
    run D.mat (u:ℂ) (D.rotate t A) = D.rotate t (D.slide u A) := by
  rw [←run_rotate,←run_add,add_comm,run_add,run_rotate,slide_exp]
  rfl

lemma run_partner (D : Energy μ) (P : Op μ) (t u : ℝ) :
    run D.mat (1/2) (evolved D P t u) = partner D P t u := by
  rw [evolved,partner,←run_move]
  simp

lemma shifted_cost (h : b ∈ Insertion.band) (u : ℝ) :
    accept u * exp (b*u+b^2) ≤ 1 := by
  rw [accept,←exp_add,exp_le_one_iff]
  have e := max_le_iff.mp (le_refl (max (u+1/2) 0))
  have y := mul_le_mul_of_nonneg_left e.1 h.1
  have l := mul_le_mul_of_nonneg_right h.2 e.2
  nlinarith [mul_le_mul_of_nonneg_left h.2 h.1]

lemma translated (D : Energy μ) (P : Op μ) (t u b : ℝ) :
    run D.mat (b:ℂ) (evolved D P t u) =
    (↑(accept u * exp (b*u+b^2)) : ℂ) • D.rotate t (Rows.band D P (u+2*b)) := by
  rw [evolved,run_move,jump,show D.slide b ((accept u:ℂ) • Rows.band D P u) =
    (accept u:ℂ) • D.slide b (Rows.band D P u) by
      rw [Energy.slide,Matrix.mul_smul,Matrix.smul_mul]; rfl,
    slide_band,Energy.rotate_scalar,Energy.rotate_scalar,smul_smul,Complex.ofReal_mul]

end Gibbs.Cross
