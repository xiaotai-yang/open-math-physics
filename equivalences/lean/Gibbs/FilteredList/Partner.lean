import Gibbs.Envelope.Both

/-! # Norm bounds for a whole frequency cell and its modular partner -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FilteredList
open Rows Parent Binning Envelope
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P A : Op μ} {Y : Matrix μ κ ℂ} {r δ T a b c K ε : ℝ}
  {d p q n : ℕ} {H : Sample d} {F : Family d} {x : Site d} {Λ : Region d}
  {B : Bins r δ}

def flip (D : Energy μ) (A : Op μ) := (D.slide (1/2) A)ᴴ

lemma involutive (D : Energy μ) (A : Op μ) : flip D (flip D A) = A := by
  rw [flip,flip,Energy.slide_star,conjTranspose_conjTranspose,Regularization.slide_add,neg_add_cancel,Energy.slide,
    neg_zero,Energy.power_zero,one_mul,mul_one]

lemma jump_le (D : Energy μ) (u : ‖P‖ = 1) (s : ℝ) :
    ‖jump D P s‖ ≤ base := by
  rw [jump,norm_smul,Complex.norm_real,Real.norm_of_nonneg (accept_pos _).le]
  apply (mul_le_of_le_one_left (norm_nonneg _) (accept_le _)).trans
  exact (band_norm D P s).trans_eq (by rw [u,mul_one])

lemma packet_le (B : Bins r δ) (D : Energy μ) (u : ‖P‖ = 1) (v : P.IsHermitian) (s : ℝ) :
    ‖letter B D P s‖ ≤ base ∧ ‖flip D (letter B D P s)‖ ≤ base := by
  refine ⟨FinitePatch.average B s base_pos.le (jump_le D u),?_⟩
  let L := (Rows.moving D (1/2) 0).toContinuousLinearMap
  have m (X : Op μ) : L X = D.slide (1/2) X := Trim.origin D (D.slide _ _)
  rw [flip,l2_opNorm_conjTranspose,←m,letter,←L.integral_comp_comm (jump_int D P).integrableOn]
  apply FinitePatch.average B s base_pos.le
  intro t
  have g := partner_eq D v 0 t
  rw [partner,evolved,Trim.origin,Trim.origin] at g
  rw [m,g,l2_opNorm_conjTranspose]
  exact jump_le D u _

end Gibbs.FilteredList
