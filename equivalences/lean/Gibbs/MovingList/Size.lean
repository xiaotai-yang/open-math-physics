import Gibbs.MovingList.Side

/-! # Compare against the zero seed for the norm estimate -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.MovingList
open CKG Rows Parent Alignment Double Regularization Binning FilteredList
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P A : Op μ} {G : Energy κ} {Q : Op κ}
  {f : Op μ →⋆ₐ[ℂ] Op κ} {s t u v b c C K J δ ε T r : ℝ}
  {d n p q R : ℕ} {F : Family d} {H : Sample d} {x : Site d} {Λ : Region d}
  {B : Bins r δ}

lemma size (B : Bins r δ) (D : Energy μ) (u : ‖P‖ ≤ 1)
    (j : |s| ≤ 3/2) (e : 0 ≤ T) (o : Option ↥B.points) (l : Bool) (t : ℝ) :
    ‖move D (side B T o l D P) s t‖ ≤ amount B T o * exp |t| := by
  have h : Orbit (idOp μ) D P D 0 1 := by
    intro z
    change ‖D.rotate z P-D.rotate z 0‖ ≤ _
    have q : D.rotate z 0 = 0 := by rw [Energy.rotor_action,mul_zero,zero_mul]
    rw [q,sub_zero,one_mul]
    exact (D.rotate_norm _ _).trans (u.trans (one_le_exp (abs_nonneg _)))
  have w := compare_side B h zero_le_one j e o l t
  have q : move D 0 s t = 0 := map_zero (moving D s t)
  rw [zero,q,sub_zero,mul_one] at w
  exact w

lemma plain (B : Bins r δ) (D : Energy μ) (u : ‖P‖ ≤ 1)
    (e : 0 ≤ T) (o : Option ↥B.points) (l : Bool) :
    ‖side B T o l D P‖ ≤ amount B T o ∧
    ‖D.slide (1/2) (side B T o l D P)‖ ≤ amount B T o := by
  have r (s : ℝ) (j : |s| ≤ 3/2) := size B D u j e o l 0
  simp only [move,Trim.origin,abs_zero,exp_zero,mul_one] at r
  refine ⟨?_,r _ (by norm_num)⟩
  simpa only [Energy.slide,neg_zero,Energy.power_zero,one_mul,mul_one] using r 0 (by norm_num)

lemma row_size (B : Bins r δ) (D : Energy μ) (u : ‖P‖ ≤ 1)
    (j : |s| ≤ 1) (e : 0 ≤ T) (o : Option ↥B.points) (l : Bool) (t : ℝ) :
    ‖residualMap D (move D (side B T o l D P) s t)‖ ≤ 2 * amount B T o * exp |t| := by
  have g := abs_le.mp j
  apply (difference_norm _ (D.slide (1/2) (move D (side B T o l D P) s t))).trans
  rw [slide_move,mul_assoc,two_mul]
  exact add_le_add (size B D u (j.trans (by norm_num)) e o l t)
    (size B D u (abs_le.mpr (by constructor <;> linarith)) e o l t)

end Gibbs.MovingList
