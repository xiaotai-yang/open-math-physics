import Gibbs.MovingList.Size

/-! # Scale the whole row before taking a spatial moment -/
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

open Register FinitePatch

lemma lift (m : RealForm f) (A B : Op μ) : both f (difference A B) = difference (f A) (f B) := by
  rw [difference,map_sub,left_test,right_test,both,tensor_test,tensor_test,map_one,
    difference,left_test,right_test,m]

def scaled (B : Bins r δ) (T : ℝ) (o : Option ↥B.points) (l : Bool) (s t : ℝ) :
    FinitePatch.Seed := fun D P => (exp (-|t|):ℂ) •
        residualMap D (move D (side B T o l D P) s t)

lemma cancel (t a : ℝ) : exp (-|t|) * (a * exp |t|) = a := by
  rw [mul_left_comm,←exp_add,neg_add_cancel,exp_zero,mul_one]

lemma stable (B : Bins r δ) (j : |s| ≤ 1) (e : 0 ≤ T) (o : Option ↥B.points)
    (l : Bool) (t v : ℝ) :
    FinitePatch.Stable (scaled B T o l s t) v (2 * amount B T o) := by
  intro μ κ _ _ _ _ D P G Q f b h
  unfold scaled
  rw [map_smul,←smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  have m (D : Energy μ) (A : Op μ) : residualMap D A = difference A (D.slide (1/2) A) := rfl
  have n (G : Energy κ) (A : Op κ) : residualMap G A = difference A (G.slide (1/2) A) := rfl
  rw [m,n,lift h.real,difference_sub,slide_move,slide_move]
  have a := abs_le.mp j
  have y := add_le_add
    (compare_side B h.close h.nonneg (j.trans (by norm_num)) e o l t)
    (compare_side B h.close h.nonneg
      (show |1/2+s| ≤ 3/2 by rw [abs_le];constructor <;> linarith) e o l t)
  apply (mul_le_mul_of_nonneg_left ((difference_norm _ _).trans y) (exp_pos _).le).trans_eq
  rw [←two_mul,←mul_assoc (2:ℝ),cancel]
  ring

end Gibbs.MovingList
