import Gibbs.MovingList.Cell

/-! # Both sides of each shifted list letter -/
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

def side (B : Bins r δ) (T : ℝ) (o : Option ↥B.points) (l : Bool)
    (D : Energy μ) (P : Op μ) : Op μ :=
  let A := FilteredList.seed B D P T o
  if l then FilteredList.flip D A else A

lemma reflected (D : Energy μ) (A : Op μ) (s t : ℝ) :
    move D (FilteredList.flip D A) s t = (move D A (1/2 + -s) t)ᴴ := by
  have e := Gradient.moves D A (-s) t
  rw [neg_neg,FilteredList.flip,slide_move] at e
  exact e.symm

lemma compare_side (B : Bins r δ) (k : Orbit f D P G Q b) (h : 0 ≤ b)
    (j : |s| ≤ 3/2) (e : 0 ≤ T) (o : Option ↥B.points) (l : Bool) (t : ℝ) :
    ‖f (move D (side B T o l D P) s t)-move G (side B T o l G Q) s t‖ ≤
      amount B T o * b * exp |t| := by
  cases l
  · exact letters B k h (j.trans (by norm_num)) e o t
  simp only [side,if_true,reflected]
  rw [←Matrix.star_eq_conjTranspose,map_star,Matrix.star_eq_conjTranspose,
    ←conjTranspose_sub,l2_opNorm_conjTranspose]
  have u := abs_le.mp j
  exact letters B k h (abs_le.mpr (by constructor <;> linarith)) e o t

lemma zero (B : Bins r δ) (T : ℝ) (o : Option ↥B.points) (l : Bool) (D : Energy μ) :
    side B T o l D 0 = 0 := by
  have z : FilteredList.seed B D 0 T o = 0 := by
    cases o <;> simp [FilteredList.seed,cut,letter,jump,band,piece_zero]
  simp [side,z,FilteredList.flip,Energy.slide]

end Gibbs.MovingList
