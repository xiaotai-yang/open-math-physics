import Gibbs.MovingList.Integral

/-! # A cost per frequency cell independent of the volume -/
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

lemma bin (B : Bins r δ) (k : Orbit f D P G Q b) (h : 0 ≤ b) (j : |s| ≤ 2)
    (t u : ℝ) :
    ‖f (move D (letter B D P u) s t)-move G (letter B G Q u) s t‖ ≤
      factor (|u|+1) * b * exp |t| := by
  have m {v : ℝ} (w : v ∈ B.cell u) : v ∈ Set.Icc (-(|u|+1)) (|u|+1) := by
    have z := cell_sub B u w
    constructor <;> linarith [z.1,z.2,le_abs_self u,neg_le_abs u]
  apply (compare (f:=f) (D:=D) (G:=G) (s:=s) (t:=t) (volume_finite B u)
    (jump_int D P).integrableOn (jump_int G Q).integrableOn
    (fun _ a => jump_shifted k h j (m a) t)).trans
  exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (factor_pos _).le h) (exp_pos _).le)
    (volume_le B _)

def amount (B : Bins r δ) (T : ℝ) (o : Option ↥B.points) : ℝ :=
  match o with
  | none => cutFactor T
  | some v => factor (|v.val|+1)

lemma amount_nonneg (B : Bins r δ) (l : 0 ≤ T) (o : Option ↥B.points) :
    0 ≤ amount B T o := by
  cases o
  · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr norming_pos.le) (by positivity))
      (factor_pos _).le
  exact (factor_pos _).le

lemma letters (B : Bins r δ) (k : Orbit f D P G Q b) (h : 0 ≤ b) (j : |s| ≤ 2)
    (l : 0 ≤ T) (o : Option ↥B.points) (t : ℝ) :
    ‖f (move D (FilteredList.seed B D P T o) s t)-move G (FilteredList.seed B G Q T o) s t‖ ≤
      amount B T o * b * exp |t| := by
  cases o
  · exact cutoff k h j l t
  exact bin B k h j t _

end Gibbs.MovingList
