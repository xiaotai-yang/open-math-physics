import JointAreaLaws.Wire.Rotation
import JointAreaLaws.Wire.Bidiagonal

/-! A real singular frame gives commuting two-Majorana observables.
One Majorana at each mode changes precisely that mode's sign. -/
noncomputable section
namespace JointAreaLaws.Wire
open Matrix Gibbs Real Finset
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

namespace Pair
variable (G : Pair I X)

def bilinear (A : Mat I) := ∑ i, ∑ j, (Complex.I * (A i j:ℂ)) • (G.L.op i * G.R.op j)
def spin (i : I) := Complex.I • (G.L.op i * G.R.op i)

omit [Fintype I] [DecidableEq I] in
theorem spin_star (i : I) : (G.spin i)ᴴ = G.spin i := by
  rw [spin,conjTranspose_smul,conjTranspose_mul,G.L.star,G.R.star,(G.cross i i).symm,
    smul_neg,← neg_smul,Complex.star_def,Complex.conj_I,neg_neg]

omit [Fintype I] [DecidableEq I] in
theorem spin_square (i : I) : G.spin i * G.spin i = 1 := by
  rw [spin,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,neg_one_smul,
    Matrix.mul_assoc,← Matrix.mul_assoc (G.R.op i),(G.cross i i).symm,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.mul_assoc (G.L.op i) (G.R.op i),G.R.square,mul_one,G.L.square]
  exact neg_neg _

omit [Fintype I] [DecidableEq I] in
theorem left_anti (i : I) : Anti (G.L.op i) (G.spin i) := by
  apply Anti.smul
  rw [Anti,← Matrix.mul_assoc,G.L.square,one_mul,Matrix.mul_assoc,(G.cross i i).symm,
    Matrix.mul_neg,← Matrix.mul_assoc,G.L.square,one_mul]
  exact (neg_neg _).symm

omit [Fintype I] [DecidableEq I] in
theorem flip_comm {i j : I} (h : i ≠ j) : Commute (G.L.op i) (G.spin j) :=
  ((G.L.anti h).mul (G.cross i j)).smul_right _

omit [Fintype I] in
theorem spin_comm (i j : I) : Commute (G.spin i) (G.spin j) := by
  by_cases h : i = j
  · subst j; exact Commute.refl _
  have hr : Commute (G.R.op i) (G.spin j) :=
    ((G.cross j i).symm.mul (G.R.anti h)).smul_right _
  exact ((G.flip_comm h).mul_left hr).smul_left _

theorem rotate_entry {A : Mat I} {b : ℝ} (S : Singular A b) (k : I) :
    (S.σ k:ℂ) • (G.rotate S.u S.v).spin k =
      ∑ i, ∑ j, (Complex.I * ((S.σ k * (S.U i k * S.V j k):ℝ):ℂ)) •
        (G.L.op i * G.R.op j) := by
  change (S.σ k:ℂ) • (Complex.I • (lin G.L.op (fun i => S.U i k) *
    lin G.R.op (fun j => S.V j k))) = _
  simp only [lin,Matrix.sum_mul,Matrix.mul_sum,Finset.smul_sum,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Complex.ofReal_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1;ring

theorem rotate_sum {A : Mat I} {b : ℝ} (S : Singular A b) :
    G.bilinear A = ∑ k, (S.σ k:ℂ) • (G.rotate S.u S.v).spin k := by
  unfold bilinear
  simp only [factor_entry S,Complex.ofReal_sum,mul_sum,Finset.sum_smul,rotate_entry]
  rw [sum_comm (f := fun k i => ∑ j, (Complex.I * ((S.σ k *
    (S.U i k * S.V j k):ℝ):ℂ)) • (G.L.op i * G.R.op j))]
  exact sum_congr rfl fun _ _ => sum_comm

end Pair
end JointAreaLaws.Wire
