import Gibbs.Twins.Reverse

/-! # Spectral matching and the column kernel -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Twins
open CkgGap Ordered Alignment Double Loewner Shift
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

structure Match (L : Energy μ) (R : Energy κ) (Y : Matrix μ κ ℂ) : Prop where
  row : L.mat = Y*Yᴴ
  col : R.mat = Yᴴ*Y
  pos : L.mat.PosDef

lemma matching (p : (Y*Yᴴ).PosDef) : ∃ L R, Match L R Y := by
  refine ⟨Energy.ofHermitian _ p.isHermitian,
    Energy.ofHermitian _ (posSemidef_conjTranspose_mul_self Y).isHermitian,?_,?_,?_⟩
  · exact Energy.ofHermitian_mat _ _
  · exact Energy.ofHermitian_mat _ _
  · rwa [Energy.ofHermitian_mat]

lemma Match.psd (h : Match L R Y) : R.mat.PosSemidef := by
  rw [h.col];exact posSemidef_conjTranspose_mul_self _

lemma Match.same (h : Match L R Y) (i : μ) (j : κ)
    (n : Levels.read L R Y i j ≠ 0) : L.E i = R.E j := by
  have e : L.mat * Y = Y * R.mat := by rw [h.row,h.col,Matrix.mul_assoc]
  have k := congrArg (fun W => Levels.read L R W i j) e
  dsimp only at k
  rw [coordinate,last,Energy.toBasis_mat,Energy.toBasis_mat,
    diagonal_mul,mul_diagonal,mul_comm _ (R.E j:ℂ)] at k
  exact Complex.ofReal_injective (mul_right_cancel₀ n k)

lemma Match.vanish (h : Match L R Y) (A : Op μ) (i : μ) (j : κ) (e : R.E j = 0) :
    Levels.read L R (A * Y) i j = 0 := by
  rw [coordinate,Matrix.mul_apply]
  refine sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
  by_contra n
  have l := Levels.real_pos h.pos k
  rw [h.same k j n,e] at l
  exact lt_irrefl _ l

lemma Match.log (h : Match L R Y) (A : Op μ) (i : μ) (j : κ) :
    Levels.read L R (A * (lg L.mat * Y)) i j =
      (Real.log (R.E j):ℂ) * Levels.read L R (A*Y) i j := by
  rw [coordinate,coordinate,Levels.logarithm h.pos,coordinate,Matrix.mul_apply,
    Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [diagonal_mul]
  by_cases n : Levels.read L R Y k j = 0
  · simp [n]
  rw [h.same k j n]
  ring

end Gibbs.Twins
