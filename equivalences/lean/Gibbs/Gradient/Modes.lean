import Gibbs.Gradient.Row

/-! # The orbit of a letter is the orbit of its row residual -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Gradient
open CkgGap Ordered Alignment Double Loewner Shift FilteredList Regularization
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S G m : Op μ} {T H : Op κ} {A C : Op ι}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ} {D : Energy ι}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op κ}

def rowMap (D : Energy ι) (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op ι →⋆ₐ[ℂ] Op κ)
    (Y : Matrix μ κ ℂ) : Op ι →ₗ[ℂ] Matrix μ κ ℂ where
  toFun A := test D f g A Y
  map_add' A B := by
    simp only [test,Energy.slide,map_add,Matrix.add_mul,Matrix.mul_add]
    abel
  map_smul' c A := by
    simp only [test,Energy.slide,map_smul,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
    rfl

lemma part (D : Energy ι) (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op ι →⋆ₐ[ℂ] Op κ)
    (A : Op ι) (Y : Matrix μ κ ℂ) (j : ι × ι) :
    test D f g (D.piece j A) Y =
      Twins.error (f (D.piece j A)) (g (D.piece j A)) (D.freq j) Y := by
  have e : D.slide (1/2) (D.piece j A) = stretch (D.freq j) • D.piece j A :=
    shift_piece D j A
  rw [test,e,map_smul,Twins.error]

lemma expansion (D : Energy ι) (A : Op ι) (s t : ℝ) :
    move D A s t = Twins.orbit D.freq (fun j => D.piece j A) s t := by
  have e : Rows.moving D s t (∑ j, D.piece j A) = move D A s t := by
    rw [Energy.pieces];rfl
  rw [←e,map_sum,Twins.orbit]
  refine sum_congr rfl fun j _ => ?_
  change D.rotate t (D.slide s (D.piece j A)) = _
  have r (z : ℂ) (B : Op ι) : D.rotate t (z • B) = z • D.rotate t B := by
    rw [Energy.rotor_action,Matrix.mul_smul,Matrix.smul_mul,←Energy.rotor_action]
  rw [Energy.slide,Energy.power_piece,r,Energy.rotate_piece,smul_smul,mul_comm]

lemma Control.bound (h : Control D f g Y A a) :
    Twins.Bound D.freq
      (fun j => Twins.error (f (D.piece j A)) (g (D.piece j A)) (D.freq j) Y) a := by
  intro s k t
  have e := h s k t
  rw [expansion] at e
  change matHsNorm (rowMap D f g Y _) ≤ _ at e
  rw [Twins.orbit,map_sum] at e
  simp only [map_smul] at e
  simp_rw [←part]
  exact e

end Gibbs.Gradient
