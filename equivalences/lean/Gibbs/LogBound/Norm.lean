import Gibbs.LogBound.Square

/-! # Converting two order bounds into an operator norm bound -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LogBound
open Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


lemma signal (g : A ≤ (b:ℂ) • (1:Op μ)) (ρ : State μ) :
    (ρ.mean A).re ≤ b ∧ (ρ.mean A).im = 0 := by
  have u := Complex.nonneg_iff.mp (ρ.mean_nonneg (Matrix.le_iff.mp g))
  rw [State.mean_diff,State.mean_smul,State.mean_one,mul_one,Complex.sub_re,
    Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,zero_sub] at u
  exact ⟨sub_nonneg.mp u.1,neg_eq_zero.mp u.2.symm⟩

lemma norm_control (v : 0 ≤ b) (s : A.IsHermitian)
    (g : A ≤ (b:ℂ) • (1:Op μ)) (h : -A ≤ (b:ℂ) • (1:Op μ)) : ‖A‖ ≤ b := by
  apply norm_of_hermitian_tests s v
  intro ρ
  obtain ⟨q,l⟩ := signal g ρ
  have k := (signal h ρ).1
  rw [State.mean_neg,Complex.neg_re] at k
  have t : ρ.mean A = ↑(ρ.mean A).re := Complex.ext rfl l
  rw [t,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨neg_le.mp k,q⟩

lemma above (p : X.PosDef) (w : 0 < b) (u : Aᴴ = -A)
    (h : A * X * Aᴴ ≤ ((b^2:ℝ):ℂ) • X) :
    lg X * A - A * lg X ≤ ((2*b:ℝ):ℂ) • (1:Op μ) := by
  have e := Loewner.mono p (order p w u h)
  rwa [chain p p,scale,Levels.normalize p] at e

end Gibbs.LogBound
