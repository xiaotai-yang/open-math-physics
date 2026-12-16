import Gibbs.Twins.Residual

/-! # No division at a column in the kernel -/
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

lemma read_sub (L : Energy μ) (R : Energy κ) (Z W : Matrix μ κ ℂ) :
    Levels.read L R (Z-W) = Levels.read L R Z-Levels.read L R W := map_sub (observe L R) Z W

lemma read_smul (L : Energy μ) (R : Energy κ) (c : ℂ) (Z : Matrix μ κ ℂ) :
    Levels.read L R (c • Z) = c • Levels.read L R Z := map_smul (observe L R) c Z

lemma Match.entry (k : Match L R Y) (A : Op μ) (B : Op κ) (v : ℝ) (i : μ) (j : κ) :
    Levels.read L R (extra A B v Y) i j =
      (Real.log (R.E j):ℂ)*Levels.read L R (A*Y) i j -
      (Real.log (L.E i):ℂ)*(stretch v*Levels.read L R (Y*B) i j) -
      (v:ℂ)*Levels.read L R (A*Y) i j - Real.log (L.E i+R.E j)*
      (Levels.read L R (A*Y) i j - stretch v * Levels.read L R (Y*B) i j) := by
  rw [extra,←k.row,←k.col,read_sub,read_sub,read_sub,Matrix.sub_apply,Matrix.sub_apply,
    Matrix.sub_apply,k.log,coordinate L R (lg L.mat),Levels.logarithm k.pos,diagonal_mul,Matrix.mul_smul,
    read_smul,Matrix.smul_apply,smul_eq_mul,read_smul,Matrix.smul_apply,smul_eq_mul,
    logarithm k.pos k.psd,observe_error]

lemma Match.modes (k : Match L R Y) (A : Op μ) (B : Op κ) (v : ℝ) (i : μ) (j : κ) :
    Levels.read L R (extra A B v Y) i j =
      if R.E j = 0 then 0 else
      Multiplier.effect (Real.log (L.E i)-Real.log (R.E j)) v
        (Levels.read L R (error A B v Y) i j) (reverse L R Y (error B A v Yᴴ) i j) := by
  rw [k.entry]
  split
  · rename_i f
    rw [k.vanish A i j f,f,add_zero]
    ring
  rename_i f
  rw [observe_error,k.back]
  exact (values (Levels.real_pos k.pos i) (lt_of_le_of_ne (nonneg k.psd j) (Ne.symm f)) _ _ _).symm

end Gibbs.Twins
