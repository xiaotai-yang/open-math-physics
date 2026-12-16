import Gibbs.Gradient.Modes

/-! # Shift both logarithms by the same reference Hamiltonian -/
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

def grad (m : Op μ) (Y : Matrix μ κ ℂ) := LogBound.half (Y*Yᴴ) * Y - m * Y

def level (m S : Op μ) (T : Op κ) := LogBound.half (LogBound.sum S T) - leftOp μ κ m

def Compatible (D : Energy ι) (f : Op ι →⋆ₐ[ℂ] Op μ) (m : Op μ) : Prop :=
  ∀ C, (2:ℂ) • (m*f C - f C*m) = f (C*D.mat-D.mat*C)

lemma physical (D : Energy ι) (f : Op ι →⋆ₐ[ℂ] Op μ) (c : ℝ) :
    Compatible D f ((c:ℂ) • (1:Op μ) - ((1/2:ℝ):ℂ) • f D.mat) := by
  intro C
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,one_mul,mul_one,map_sub,map_mul,map_mul,smul_sub,smul_sub,
    smul_sub,smul_smul,smul_smul,smul_smul]
  rw [show (2:ℂ)*((1/2:ℝ):ℂ) = 1 by norm_num,one_smul,one_smul]
  abel

lemma Compatible.mode (e : Compatible D f m) (A : Op ι) (j : ι × ι) :
    (2:ℂ) • (m*f (D.piece j A)-f (D.piece j A)*m) =
      -((D.freq j:ℂ) • f (D.piece j A)) := by
  rw [e,←neg_sub,Energy.bracket_piece,map_neg,map_smul]

def action (U : Op (μ × κ)) : Matrix μ κ ℂ →ₗ[ℂ] Matrix μ κ ℂ where
  toFun := act U
  map_add' X Z := by
    apply Shift.vec_inj
    have v : vec (X+Z) = vec X + vec Z := rfl
    rw [vec_act,v,Matrix.mul_add,←vec_act,←vec_act]
    rfl
  map_smul' c X := by
    apply Shift.vec_inj
    have v : vec (c • X) = c • vec X := rfl
    rw [vec_act,v,Matrix.mul_smul,←vec_act]
    rfl

lemma twice (U : Op (μ × κ)) (Z : Matrix μ κ ℂ) :
    (2:ℂ) • act (LogBound.half U) Z = act (lg U) Z := by
  change (2:ℂ) • applyTo Z _ = _
  rw [LogBound.half,map_smul,smul_smul,show (2:ℂ)*((1/2:ℝ):ℂ) = 1 by norm_num,one_smul]
  rfl

end Gibbs.Gradient
