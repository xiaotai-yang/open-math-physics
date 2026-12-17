import Magnets.Swap.Distance

/-! # Exponentiating an involution on its two eigenspaces -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w x y z t m h r f g δ ε : ℝ}
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B X Y : Op μ} {P Q V : Op μ → Prop}

lemma exp_eigenspace (p : A*B = (t:ℂ) • B) :
    NormedSpace.exp A * B = (exp t:ℂ) • B := by
  have y (n : ℕ) : A^n * B = (t:ℂ)^n • B := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Matrix.mul_assoc,p,Matrix.mul_smul,ih,smul_smul,pow_succ']
  rw [Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]
  apply ((NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) A).mul_right B).unique
  simpa only [Matrix.smul_mul,y,smul_smul,smul_eq_mul] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (t:ℂ)).smul_const B

lemma exp_involution (h : A*A = 1) (t : ℝ) :
    NormedSpace.exp ((t:ℂ) • A) = (cosh t:ℂ) • (1:Op μ) + (sinh t:ℂ) • A := by
  have p := exp_eigenspace (A:=(t:ℂ) • A) (B:=1+A) (t:=t) (by
    rw [Matrix.smul_mul,Matrix.mul_add,h,mul_one,add_comm A])
  have q := exp_eigenspace (A:=(t:ℂ) • A) (B:=1-A) (t:= -t) (by
    rw [Matrix.smul_mul,Matrix.mul_sub,h,mul_one,Complex.ofReal_neg,neg_smul,← smul_neg,
      neg_sub])
  rw [Matrix.mul_add,mul_one] at p
  rw [Matrix.mul_sub,mul_one] at q
  rw [cosh_eq,sinh_eq,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_ofNat]
  have k := congrArg (fun X : Op μ => (1/2:ℂ) • X) (congrArg₂ (· + ·) p q)
  refine Eq.trans ?_ (k.trans ?_) <;> module

end Magnets.Lee.Flow
