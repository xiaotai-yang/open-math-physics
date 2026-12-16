import Gibbs.Threshold.Bounds
import Gibbs.Readout.Signal

/-! # Polynomial calculus in a fixed eigenbasis -/
noncomputable section
open Polynomial Finset Real Filter
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Threshold
open Rotation Detector CkgGap
variable {p q g h : ℝ[X]} {a b c x y z δ ε ζ L M C : ℝ}
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B Y P : Op μ} {D : Energy μ}
  {ρ : State μ} {f g' : μ → ℝ}

def act (p : ℝ[X]) (A : Op μ) : Op μ := aeval A p

lemma constant (x : ℝ) (A : Op μ) : act (Polynomial.C x) A = (x:ℂ) • 1 := by
  rw [act,aeval_C,Algebra.algebraMap_eq_smul_one,Complex.coe_smul]
  rfl

lemma sum_act (p q : ℝ[X]) (A : Op μ) : act (p+q) A = act p A + act q A := map_add _ _ _

lemma step (p : ℝ[X]) (A : Op μ) : act (p*X) A = act p A * A := by
  rw [act,map_mul,aeval_X]
  rfl

lemma step' (p : ℝ[X]) (A : Op μ) :
    act (derivative (p*X)) A = act (derivative p) A * A + act p A := by
  rw [derivative_mul,derivative_X,mul_one,sum_act,step]

lemma diagonalize (p : ℝ[X]) (D : Energy μ) :
    D.toBasis (act p D.mat) = diagonal (fun i => ((p.eval (D.E i):ℝ):ℂ)) := by
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [constant,Energy.toBasis_smul,Energy.toBasis_one,eval_C]
    rw [←diagonal_one,←diagonal_smul]
    congr 1
    funext i
    exact mul_one _
  | add p q u v =>
    simp only [sum_act,Energy.toBasis_add,u,v,diagonal_add,eval_add,Complex.ofReal_add]
  | monomial n a u =>
    rw [pow_succ,←mul_assoc,step,Energy.toBasis_mul,u,Energy.toBasis_mat,diagonal_mul_diagonal]
    simp only [eval_mul,eval_X,Complex.ofReal_mul]

lemma herm (h : A.IsHermitian) (p : ℝ[X]) : (act p A).IsHermitian := by
  let D := Energy.ofHermitian A h
  have e : D.mat = A := Energy.ofHermitian_mat _ _
  apply D.toBasis_injective
  rw [Energy.toBasis_star,←e,diagonalize,diagonal_conjTranspose]
  congr 1
  funext i
  simp

lemma spectrum (p : D.mat.PosSemidef) (e : ‖D.mat‖ ≤ 1) (i : μ) :
    D.E i ∈ Set.Icc (0:ℝ) 1 := by
  have h : (D.toBasis D.mat).PosSemidef := p.conjTranspose_mul_mul_same _
  have v := (Complex.nonneg_iff.mp (h.diag_nonneg (i:=i))).1
  rw [Energy.toBasis_mat,diagonal_apply_eq,Complex.ofReal_re] at v
  exact ⟨v,(le_abs_self _).trans ((D.energy_bound _).trans e)⟩

end Gibbs.Threshold
