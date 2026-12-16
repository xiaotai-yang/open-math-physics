import Gibbs.Double.Distance
import Gibbs.Static.Exterior
import Gibbs.Recovery.Expansion
import Gibbs.Conditioning.Pairing

/-! # A scalar Young inequality in an arbitrary quantum state -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery CkgGap Double
namespace Equilibrium

variable {μ κ α : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype α] {A B M L : Op μ} {ρ σ : State μ} {X : α → Op μ} {t δ : ℝ}

def avg (ρ : State μ) (A : Op μ) : ℝ := (ρ.mean A).re

lemma avg_sub (ρ : State μ) (A B : Op μ) : avg ρ (A-B) = avg ρ A - avg ρ B :=
  congrArg Complex.re (ρ.mean_diff A B)

lemma avg_add (ρ : State μ) (A B : Op μ) : avg ρ (A+B) = avg ρ A + avg ρ B :=
  congrArg Complex.re (ρ.mean_add A B)

lemma avg_smul (ρ : State μ) (x : ℝ) (A : Op μ) : avg ρ ((x:ℂ) • A) = x * avg ρ A := by
  rw [avg,State.mean_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]; rfl

lemma avg_one (ρ : State μ) : avg ρ 1 = 1 := by rw [avg,State.mean_one,Complex.one_re]

lemma avg_sum (ρ : State μ) (X : α → Op μ) : avg ρ (∑ i, X i) = ∑ i, avg ρ (X i) := by
  have t : ρ.mean (∑ i, X i) = ∑ i, ρ.mean (X i) := map_sum ρ.meanMap X univ
  rw [avg,t,Complex.re_sum]; rfl

lemma sq_pos (ρ : State μ) (h : A.IsHermitian) : 0 ≤ avg ρ (A*A) := by
  have p := (Complex.nonneg_iff.mp (ρ.mean_nonneg (posSemidef_conjTranspose_mul_self A))).1
  rwa [h.eq] at p

omit [Fintype μ] [DecidableEq μ] in
lemma herm_real (x : ℝ) (h : A.IsHermitian) : ((x:ℂ) • A).IsHermitian :=
  h.smul (by simp [IsSelfAdjoint])

lemma quadratic (ρ : State μ) (h : A.IsHermitian) (x : ℝ) :
    0 ≤ avg ρ (A*A) + x * avg ρ A + x * avg ρ A + x*x := by
  have b := sq_pos ρ (h.add (herm_real x isHermitian_one))
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,one_mul,avg_add,avg_add,avg_add,
    avg_smul,avg_smul,avg_smul,avg_one,mul_one] at b
  linarith

end Equilibrium
end Gibbs
