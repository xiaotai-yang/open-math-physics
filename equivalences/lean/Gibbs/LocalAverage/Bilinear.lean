import Gibbs.LocalAverage.Rim

/-! # The quadratic cross term of two arbitrary operators -/
noncomputable section
open Finset Real Filter
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalAverage
open CkgGap Rotation Detector Response
variable {d r s t w n : ℕ} {Λ I S Q T : Region d} {x y z : Site d}
  {f g : Site d → ℝ} {a b c ε : ℝ}
variable {μ : Type} [Fintype μ] [DecidableEq μ] {H : Sample d} {η : ℝ}
  {F : Site d → Op H.Space} {ρ : State μ}
variable {A B : Op μ} {σ : State H.Space}

def pair (ρ : State μ) (A B : Op μ) :=
  wt ρ (Aᴴ*B) + wt ρ (Bᴴ*A)

lemma pair_self (ρ : State μ) (A : Op μ) : pair ρ A A = 2*(amp ρ A)^2 := by
  rw [pair,two_mul,amp_sq]

lemma variance (ρ : State μ) (A B : Op μ) :
    amp ρ (B-A)^2 = amp ρ B^2 + amp ρ A^2 - pair ρ A B := by
  rw [amp_sq,amp_sq,amp_sq,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,pair]
  simp only [wt,State.mean_diff,Complex.sub_re]
  ring

lemma pair_le (ρ : State μ) (u : ‖A‖ ≤ 1) (v : ‖B‖ ≤ 1) : |pair ρ A B| ≤ 2 := by
  have l {C D : Op μ} (h : ‖C‖ ≤ 1) (k : ‖D‖ ≤ 1) : |wt ρ (Cᴴ*D)| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans ((cauchy _ _ _).trans
      ((mul_le_of_le_one_right (nn _ _) ((Detector.bound _ _).trans k)).trans
        ((Detector.bound _ _).trans h)))
  exact (abs_add_le _ _).trans ((add_le_add (l u v) (l v u)).trans_eq (by norm_num))

lemma pair_av (ρ : State μ) (A : Op μ) (U : Site d → Op μ) (r : ℕ) (x : Site d) :
    pair ρ A (block r U x) = av r (fun y => pair ρ A (U y)) x := by
  have p : Aᴴ * block r U x = block r (fun y => Aᴴ*U y) x := by
    rw [block,block,Matrix.mul_smul,Finset.mul_sum]
  have q : (block r U x)ᴴ * A = block r (fun y => (U y)ᴴ*A) x := by
    rw [block,block,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      Matrix.conjTranspose_sum,Matrix.smul_mul,Finset.sum_mul]
  simp only [pair,p,q,wt_block,LocalAverage.add]

end Gibbs.LocalAverage
