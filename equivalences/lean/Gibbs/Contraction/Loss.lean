import Gibbs.Contraction.Effects
import Gibbs.Contraction.Schwarz

/-! # The score is a least-squares projection -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ : State μ} {Z : Op μ} {e : Op κ →⋆ₐ[ℂ] Op μ}
  {F : Op κ}

def loss (ρ : State μ) (B : Op μ) := (ρ.mean (B*B)).re

lemma loss_pos (ρ : State μ) {B : Op μ} (b : B.IsHermitian) : 0 ≤ loss ρ B := by
  have k := ρ.mean_nonneg (posSemidef_conjTranspose_mul_self B)
  rw [b.eq] at k
  exact (Complex.nonneg_iff.mp k).1

lemma loss_bound (ρ : State μ) {B : Op μ} (h : ‖B‖ ≤ 1) : loss ρ B ≤ 1 :=
  (Complex.re_le_norm _).trans ((ρ.mean_bound _).trans
    ((norm_mul_le _ _).trans (mul_le_one₀ h (norm_nonneg _) h)))

lemma Equation.perpendicular (d : Equation ρ Z e F) (p : Signal e Z) (A : Op κ) :
    ρ.mean ((Z-e F)*e A) + ρ.mean (e A*(Z-e F)) = 0 := by
  rw [Matrix.sub_mul,Matrix.mul_sub,← (p.comm A).eq,State.mean_diff,State.mean_diff]
  linear_combination -(d A)

lemma Equation.minimizes (d : Equation ρ Z e F) (p : Signal e Z) (b : F.IsHermitian)
    {A : Op κ} (a : A.IsHermitian) :
    loss ρ (Z-e F) ≤ loss ρ (Z-e A) := by
  have q := congrArg Complex.re (d.perpendicular p (F-A))
  have k := loss_pos ρ (embed_hermitian e (b.sub a))
  rw [show Z-e A = Z-e F + e (F-A) by rw [map_sub];abel]
  simp only [loss,Matrix.mul_add,Matrix.add_mul,State.mean_add,Complex.add_re,Complex.zero_re]
    at q k ⊢
  linarith

variable {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ} (P : Channel j f)

lemma pulling (ρ : State μ) {B : Op μ} (b : B.IsHermitian) :
    loss ρ (f (P.pull B)) ≤ loss (P.send (ρ.onAlgebra f)) B := by
  rw [loss,loss,← map_mul,← State.onAlgebra_mean,P.send_mean]
  exact (Complex.le_def.mp (sub_nonneg.mp (by
    rw [← State.mean_diff]
    exact State.mean_nonneg _ (P.schwarz b)))).1

lemma nearby {ε : ℝ} {σ : State μ} (t : CkgGap.trNorm (ρ.mat-σ.mat) ≤ ε)
    {B : Op μ} (m : ‖B‖ ≤ 3) : loss σ B ≤ loss ρ B + 9 * ε := by
  have a := (ρ.tests_iff σ).mpr t (B*B)
  have b : ‖B*B‖ ≤ 9 :=
    (norm_mul_le _ _).trans ((mul_le_mul m m (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have v := (Complex.abs_re_le_norm _).trans
    (a.trans (mul_le_mul_of_nonneg_left b ((CkgGap.trNorm_nonneg _).trans t)))
  rw [Complex.sub_re] at v
  unfold loss
  linarith [(abs_le.mp v).1]

end Contraction
end Gibbs
