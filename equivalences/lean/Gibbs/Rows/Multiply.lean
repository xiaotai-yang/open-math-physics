import Gibbs.Rows.Single

/-! # A Leibniz estimate for products of arbitrary filtered operators -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}
open Ordered
variable {L K w : ℝ}

def Control (D : Energy μ) (Y A : Op μ) (w L : ℝ) :=
  Tested D Y A L (sqrt w*L)

lemma Control.enlarge (a : Control D Y A w K) (b : K ≤ L) : Control D Y A w L := by
  intro s h t
  rcases a s h t with ⟨i,j⟩
  exact ⟨i.trans b,j.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left b (sqrt_nonneg _)) (exp_nonneg _))⟩

lemma move_product (D : Energy μ) (A B : Op μ) (s t : ℝ) :
    move D (A*B) s t = move D A s t * move D B s t := by
  rw [move,move,move,slide_prod]
  simpa only [rotate_adj,conjTranspose_conjTranspose] using
    D.rotate_mult t (D.slide s A)ᴴ (D.slide s B)

lemma Control.mul (a : Control D Y A w K) (b : Control D Y B w L) :
    Control D Y (A*B) w (2*K*L) := by
  intro s h t
  rcases a s h t with ⟨i,j⟩
  rcases b s h t with ⟨k,l⟩
  have i₁ := (le_add_of_nonneg_right (norm_nonneg _)).trans i
  have i₂ := (le_add_of_nonneg_left (norm_nonneg _)).trans i
  have k₁ := (le_add_of_nonneg_right (norm_nonneg _)).trans k
  have k₂ := (le_add_of_nonneg_left (norm_nonneg _)).trans k
  have z := (norm_nonneg _).trans i₁
  rw [move_product,slide_prod,row_prod]
  constructor
  · refine (add_le_add ((norm_mul_le _ _).trans (mul_le_mul i₁ k₁ (norm_nonneg _) z))
      ((norm_mul_le _ _).trans (mul_le_mul i₂ k₂ (norm_nonneg _) z))).trans_eq ?_
    ring
  apply (hs_add _ _).trans
  refine (add_le_add ((matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans
    (mul_le_mul i₁ l (matHsNorm_nonneg _) z))
      ((matHsNorm_mul_le_hsNorm_mul_opNorm _ _).trans
        (mul_le_mul j k₂ (norm_nonneg _) ((matHsNorm_nonneg _).trans j)))).trans_eq ?_
  ring

lemma slide_one (D : Energy μ) (s : ℝ) : D.slide s 1 = 1 := by
  rw [Energy.slide,mul_one,Energy.power_mul,add_neg_cancel,Energy.power_zero]

lemma Control.one [Nonempty μ] (D : Energy μ) (Y : Op μ) (w : ℝ) :
    Control D Y 1 w 2 := by
  intro s _ t
  have h : move D 1 s t = 1 := by
    rw [move,slide_one,Energy.rotor_action,mul_one]
    exact (D.rotor_unit t).2
  rw [h,slide_one,norm_one,Regularization.row,slide_one,one_mul,mul_one,sub_self,
    ←flat_norm,show flat (0 : Op μ) = 0 from rfl,norm_zero]
  exact ⟨by norm_num,by positivity⟩

end Rows
end Gibbs
