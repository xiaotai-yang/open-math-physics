import Gibbs.Fourier.Modes
import Gibbs.Fourier.Order

/-!
# A frequency-independent bound on a pair of mode lists

Factor the coefficient matrix on the concatenation of the two frequency
lists. Both diagonal bounds and the cross term then use the same factor.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.CKG.Modes

variable {ι α : Type*} [Fintype ι] [Fintype α]
  {k : ℝ → ℝ → ℝ}

def mix (X : Modes ι) (R : α → X.label → ℂ) (a : α) : Op ι :=
  ∑ i, R a i • X.part i

lemma pair_of_factor (X Y : Modes ι) (R : α → X.label → ℂ) (S : α → Y.label → ℂ)
    (h : ∀ i j, (k (X.ν i) (Y.ν j) : ℂ) = ∑ a, star (R a i) * S a j) (A : Op ι) :
    pair k X Y A = ∑ a, (mix X R a)ᴴ * A * mix Y S a := by
  simp only [pair, h, Finset.sum_smul, mix, conjTranspose_sum, Matrix.sum_mul,
    Matrix.mul_sum, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Finset.smul_sum, smul_smul]
  rw [sum_comm (f := fun (i : X.label) (j : Y.label) =>
    ∑ a, (star (R a i) * S a j) • ((X.part i)ᴴ * A * Y.part j))]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  rw [mul_comm (S a j)]

variable [DecidableEq ι]

lemma pair_psd (X : Modes ι) (h : (gram k X.ν).PosSemidef) :
    (pair k X X 1).PosSemidef := by
  obtain ⟨R,e⟩ := psd_factor h
  have p (i j : X.label) : (k (X.ν i) (X.ν j) : ℂ) = ∑ a, star (R a i) * R a j := by
    have y := congrArg (fun A : Op X.label => A i j) e
    simpa only [gram, of_apply, Matrix.mul_apply, conjTranspose_apply] using y
  rw [pair_of_factor X X R R p]
  simp only [mul_one, ← column_product]
  exact posSemidef_conjTranspose_mul_self _

lemma pair_norm_drop (X : Modes ι) :
    ‖pair coeff X X 1‖ ≤ ‖pair overlap X X 1‖ := by
  apply psd_norm_mono (pair_psd X (accepted_gram.psd X.ν))
  rw [← pair_sub]
  exact pair_psd X (rejected_gram.psd X.ν)

lemma bound_from_diagonal (X : Modes ι) (R : α → X.label → ℂ)
    (e : ∀ i j, (coeff (X.ν i) (X.ν j) : ℂ) = ∑ a, star (R a i) * R a j)
    {C : ℝ} (hc : 0 ≤ C) (p : ‖pair overlap X X 1‖ ≤ C^2) :
    ‖column (mix X R)‖ ≤ C := by
  apply le_of_sq_le_sq _ hc
  rw [column_norm]
  have y := X.pair_norm_drop.trans p
  rw [pair_of_factor X X R R e] at y
  simpa only [mul_one] using y

theorem pair_bound (X Y : Modes ι) {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (p : ‖pair overlap X X 1‖ ≤ B^2) (q : ‖pair overlap Y Y 1‖ ≤ C^2) (A : Op ι) :
    ‖pair coeff X Y A‖ ≤ B * ‖A‖ * C := by
  let ν := Sum.elim X.ν Y.ν
  obtain ⟨R,e⟩ := kernel_factor ν
  have a (i j) : (coeff (ν i) (ν j) : ℂ) = ∑ a, star (R a i) * R a j := by
    have y := congrArg (fun A : Op (X.label ⊕ Y.label) => A i j) e
    simpa only [kernel, gram, of_apply, Matrix.mul_apply, conjTranspose_apply] using y
  let U := fun k (i : X.label) => R k (Sum.inl i)
  let V := fun k (j : Y.label) => R k (Sum.inr j)
  have u := bound_from_diagonal X U (fun i j => a (.inl i) (.inl j)) hb p
  have v := bound_from_diagonal Y V (fun i j => a (.inr i) (.inr j)) hc q
  rw [pair_of_factor X Y U V (fun i j => a (.inl i) (.inr j))]
  exact (column_cauchy _ _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right u (norm_nonneg _)) v (norm_nonneg _)
      (mul_nonneg hb (norm_nonneg _)))

end Gibbs.CKG.Modes
