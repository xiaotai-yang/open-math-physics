import Magnets.Wave.Tail

/-! # Composition without a multiplicative loss per site

The exact partial product S has bounded small imaginary translates.
W is an approximation. Only its averaged columns and its thermal
residual are carried between steps.
-/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable {n : ℕ} {c w r z δ H : ℝ} {S U V W : Op μ}

def Track (D : Energy μ) (s : ℝ) (Y S : Op μ) (c w : ℝ) : Prop :=
  ∃ W, Column D s (W-S) c ∧ defect D s Y W ≤ w

lemma Track.start (D : Energy μ) (s : ℝ) (Y : Op μ) : Track D s Y 1 0 0 :=
  ⟨1,.of_norm (by rw [sub_self,norm_zero]),defect_one _ _ _⟩

lemma Track.mono (k : Track D s Y S c w) (m : c ≤ r) (l : w ≤ z) :
    Track D s Y S r z := by
  obtain ⟨W,h,g⟩ := k
  exact ⟨W,h.mono m,g.trans l⟩

structure Letter (D : Energy μ) (s : ℝ) (Y U : Op μ) (δ z : ℝ) : Prop where
  unit : ‖U‖ ≤ 1
  approx : ∃ V, ‖V‖ ≤ 1 ∧ ‖V-U‖ ≤ δ ∧ defect D s Y V ≤ z

lemma Letter.build (u : ‖U‖ ≤ 1) (e : ‖V-U‖ ≤ δ) (g : defect D s Y V ≤ z) :
    Letter D s Y U (2*δ) z := by
  have q := (norm_nonneg _).trans e
  have d : 0 < 1+δ := by positivity
  have m : ‖V‖ ≤ 1+δ := by
    linarith only [u,e,norm_sub_norm_le V U]
  let v := ((1+δ)⁻¹:ℝ)
  have p : 0 ≤ v := inv_nonneg.mpr d.le
  have l : v ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨u,(v:ℂ) • V,?_,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg p]
    exact (mul_le_mul_of_nonneg_left m p).trans_eq (inv_mul_cancel₀ d.ne')
  · rw [← sub_add_sub_cancel ((v:ℂ) • V) V U]
    refine (norm_add_le _ _).trans ?_
    rw [show (v:ℂ) • V - V = ((v:ℂ)-1) • V by rw [sub_smul,one_smul],norm_smul,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr l)]
    have t : (-(v-1))*(1+δ) = δ := by unfold v;field_simp;ring
    linarith only [t,mul_le_mul_of_nonneg_left m (neg_nonneg.mpr (sub_nonpos.mpr l)),e]
  · rw [defect,size_smul,Complex.norm_real,Real.norm_of_nonneg p]
    exact (mul_le_of_le_one_left (size_pos _ _ _ _) l).trans g

lemma step_error (m : Column D s (W-S) c) (h : ‖S‖ ≤ 1) (k : ‖V‖ ≤ 1)
    (e : ‖V-U‖ ≤ δ) :
    Column D s (V*W-U*S) (c+δ) := by
  have j := (m.mul k).add ((Column.of_norm h).mul e)
  rw [one_mul,mul_one,mul_sub,sub_mul,sub_add_sub_cancel] at j
  exact j

lemma step_size (m : Column D s (W-S) c) (h : ‖S‖ ≤ 1) (k : ‖V‖ ≤ 1) (e : c ≤ 1) :
    Column D s (V*W) 2 := by
  have j := ((m.add (Column.of_norm h)).mul k)
  rw [sub_add_cancel] at j
  exact j.mono (by linarith)

end Magnets.Wave
