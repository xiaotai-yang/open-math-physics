import Gibbs.Rows.Cutoff

/-! # Removing the large-frequency tail preserves exponential accuracy -/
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
variable {d R n : ℕ} {Λ S : Region d} {V : Interaction d} {J r T : ℝ}
  {H : Energy (Bits Λ)} {Z : Op (Bits Λ)}

lemma cut_close (a : 0 < r) (q : 0 ≤ T)
    (h : ∀ u, ‖band D P u‖ ≤ front r * exp (-r*|u|)) :
    ‖cut D P T-P‖ ≤ tailCost r * tail r T := by
  have p := (front_pos r).le
  have z := inv_nonneg.mpr norming_pos.le
  have w := (tail_finite a).const_mul (front r*tail r T)
  rw [norm_sub_rev,cut_diff,norm_smul,Complex.norm_real,Real.norm_of_nonneg z]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on (band_finite D P).norm.integrableOn w.integrableOn
      measurableSet_Icc.compl fun u b => (h u).trans
        ((mul_le_mul_of_nonneg_left (tail_bound a q b) p).trans_eq
          (mul_assoc _ _ _).symm)).trans
            (setIntegral_le_integral w (Filter.Eventually.of_forall fun u =>
              mul_nonneg (mul_nonneg p (tail_nonneg r T)) (tail_nonneg r u))))) z) ?_
  rw [integral_const_mul,tailCost]
  exact le_of_eq (by ring)

lemma cut_estimate {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (F : Op μ →L[ℝ] W) (q : 0 ≤ T)
    (k : ∀ u ∈ Set.Icc (-T) T, ‖F (band D P u)‖ ≤ x) :
    ‖F (cut D P T)‖ ≤ norming⁻¹*(2*T)*x := by
  have z := inv_nonneg.mpr norming_pos.le
  rw [cut,Complex.coe_smul,map_smul,norm_smul,Real.norm_of_nonneg z,
      ←F.integral_comp_comm (band_finite D P).integrableOn]
  refine (mul_le_mul_of_nonneg_left
    (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top) k) z).trans_eq ?_
  rw [Real.volume_real_Icc,max_eq_left (by linarith)]
  ring

end Rows
end Gibbs
