import Gibbs.Rows.Pointwise

/-! # A Gaussian integral formula for the band operator -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}

lemma window_overlap (u v : ℝ) : bare u v = base * overlap (sqrt 2*u) (sqrt 2*v) := by
  rw [bare_eq,overlap,←mul_sub,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring_nf

lemma phase_scale (u ν t : ℝ) :
    phase (sqrt 2*ν - sqrt 2*u) t = phase (-(sqrt 2*u)) t * phase ν (sqrt 2*t) := by
  rw [sub_eq_add_neg,add_comm,Ordered.phase_plus]
  simp only [phase,Complex.ofReal_mul]
  congr 2
  ring

def integrandBand (D : Energy μ) (P : Op μ) (u t : ℝ) :=
  ((CKG.density t:ℂ)*phase (-(sqrt 2*u)) t) • D.rotate (sqrt 2*t) P

lemma band_at (D : Energy μ) (P : Op μ) (u t : ℝ) :
    integrandBand D P u t = ∑ i, ((CKG.density t:ℂ) *
      phase (sqrt 2*D.freq i - sqrt 2*u) t) • D.piece i P := by
  rw [integrandBand]
  have h := congrArg (D.rotate (sqrt 2*t)) (D.pieces P)
  rw [←h,Energy.rotate_sum,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Energy.rotate_piece,phase_scale,smul_smul,mul_assoc]

lemma band_int (D : Energy μ) (P : Op μ) (u : ℝ) : Integrable (integrandBand D P u) := by
  rw [show integrandBand D P u = _ from funext (band_at D P u)]
  exact integrable_finset_sum _ fun _ _ => (phase_integrable _).smul_const _

lemma band_formula (D : Energy μ) (P : Op μ) (u : ℝ) :
    band D P u = (base:ℂ) • ∫ t, integrandBand D P u t := by
  simp_rw [band_at]
  have h (i : μ × μ) := (phase_integrable (sqrt 2*D.freq i - sqrt 2*u)).smul_const
    (D.piece i P)
  erw [integral_finset_sum _ (fun i _ => h i)]
  rw [Finset.smul_sum,band]
  refine sum_congr rfl fun i _ => ?_
  erw [integral_smul_const,gaussian_identity]
  rw [window_overlap,Complex.ofReal_mul,smul_smul]

theorem band_norm (D : Energy μ) (P : Op μ) (u : ℝ) :
    ‖band D P u‖ ≤ base*‖P‖ := by
  rw [band_formula,norm_smul,Complex.norm_real,Real.norm_of_nonneg base_pos.le]
  apply mul_le_mul_of_nonneg_left _ base_pos.le
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (band_int D P u).norm (CKG.density_integrable.mul_const ‖P‖) ?_).trans_eq
  · rw [integral_mul_const,CKG.density_mass,one_mul]
  intro t
  dsimp only [integrandBand]
  rw [norm_smul,norm_mul,phase_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (CKG.density_pos _).le]
  exact mul_le_mul_of_nonneg_left (D.rotate_norm _ _) (CKG.density_pos t).le

end Rows
end Gibbs
