import Gibbs.Parent.Envelope

/-! # A volume-independent continuity modulus for the accepted Gaussian filters -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}


def wave (u t : ℝ) := (accept u:ℂ)*((CKG.density t:ℂ)*phase (-(sqrt 2*u)) t)

lemma norm_wave (u t : ℝ) : ‖wave u t‖ ≤ CKG.density t := by
  rw [wave,norm_mul,norm_mul,phase_norm,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (accept_pos _).le,Real.norm_of_nonneg (CKG.density_pos _).le]
  exact mul_le_of_le_one_left (CKG.density_pos _).le (accept_le u)

lemma continuous_wave : Continuous (fun p : ℝ × ℝ => wave p.1 p.2) := by
  unfold wave accept CKG.density phase
  fun_prop

lemma wave_int (u : ℝ) : Integrable (wave u) :=
  (phase_integrable (-(sqrt 2*u))).const_mul _

def modulus (u v : ℝ) := Rows.base * ∫ t, ‖wave u t-wave v t‖

lemma modulus_self (u : ℝ) : modulus u u = 0 := by simp [modulus]

lemma modulus_cont (u : ℝ) : Continuous (modulus u) := by
  apply continuous_const.mul
  apply continuous_of_dominated (bound := fun t => CKG.density t + CKG.density t)
  · intro v
    exact ((wave_int u).sub (wave_int v)).norm.aestronglyMeasurable
  · intro v
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (norm_wave _ _) (norm_wave _ _))
  · exact CKG.density_integrable.add CKG.density_integrable
  exact Filter.Eventually.of_forall fun t =>
    (continuous_const.sub (continuous_wave.comp (continuous_id.prodMk (continuous_const (y:=t))))).norm

end Gibbs.Binning
