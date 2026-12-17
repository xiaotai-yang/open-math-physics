import Magnets.Release.Gentle

/-! # From a local success test to arbitrary observables -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}
variable {p q : Compass}

open Gibbs.Detector

theorem Success.cov (h : Success ρ T r) (a : Supported S A) (g : Supported T G)
    (d : Disjoint S T) (u : ‖A‖ ≤ 1) (v : ‖G‖ ≤ 1) (w : 0 < t) :
    ‖covariance ρ A G‖ ≤ 4*(t+r/t) := by
  obtain ⟨P,p,e⟩ := h
  have f : amp ρ (1-P)^2 ≤ r := by
    rw [amp_pass ρ p.toProjection.other]
    exact (prob_other ρ P).le.trans e
  have c := supported_commute a p.support d
  obtain ⟨z,j,m⟩ := p.compress G g
  have k := j.trans v
  have b := replace_mean ρ p.toProjection u v c m k
  have l := replace_mean ρ p.toProjection (le_of_eq norm_one) v (Commute.one_left P) m k
  rw [one_mul,State.mean_one,mul_one,norm_sub_rev] at l
  have q : ‖z*ρ.mean A-ρ.mean A*ρ.mean G‖ ≤ 4*amp ρ (1-P) := by
    rw [mul_comm z,← mul_sub]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((ρ.mean_bound _).trans u)).trans l)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (z*ρ.mean A) _).trans
  apply (add_le_add b q).trans
  apply le_of_mul_le_mul_right _ w
  rw [mul_assoc (4:ℝ) (t+r/t),add_mul t,div_mul_cancel₀ _ w.ne']
  nlinarith only [f,sq_nonneg (t-amp ρ (1-P))]

end Magnets.Lee
