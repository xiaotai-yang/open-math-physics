import Magnets.Relative.Form

/-! # Gains from a large local excitation energy -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a p q : ℝ}

variable {L N R T X Y : Op μ} {ε δ c u : ℝ}
open Gibbs.Detector

open Purity
variable {P : Op μ}

/-- The parameter is the square root of the excitation energy. -/
structure Gap (H P : Op μ) (a : ℝ) : Prop where
  nn : H.PosSemidef
  proj : Projection P
  cost : 0 < a
  bound : (H - (↑(a^2):ℂ) • (1-P)).PosSemidef

lemma Gap.penalty (g : Gap H P a) (ρ : State μ) (X : Op μ) :
    (a * amp ρ ((1-P)*X))^2 ≤ charge ρ H X := by
  have r := avg_pos ρ (g.bound.conjTranspose_mul_mul_same X)
  rw [Matrix.mul_sub,Matrix.sub_mul,mul_smul_comm,smul_mul_assoc,avg_sub,avg_scale] at r
  rw [mul_pow,amp_sq,Rotation.wt,conjTranspose_mul,g.proj.other.herm.eq,
    ← Matrix.mul_assoc,Matrix.mul_assoc Xᴴ,g.proj.other.sq,charge_eq]
  unfold avg at r ⊢
  linarith only [r,sq_nonneg (amp ρ X)]

lemma Gap.high (g : Gap H P a) (h : (1-P)*R*(1-P)=R) (o : 0 ≤ ε)
    (m : ‖R‖ ≤ ε*a^2) : Relative H R ε := by
  intro ρ X Y
  have e : Xᴴ*R*Y = ((1-P)*X)ᴴ*R*((1-P)*Y) := by
    rw [conjTranspose_mul,g.proj.other.herm.eq,←Matrix.mul_assoc (Xᴴ * (1-P)*R),
      Matrix.mul_assoc Xᴴ (1-P),Matrix.mul_assoc Xᴴ ((1-P)*R),h]
  rw [e]
  refine (cauchy_mid _ _ _ _).trans ((mul_le_mul_of_nonneg_right m
    (mul_nonneg (Detector.nn _ _) (Detector.nn _ _))).trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ o
  nlinarith only [g.penalty ρ X,g.penalty ρ Y,charge_nn ρ g.nn X,charge_nn ρ g.nn Y,
    sq_nonneg (a*amp ρ ((1-P)*X)-a*amp ρ ((1-P)*Y))]

lemma cross_term (g : Gap H P a) (m : 2*‖R‖ ≤ ε*a) (o : 0 ≤ ε)
    (ρ : State μ) (X Y : Op μ) :
    ‖R‖ * (amp ρ ((1-P)*X)*amp ρ Y) ≤ ε/2 * (charge ρ H X + charge ρ H Y) := by
  have k := mul_le_mul_of_nonneg_right (show ‖R‖ ≤ ε/2*a by linarith)
    (mul_nonneg (nn ρ ((1-P)*X)) (nn ρ Y))
  rw [mul_assoc] at k
  apply k.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [g.penalty ρ X,amp_charge ρ g.nn Y,charge_nn ρ g.nn X,charge_nn ρ g.nn Y,
    sq_nonneg (a*amp ρ ((1-P)*X)-amp ρ Y)]

lemma Gap.low (g : Gap H P a) (h : P*R*P=0) (o : 0 ≤ ε)
    (m : 2*‖R‖ ≤ ε*a) : Relative H R ε := by
  intro ρ X Y
  have e : Xᴴ*R*Y = ((1-P)*X)ᴴ*R*Y + Xᴴ*(P*R)*((1-P)*Y) := by
    rw [conjTranspose_mul,g.proj.other.herm.eq]
    rw [←Matrix.mul_assoc (Xᴴ*(P*R)),Matrix.mul_assoc Xᴴ (P*R),Matrix.mul_sub (P*R),h]
    noncomm_ring
  have j := cross_term g m o ρ X Y
  have l := cross_term g (R:=P*R) (le_trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le P R).trans (mul_le_of_le_one_left (norm_nonneg _) g.proj.bound))
    zero_le_two) m) o ρ Y X
  rw [mul_comm (amp ρ ((1-P)*Y))] at l
  rw [e,State.mean_add]
  exact (norm_add_le _ _).trans ((add_le_add ((cauchy_mid _ _ _ _).trans j)
    ((cauchy_mid _ _ _ _).trans l)).trans_eq (by ring))

end Chiral
end Magnets
