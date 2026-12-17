import Magnets.Release.Certify

/-! # Cost of inserting a high-probability projection -/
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

lemma pass_l (ρ : State (Bits Λ)) (p : Projection P) (h : ‖A‖ ≤ 1) :
    ‖ρ.mean (P*A)‖ ≤ amp ρ P := by
  have e := cauchy ρ P A
  rw [p.herm.eq] at e
  exact e.trans (mul_le_of_le_one_right (nn _ _) ((bound _ _).trans h))

lemma pass_r (ρ : State (Bits Λ)) (p : Projection P) (h : ‖A‖ ≤ 1) :
    ‖ρ.mean (A*P)‖ ≤ amp ρ P := by
  rw [← norm_star,← State.mean_star,conjTranspose_mul,p.herm.eq]
  exact pass_l ρ p (by rw [Matrix.l2_opNorm_conjTranspose];exact h)

lemma gentle (ρ : State (Bits Λ)) (p : Projection P) (h : ‖A‖ ≤ 1) :
    ‖ρ.mean A - ρ.mean (P*A*P)‖ ≤ 2*amp ρ (1-P) := by
  have e : A-P*A*P = (1-P)*A + (P*A)*(1-P) := by
    rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one];abel
  rw [← State.mean_diff,e,State.mean_add,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (pass_l ρ p.other h)
    (pass_r ρ p.other ((norm_mul_le _ _).trans (mul_le_one₀ p.bound (norm_nonneg _) h))))

lemma replace_mean (ρ : State (Bits Λ)) (p : Projection P)
    (h : ‖A‖ ≤ 1) (g : ‖G‖ ≤ 1) (u : Commute A P)
    (v : P*G*P = z • P) (k : ‖z‖ ≤ 1) :
    ‖ρ.mean (A*G) - z*ρ.mean A‖ ≤ 4*amp ρ (1-P) := by
  have e : P*(A*G)*P = z • (P*A*P) := by
    rw [← Matrix.mul_assoc,u.eq.symm,Matrix.mul_assoc A,Matrix.mul_assoc A,v,
      Matrix.mul_smul,Matrix.mul_assoc,p.sq]
  have a := gentle ρ p ((norm_mul_le A G).trans (mul_le_one₀ h (norm_nonneg _) g))
  rw [e,State.mean_smul] at a
  apply (norm_sub_le_norm_sub_add_norm_sub _ (z * ρ.mean (P*A*P)) _).trans
  rw [← mul_sub]
  have b := norm_mul_le z (ρ.mean (P*A*P)-ρ.mean A)
  rw [norm_sub_rev (ρ.mean (P*A*P))] at b
  have c := b.trans ((mul_le_of_le_one_left (norm_nonneg _) k).trans (gentle ρ p h))
  linarith only [a,c]

end Magnets.Lee
