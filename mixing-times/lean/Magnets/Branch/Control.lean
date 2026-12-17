import Magnets.Branch.Cov

/-!
# All real two-site covariances are controlled by one correlation

Add the estimates for equal signs, then those for opposite signs.
The mixed contributions cancel in each sum.
-/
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

lemma Branch.axes (p : Branch s ρ) (f : Facing s i A) (h : Facing s i (-A))
    (k : Plain A) (l : Facing s j B) (r : Facing s j (-B)) (m : Plain B) :
    ‖covariance ρ A B‖ ≤ bond s ρ i j := by
  have e := p.signed f l
  have g := p.signed f r
  have q := p.signed h l
  have v := p.signed h r
  have n (X Y : Op (Bits Λ)) : covariance ρ X (-Y) = -covariance ρ X Y := by
    rw [covariance,covariance,Matrix.mul_neg,State.mean_neg,State.mean_neg,mul_neg]
    ring
  have w : covariance ρ (J i) (J j) = ρ.mean (J i * J j) := by
    rw [covariance,p.mean_j,zero_mul,sub_zero]
  simp only [cov_expand,cov_neg,n,w,Complex.add_re,Complex.neg_re] at e g q v
  have z : |s i.val*s j.val| = 1 := by rw [abs_mul,sign_abs _ p.signs,sign_abs _ p.signs,one_mul]
  rw [p.cov_norm k m,← one_mul |(covariance ρ A B).re|,← z,← abs_mul,abs_le,bond]
  constructor <;> linarith only [e,g,q,v]

lemma Branch.xz (p : Branch s ρ) (i j : Λ) :
    ‖covariance ρ (σX i) (σZ j)‖ ≤ bond s ρ i j :=
  p.axes (face_x s _) (face_nx s _) (plain_x _) (face_z s _) (face_nz s _) (plain_z _)

lemma Branch.zz (p : Branch s ρ) (i j : Λ) :
    ‖covariance ρ (σZ i) (σZ j)‖ ≤ bond s ρ i j :=
  p.axes (face_z s _) (face_nz s _) (plain_z _) (face_z s _) (face_nz s _) (plain_z _)

lemma Branch.bond_pos (p : Branch s ρ) (i j : Λ) : 0 ≤ bond s ρ i j :=
  (norm_nonneg _).trans (p.zz i j)

lemma Branch.jz (p : Branch s ρ) (h : i ≠ j) : covariance ρ (J i) (σZ j) = 0 := by
  rw [covariance,p.mean_j,zero_mul,sub_zero]
  exact p.mixed (plain_z _) (herm_z _) (center (supp_j (at_self i)) (off h.symm)).2

end Magnets.Lee
