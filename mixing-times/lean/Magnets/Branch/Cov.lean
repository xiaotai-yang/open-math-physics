import Magnets.Branch.Compass

/-! # Algebra of the covariance -/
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

lemma cov_smul (ρ : State (Bits Λ)) (z w : ℂ) (A B : Op (Bits Λ)) :
    covariance ρ (z • A) (w • B) = z*w*covariance ρ A B := by
  simp only [covariance,Matrix.smul_mul,Matrix.mul_smul,State.mean_smul]
  ring

lemma cov_scale (ρ : State (Bits Λ)) (z : ℂ) (A B : Op (Bits Λ)) :
    covariance ρ (z • A) B = z*covariance ρ A B := by
  simpa only [one_smul,mul_one] using cov_smul ρ z 1 A B

lemma cov_neg (ρ : State (Bits Λ)) (A B : Op (Bits Λ)) :
    covariance ρ (-A) B = -covariance ρ A B := by
  rw [covariance,covariance,Matrix.neg_mul,State.mean_neg,State.mean_neg,neg_mul]
  ring

lemma cov_add (ρ : State (Bits Λ)) (A B C : Op (Bits Λ)) :
    covariance ρ (A+B) C = covariance ρ A C + covariance ρ B C := by
  simp only [covariance,Matrix.add_mul,State.mean_add]
  ring

lemma cov_one (ρ : State (Bits Λ)) (B : Op (Bits Λ)) : covariance ρ 1 B = 0 := by
  simp [covariance]

lemma cov_expand (ρ : State (Bits Λ)) (A B C D : Op (Bits Λ)) :
    covariance ρ (A+B) (C+D) = covariance ρ A C + covariance ρ A D +
      covariance ρ B C + covariance ρ B D := by
  simp only [covariance,Matrix.add_mul,Matrix.mul_add,State.mean_add]
  ring

lemma real_covar (ρ : State (Bits Λ)) (r t : ℝ) (A B : Op (Bits Λ)) :
    (covariance ρ ((r:ℂ) • A) ((t:ℂ) • B)).re = r*t*(covariance ρ A B).re := by
  rw [cov_smul,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.ofReal_re]

lemma Branch.signed (p : Branch s ρ) (f : Facing s i A) (g : Facing s j B) :
    s i.val*s j.val*(covariance ρ (J i + A) (J j + B)).re ≤ 0 := by
  obtain ⟨u,r,a,e⟩ := f
  obtain ⟨v,t,b,k⟩ := g
  rw [← real_covar,← e,← k,real_covar]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos a b).le (p.negative i j u v)

end Magnets.Lee
