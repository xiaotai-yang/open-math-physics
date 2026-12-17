import Magnets.Branch.Split

/-! # Select a direction that preserves one conditional mean -/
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

lemma Compass.perp_exists (a b : ℝ) : ∃ p : Compass, p.u*a+p.v*b = 0 := by
  by_cases h : 0 < a^2+b^2
  · let v := √(a^2+b^2)
    have l : 0 < v := sqrt_pos.mpr h
    have e : (b/v)^2 + (-a/v)^2 = 1 := by
      rw [div_pow,div_pow,← add_div,neg_sq,add_comm]
      unfold v
      rw [sq_sqrt h.le,div_self h.ne']
    refine ⟨⟨b/v,-a/v,e⟩,?_⟩
    change b/v*a + -a/v*b = 0
    ring
  exact ⟨vertical,by simp [vertical,show b=0 by nlinarith [sq_nonneg a]]⟩

lemma real_mean (ρ : State (Bits Λ)) (a : A.IsHermitian) :
    ((ρ.mean A).re:ℂ) = ρ.mean A := prob_cast ρ a

lemma cov_real (ρ : State (Bits Λ)) (a : A.IsHermitian) (b : B.IsHermitian)
    (q : Commute A B) : ((covariance ρ A B).re:ℂ) = covariance ρ A B := by
  have e : (A*B).IsHermitian := by rw [IsHermitian,conjTranspose_mul,a.eq,b.eq,q.eq]
  rw [covariance,Complex.sub_re,Complex.mul_re,Complex.ofReal_sub,real_mean ρ e,
    show (ρ.mean A).im=0 from Complex.conj_eq_iff_im.mp
      (Complex.conj_eq_iff_re.mpr (real_mean ρ a)),zero_mul,sub_zero,Complex.ofReal_mul,
    real_mean ρ a,real_mean ρ b]

lemma Compass.cov (p : Compass) (i : Λ) (ρ : State (Bits Λ)) (A : Op (Bits Λ)) :
    covariance ρ (p.test i) A = (1/2:ℂ) *
      ((p.u:ℂ)*covariance ρ (σX i) A + (p.v:ℂ)*covariance ρ (σZ i) A) := by
  simp only [test,axis,cov_scale,cov_add,cov_one,zero_add]

lemma vertical_cov (i : Λ) (ρ : State (Bits Λ)) (A : Op (Bits Λ)) :
    ‖covariance ρ (Compass.vertical.test i) A‖ = ‖covariance ρ (σZ i) A‖ / 2 := by
  rw [Compass.cov]
  simp [Compass.vertical]
  ring

lemma flipped_cov (p : Compass) (i : Λ) (ρ : State (Bits Λ)) (A : Op (Bits Λ)) :
    covariance ρ (p.flip.test i) A = -covariance ρ (p.test i) A := by
  rw [p.opposite,sub_eq_add_neg,cov_add,cov_neg,cov_one,zero_add]

theorem preserve (ρ : State (Bits Λ)) (a : Supported S A) (e : A.IsHermitian)
    (u : i.val ∉ S) : ∃ p : Compass, covariance ρ (p.test i) A = 0 := by
  obtain ⟨p,w⟩ := Compass.perp_exists (covariance ρ (σX i) A).re (covariance ρ (σZ i) A).re
  have f := congrArg Complex.ofReal w
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,
    cov_real ρ (show (σX i).IsHermitian from herm_x i) e (center a u).1.symm,
    cov_real ρ (show (σZ i).IsHermitian from herm_z i) e (center a u).2.symm,
    Complex.ofReal_zero] at f
  exact ⟨p,by rw [Compass.cov,f,mul_zero]⟩

end Magnets.Lee
