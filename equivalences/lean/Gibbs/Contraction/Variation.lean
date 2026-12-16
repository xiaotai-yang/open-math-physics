import Gibbs.Contraction.Loss

/-! # A single bounded variation of a nearly optimal estimator -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ : State μ} {X B : Op μ} {ε : ℝ}

lemma loss_change (ρ : State μ) (x : X.IsHermitian) (b : B.IsHermitian) (r : ℝ) :
    loss ρ (X-(r:ℂ) • B) = loss ρ X - 2*r*(ρ.mean (X*B)).re + r^2 * loss ρ B := by
  have k : ρ.mean (B*X) = star (ρ.mean (X*B)) := by
    rw [← State.mean_star,conjTranspose_mul,x.eq,b.eq]
  simp only [loss,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    State.mean_diff,State.mean_smul,k,Complex.star_def,Complex.sub_re,
    Complex.re_ofReal_mul,Complex.conj_re]
  ring

lemma variation (x : X.IsHermitian) (b : B.IsHermitian) (nx : ‖X‖ ≤ 2) (nb : ‖B‖ ≤ 1)
    (h : ∀ r : ℝ, |r| ≤ 1 → loss ρ X ≤ loss ρ (X-(r:ℂ) • B) + 9*ε) :
    |(ρ.mean (X*B)).re| ≤ 4 * Real.sqrt ε := by
  let z := (ρ.mean (X*B)).re
  have q : |z| ≤ 2 := (Complex.abs_re_le_norm _).trans
    ((ρ.mean_bound _).trans ((norm_mul_le _ _).trans
      ((mul_le_mul nx nb (norm_nonneg _) (by norm_num)).trans (by norm_num))))
  have m : |z/2| ≤ 1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have t := h (z/2) m
  rw [loss_change ρ x b] at t
  have k : z^2 ≤ 12*ε := by
    change loss ρ X ≤ loss ρ X - 2*(z/2)*z + (z/2)^2 * loss ρ B + _ at t
    linarith [mul_le_mul_of_nonneg_left (loss_bound ρ nb) (sq_nonneg (z/2))]
  have p : 0 ≤ ε := by linarith [sq_nonneg z]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt p]
  change z^2 ≤ _
  linarith

lemma commute_real (ρ : State μ) (x : X.IsHermitian) (b : B.IsHermitian)
    (m : Commute X B) : ‖ρ.mean (X*B)‖ = |(ρ.mean (X*B)).re| := by
  have k : star (ρ.mean (X*B)) = ρ.mean (X*B) := by
    rw [← State.mean_star,conjTranspose_mul,x.eq,b.eq,m.eq]
  have t : (ρ.mean (X*B)).im = 0 := Complex.conj_eq_iff_im.mp k
  exact (congrArg norm (show ρ.mean (X*B) = (↑(ρ.mean (X*B)).re:ℂ)
    from Complex.ext rfl t)).trans (Complex.norm_real _)

end Contraction
end Gibbs
