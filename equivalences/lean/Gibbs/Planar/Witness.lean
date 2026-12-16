import Gibbs.Planar.Barrier

/-! # A rare test event forces large relative entropy -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Planar

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : State ι} {A X : Op ι} {δ : ℝ}

lemma scaled_trial (ρ σ : State ι) (X : Op ι) (t u : ℝ) :
    ρ.trial σ t ((u:ℂ) • X) = 2*u*(ρ.mean X).re -
      u^2 * (t*(ρ.mean (Xᴴ*X)).re + (1-t)*(σ.mean (X*Xᴴ)).re) := by
  simp only [State.trial,conjTranspose_smul, Matrix.smul_mul,Matrix.mul_smul,
    State.mean_smul,Complex.star_def,Complex.conj_ofReal,Complex.re_ofReal_mul]
  ring

lemma rare_test (h : ρ.Covered σ) (p : 0 < δ) (a : 1 ≤ (ρ.mean X).re)
    (b : (ρ.mean (Xᴴ*X)).re ≤ 4) (c : (σ.mean (X*Xᴴ)).re ≤ 4*δ) :
    -log δ ≤ 4*(ρ.entropy σ + 1) := by
  have lo : (log (1+δ) - log δ)/4 - 1 ≤ ρ.entropy σ := by
    apply (barrier p).compare (ρ.profile σ h)
    intro t ht
    let u : ℝ := 1/(4*(t+δ))
    have v : 0 < u := by have := ht.1; unfold u; positivity
    have m : 1 ≤ ρ.flux σ t := by
      apply le_trans _ (ρ.trial_le σ ht 1)
      simp [State.trial]
      linarith
    have d : t*(ρ.mean (Xᴴ*X)).re + (1-t)*(σ.mean (X*Xᴴ)).re ≤ 4*(t+δ) := by
      linarith [mul_le_mul_of_nonneg_left b ht.1.le,
        mul_le_mul_of_nonneg_left c (sub_nonneg.mpr ht.2.le),mul_nonneg ht.1.le p.le]
    have n : u ≤ ρ.flux σ t := by
      apply le_trans _ (ρ.trial_le σ ht ((u:ℂ) • X))
      rw [scaled_trial]
      have e : u^2 * (4*(t+δ)) = u := by
        have y := add_pos ht.1 p
        unfold u
        field_simp
      linarith [mul_le_mul_of_nonneg_left d (sq_nonneg u),
        mul_le_mul_of_nonneg_left a v.le]
    change t+(1-t)*u ≤ _
    linarith [mul_le_mul_of_nonneg_left m ht.1.le,
      mul_le_mul_of_nonneg_left n (sub_nonneg.mpr ht.2.le)]
  linarith [log_nonneg (by linarith : 1 ≤ 1+δ)]

end Gibbs.Planar
