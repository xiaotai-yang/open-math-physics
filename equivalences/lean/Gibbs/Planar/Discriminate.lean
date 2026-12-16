import Gibbs.Planar.Witness
import Gibbs.Quantum.Dual

/-! # Distinguishing two states by a contraction -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Planar

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : State ι} {A X : Op ι} {δ : ℝ}

lemma variance_bound (σ : State ι) (hA : ‖A‖ ≤ 1) :
    (σ.mean ((1-A)*(1-A)ᴴ)).re ≤ 2-2*(σ.mean A).re := by
  have q : (σ.mean (A*Aᴴ)).re ≤ 1 :=
    (Complex.re_le_norm _).trans ((σ.mean_bound _).trans
      ((norm_mul_le _ _).trans (mul_le_one₀ hA (norm_nonneg _) (by rwa [l2_opNorm_conjTranspose]))))
  simp only [conjTranspose_sub,conjTranspose_one,Matrix.mul_sub,Matrix.sub_mul,
    one_mul,mul_one,State.mean_diff,State.mean_one,State.mean_star,Complex.sub_re,
    Complex.one_re,Complex.star_def,Complex.conj_re]
  linarith

lemma obstruction [Nonempty ι] (h : ρ.Covered σ) (p : 0 < δ) (hA : ‖A‖ ≤ 1)
    (a : (ρ.mean A).re ≤ 0) (b : 1-2*δ ≤ (σ.mean A).re) :
    -log δ ≤ 4*(ρ.entropy σ + 1) := by
  apply rare_test (X:=1-A) h p
  · rw [State.mean_diff,State.mean_one,Complex.sub_re,Complex.one_re]
    linarith
  · have n : ‖1-A‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    apply (Complex.re_le_norm _).trans ((ρ.mean_bound _).trans ((norm_mul_le _ _).trans ?_))
    rw [l2_opNorm_conjTranspose]
    nlinarith [norm_nonneg (1-A)]
  · linarith [variance_bound σ hA]

end Gibbs.Planar
