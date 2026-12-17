import Magnets.Signal.Tangent

/-! # A one-site observable has uniformly positive KMS mass -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (D : Energy ι) (A : Op ι)

lemma weight_nonneg (k : ι × ι) :
    0 ≤ (D.gibbs.mean (Aᴴ * D.piece k A)).re := by
  rw [State.mean_diag,Complex.re_sum]
  refine sum_nonneg fun i _ => ?_
  change 0 ≤ ((D.gibbs.p i : ℂ) * (D.Uᴴ * ((Aᴴ * D.piece k A) * D.U)) i i).re
  rw [← Matrix.mul_assoc]
  change 0 ≤ ((D.gibbs.p i : ℂ) * D.toBasis (Aᴴ * D.piece k A) i i).re
  rw [D.toBasis_mul,D.toBasis_star,Matrix.mul_apply,mul_sum,Complex.re_sum]
  refine sum_nonneg fun j _ => ?_
  rw [conjTranspose_apply,Complex.star_def,D.piece_coord]
  split
  · rw [Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
    exact mul_nonneg (D.gibbs.pos _) (sq_nonneg _)
  · simp

lemma form_piece (k : ι × ι) :
    D.form A (D.piece k A) = (exp (-(1/2) * D.freq k) : ℂ) *
      D.gibbs.mean (Aᴴ * D.piece k A) := by
  rw [← D.form_one,← D.form_smul,← Matrix.mul_smul,← D.power_piece,Energy.form,
    Energy.form,kms,kms,conjTranspose_one,one_mul,← D.power_root]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (D.power (-(1/2))) (Aᴴ * _)]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (D.power (- -(1/2))),D.power_mul,neg_add_cancel,D.power_zero,one_mul]

lemma mass_tangent (a : ℝ) :
    exp (-a*(1/2)) * ((1+a*(1/2)) * (D.gibbs.mean (Aᴴ * A)).re -
      1/2 * (D.gibbs.mean (Aᴴ * (D.mat*A-A*D.mat))).re) ≤ (D.form A A).re := by
  have p : D.mat*A - A*D.mat = ∑ k, (D.freq k:ℂ) • D.piece k A := by
    simp_rw [← D.bracket_piece, sum_sub_distrib, ← Matrix.mul_sum, ← Matrix.sum_mul, D.pieces]
  have m := congrArg (fun X => D.gibbs.meanMap (Aᴴ * X)) (D.pieces A)
  dsimp only at m
  rw [Matrix.mul_sum,map_sum] at m
  have b := congrArg (D.observe A) (D.pieces A)
  rw [map_sum] at b
  simp only [State.meanMap_apply] at m
  simp only [Energy.observe_apply] at b
  rw [← m,p,Matrix.mul_sum,← State.meanMap_apply,map_sum,← b,Complex.re_sum,
    Complex.re_sum,Complex.re_sum,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [form_piece,Matrix.mul_smul,State.meanMap_apply,State.mean_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  have q := mul_le_mul_of_nonneg_right (tangent a (D.freq k) (1/2)) (weight_nonneg D A k)
  rw [show -(1/2)*D.freq k = -D.freq k*(1/2) by ring]
  exact le_trans (le_of_eq (by ring)) q

lemma unitary_mass (u : A ∈ unitary (Op ι)) (h : ‖D.mat*A - A*D.mat‖ ≤ 2*J) :
    exp (-J) ≤ (D.form A A).re := by
  have m : Aᴴ * A = 1 := u.1
  have w := (Complex.re_le_norm _).trans (D.gibbs.mean_bound (Aᴴ * (D.mat*A - A*D.mat)))
  rw [CStarRing.norm_mem_unitary_mul _ (show Aᴴ ∈ unitary (Op ι) from Unitary.star_mem u)] at w
  apply le_trans _ (mass_tangent D A (2*J))
  rw [m,State.mean_one,Complex.one_re,show -(2*J)*(1/2) = -J by ring]
  exact le_mul_of_one_le_right (exp_nonneg _) (by linarith)

end Magnets
