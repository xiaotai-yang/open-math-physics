import Gibbs.Quantum.Additivity

/-! # An upper bound on the entropy of a filtered state -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a p q : ℝ}


lemma overlap_trace (ρ σ : State μ) (f g : ℝ → ℝ) :
    (trace (ρ.eval f * σ.eval g)).re =
      ∑ i, ∑ j, (f (ρ.p i) * g (σ.p j)) * ‖ρ.overlap σ i j‖ ^ 2 := by
  rw [ρ.trace_mixed σ,ρ.eval_overlap,trace_pair,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  have e : σ.overlap ρ j i = conj (ρ.overlap σ i j) := by
    rw [← Complex.star_def,←conjTranspose_apply]
    simp only [State.overlap,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [State.mixed,σ.eval_overlap,diagonal_mul,diagonal_mul,e,mul_mul_mul_comm,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]
  norm_cast

lemma log_weight (h : 0 ≤ p) (k : 0 < q) (v : 0 < z) :
    p * (log p - log q) + p * log z ≤ z * (p^2 * q⁻¹) - p := by
  rcases h.eq_or_lt with e|t
  · simp [←e]
  have m := log_le_sub_one_of_pos (show 0 < p / q * z by positivity)
  rw [log_mul (by positivity) v.ne',log_div t.ne' k.ne',div_eq_mul_inv] at m
  linarith [mul_le_mul_of_nonneg_left m h]

lemma frame_mul (ρ : State μ) (f g : ℝ → ℝ) :
    ρ.eval f * ρ.eval g = ρ.eval (fun p => f p*g p) := by
  simp only [State.eval,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc ρ.Uᴴ,ρ.star_mul_U,Matrix.one_mul]
  rw [← Matrix.mul_assoc (diagonal _),diagonal_mul_diagonal]
  simp

lemma entropy_second (ρ σ : State μ) (k : σ.Faithful) (v : 0 < z)
    (m : z * (trace (ρ.mat * ρ.mat * σ.eval Inv.inv)).re ≤ 1) :
    ρ.entropy σ ≤ -log z := by
  rw [State.mat,frame_mul,overlap_trace] at m
  have h : ρ.entropy σ + log z ≤
      z * (∑ i, ∑ j, (ρ.p i * ρ.p i * (σ.p j)⁻¹) * ‖ρ.overlap σ i j‖^2) - 1 := by
    have y : (∑ i, ∑ j, ρ.p i * ‖ρ.overlap σ i j‖^2) = 1 :=
      (ρ.weighted_row σ ρ.p).trans ρ.sum
    rw [State.entropy_spectral,←y,←one_mul (log z)]
    conv_lhs => rw [← y]
    simp only [Finset.sum_mul,Finset.mul_sum,←sum_add_distrib,←sum_sub_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith only [mul_le_mul_of_nonneg_right (log_weight (ρ.pos i) (k j) v)
      (sq_nonneg ‖ρ.overlap σ i j‖)]
  linarith only [h.trans (sub_nonpos.mpr m)]

end Chiral
end Magnets
