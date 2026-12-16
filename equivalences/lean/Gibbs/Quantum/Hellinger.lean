import Gibbs.Quantum.Frames

/-!
# The square-root bound and entropy nonnegativity

The scalar estimate lifts by the change of basis between the two states.
The sharp inequality for tests is in Gibbs.Quantum.TestBound.
-/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

lemma scalar_hellinger {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    (√p - √q)^2 ≤ p * (log p - log q) - p + q := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simp [sq_sqrt hq.le]
  have sp := Real.sqrt_pos.2 h
  have sq := Real.sqrt_pos.2 hq
  have l := log_le_sub_one_of_pos (div_pos sq sp)
  rw [log_div sq.ne' sp.ne', log_sqrt hq.le, log_sqrt h.le] at l
  have u : p * (√q / √p) = √p * √q := by
    rw [← mul_div_assoc, div_eq_iff sp.ne']
    nlinarith [congrArg (fun x => x * √q) (Real.sq_sqrt h.le)]
  have k := mul_le_mul_of_nonneg_left l hp
  rw [mul_sub p (√q / √p), u] at k
  nlinarith [Real.sq_sqrt h.le, Real.sq_sqrt hq.le]

namespace State
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ σ : State ι)

lemma entropy_upper {L : ℝ} (h : ∀ j, -log (σ.p j) ≤ L) :
    ρ.entropy σ ≤ L := by
  rw [entropy_spectral]
  calc
    _ ≤ ∑ i, ∑ j, (ρ.p i * L) * ‖ρ.overlap σ i j‖ ^ 2 := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (ρ.pos i)
      linarith [log_nonpos (ρ.pos i) (ρ.prob_le_one i), h j]
    _ = L := by
      rw [ρ.weighted_row σ (fun i => ρ.p i * L), ← sum_mul, ρ.sum, one_mul]

def deficit (x : ι × ι) : ℝ :=
  |√(ρ.p x.1) - √(σ.p x.2)| * ‖ρ.overlap σ x.1 x.2‖

lemma deficit_control (hs : σ.Faithful) :
    ∑ x, ρ.deficit σ x ^ 2 ≤ ρ.entropy σ := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, (ρ.p i * (log (ρ.p i) - log (σ.p j)) - ρ.p i + σ.p j) *
        ‖ρ.overlap σ i j‖ ^ 2 := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      simp only [deficit, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (scalar_hellinger (ρ.pos i) (hs j)) (sq_nonneg _)
    _ = ρ.entropy σ := by
      simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
      rw [ρ.weighted_row σ ρ.p, ρ.weighted_col σ σ.p, ρ.sum, σ.sum,
        sub_add_cancel, entropy_spectral]

lemma entropy_nonneg (hs : σ.Faithful) : 0 ≤ ρ.entropy σ :=
  (sum_nonneg fun _ _ => sq_nonneg _).trans (ρ.deficit_control σ hs)

end State
end Gibbs
