import Gibbs.Recovery.Source

/-! # A speed independent of the ends and their couplings -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Recovery
variable {d R : ℕ} {Λ I Q X : Region d} {J : ℝ} {H : Interaction d}
  {S : Finset (Region d)}
namespace Expansion
variable (p : Expansion Λ H S R)

def factor (R : ℕ) := exp ((R+R : ℕ) : ℝ)

def velocity (d R : ℕ) (J : ℝ) :=
  4 * (factor R + piecesPerTerm d R * J * vol d R * factor R)

lemma factor_pos (R : ℕ) : 0 < factor R := exp_pos _

lemma velocity_pos (d R : ℕ) (j : 0 ≤ J) : 0 < velocity d R J :=
  mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (factor_pos _)
    (mul_nonneg (mul_nonneg (mul_nonneg (pieces_pos _ _).le j) (vol_pos _ _).le)
      (factor_pos _).le))

variable (h : I.Nonempty) {i : Label S} {U : Finset (Label S)}

lemma source_sum (m : ∀ j ∈ U, ¬Disjoint (backing i) (backing j)) :
    (∑ j ∈ U, toll H j * (if j ∈ source I S then (1:ℝ) else 0)) ≤
      factor R * p.weight h i := by
  let V := U.filter fun j => j ∈ source I S
  have a (j : Label S) (hj : j ∈ V) :
      toll H j ≤ factor R * (toll H j * fall (p.anchor j) (p.anchor i)) := by
    have b := fall_ratio (p.anchor j) (p.overlap (m j (mem_filter.mp hj).1))
    have c : fall (p.anchor j) (p.anchor j) = 1 :=
      decay_self _ _ (mem_singleton_self _)
    rw [c] at b
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (norm_nonneg _) b
  have q : (∑ j ∈ V, toll H j * fall (p.anchor j) (p.anchor i)) ≤ p.weight h i := by
    apply le_trans _ (p.weight_a h i)
    apply le_trans _ (le_add_of_nonneg_left (fall_pos _ _).le)
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.mp hj).2)
      (fun _ _ _ => mul_nonneg (norm_nonneg _) (fall_pos _ _).le)
  rw [show (∑ j ∈ U, toll H j * (if j ∈ source I S then (1:ℝ) else 0)) =
      ∑ j ∈ V, toll H j by simp [V,sum_filter]]
  apply (sum_le_sum a).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left q (factor_pos _).le

lemma neighbor_sum (j : 0 ≤ J) (b : Incident Λ H J)
    (m : ∀ l ∈ U, ¬Disjoint (backing i) (backing l)) :
    (∑ l ∈ U, toll H l * p.profile h (p.anchor l)) ≤
      piecesPerTerm d R * J * vol d R * factor R * p.weight h i := by
  have k : ((backing i).card : ℝ) ≤ vol d R := by
    rw [← vol_cast]
    exact Nat.cast_le.mpr (small_card (p.size i) (p.nonempty i))
  have q := p.budget b (p.contained i) U
    (fun l hl => (not_congr disjoint_comm).mpr (m l hl))
  have t : (∑ l ∈ U, toll H l) ≤ piecesPerTerm d R * J * vol d R :=
    q.trans (mul_le_mul_of_nonneg_left k (mul_nonneg (pieces_pos _ _).le j))
  rw [mul_assoc _ (factor R)]
  apply le_trans _ (mul_le_mul_of_nonneg_right t
    (mul_nonneg (factor_pos R).le (p.weight_pos h i).le))
  rw [Finset.sum_mul]
  refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (p.ratio h (p.overlap (m l hl))).trans
    (mul_le_mul_of_nonneg_left (p.weight_a h i) (factor_pos _).le)

lemma weighted_neighbors (j : 0 ≤ J) (b : Incident Λ H J)
    (m : ∀ l ∈ U, ¬Disjoint (backing i) (backing l)) :
    4 * (∑ l ∈ U, toll H l * p.weight h l) ≤ velocity d R J * p.weight h i := by
  unfold velocity
  simp only [weight,mul_add,Finset.sum_add_distrib]
  have t := p.source_sum h m
  have k := p.neighbor_sum h j b m
  unfold weight at t k
  linarith

end Expansion
end Gibbs.Recovery
