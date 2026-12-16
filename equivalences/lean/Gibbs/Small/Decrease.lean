import Gibbs.Small.Move
import Gibbs.Tables.Spatial

/-!
# A volume-independent bound from a finite-volume estimate

Once one site is averaged, the cost drops by four. Together with the cost
of sliding, this improves any trial constant M to |Z| + M/2.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Weak
variable {d : ℕ} {Λ X Y : Region d} {D V : Interaction d}
variable {A B H : Op (Bits Λ)} {M t : ℝ}

lemma Limit.exists_bound (H : Op (Bits Λ)) : ∃ M, Limit H M := by
  obtain ⟨C,hC,f⟩ := slide_finite H
  refine ⟨C,hC, fun X Y _ _ A B _ _ t ht => ?_⟩
  apply (f A B t ht).trans
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have e := le_mul_of_one_le_right hC (fee_ge X)
  have p : 1 ≤ weight Y t := one_le_mul_of_one_le_of_one_le (fee_ge Y)
    (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) ht.1))
  exact (mul_le_mul_of_nonneg_right e (norm_nonneg A)).trans
    (le_mul_of_one_le_right (mul_nonneg (hC.trans e) (norm_nonneg A)) p)

lemma Limit.at_zero (l : Limit H M) (u : X ⊆ Λ) (a : Supported X A) :
    ‖test H A‖ ≤ M * fee X * ‖A‖ := by
  have h := l.2 X ∅ u (empty_subset _) A 1 a (Supported.one _)
    0 (Set.left_mem_Icc.mpr zero_le_one)
  simpa only [slide_zero, mul_one, norm_one, weight, fee, card_empty,
    pow_zero, mul_zero, Real.exp_zero] using h

lemma Limit.remove (l : Limit (-total Λ D) M) (w : Light Λ D)
    (u : X ⊆ Λ) (a : Supported X A) :
    ‖test (-total Λ D) A‖ ≤ (‖partition (total Λ D)‖ + M / 3) * fee X * ‖A‖ := by
  have hn := l.1
  have hp := fee_pos X
  rcases eq_empty_or_nonempty X with e|⟨i,hi⟩
  · subst X
    obtain ⟨z,rfl⟩ := a.scalar
    simp only [test, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul, norm_mul, norm_smul,
      norm_one, fee, card_empty, pow_zero, mul_one, partition]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg z)
  · let x : Λ := ⟨i,u hi⟩
    have k := l.at_zero ((erase_subset i X).trans u) (a.twirl x)
    have q := k.trans (mul_le_mul_of_nonneg_left (twirl_norm x A)
      (mul_nonneg hn (fee_pos (X.erase i)).le))
    apply (norm_le_norm_sub_add _ (test (-total Λ D) (twirl x A))).trans
    rw [norm_sub_rev]
    apply (add_le_add (l.average w u a x hi) q).trans
    have h₀ : M * fee (X.erase i) * ‖A‖ = M * fee X * ‖A‖ / 4 := by
      rw [fee_erase hi]
      ring
    rw [h₀]
    linarith [show 0 ≤ M * fee X * ‖A‖ by positivity,
      show 0 ≤ ‖partition (total Λ D)‖ * fee X * ‖A‖ by positivity]


lemma Limit.improve (l : Limit (-total Λ D) M) (w : Light Λ D) :
    Limit (-total Λ D) (‖partition (total Λ D)‖ + M / 2) := by
  have hn := l.1
  refine ⟨by positivity, fun X Y u v A B a b t ht => ?_⟩
  have hx := fee_pos X
  have hy := weight_pos Y t
  let z := ‖partition (total Λ D)‖
  have hz : 0 ≤ z := norm_nonneg _
  have f : fee (X ∪ Y) ≤ fee X * weight Y t := by
    apply (fee_union X Y).trans
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (fee_pos Y).le
      (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) ht.1))) hx.le
  have g := (l.remove w (union_subset u v) (a.product b)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left f (by positivity)) (norm_mul_le A B)
      (norm_nonneg _) (by positivity))
  apply (norm_le_norm_sub_add _ (test (-total Λ D) (A*B))).trans
  apply (add_le_add (l.move w u v a b ht) g).trans
  have h : 2 * allowance ≤ 1 / 6 := by
    unfold allowance
    rw [inv_eq_one_div, ← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by linarith [Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)])
  have p := mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ M * fee X * ‖A‖ * weight Y t * ‖B‖)
  linarith

end Gibbs.Weak
