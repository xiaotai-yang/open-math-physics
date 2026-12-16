import Gibbs.Small.Bracket

/-!
# From the derivative to one-site averaging
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Weak
variable {d : ℕ} {Λ X Y : Region d} {D V : Interaction d}
variable {A B H : Op (Bits Λ)} {M t : ℝ}

theorem Limit.move (l : Limit (-total Λ D) M) (w : Light Λ D)
    (u : X ⊆ Λ) (v : Y ⊆ Λ) (a : Supported X A) (b : Supported Y B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖slide (-total Λ D) A B t - test (-total Λ D) (A*B)‖ ≤
      2 * allowance * M * fee X * ‖A‖ * weight Y t * ‖B‖ := by
  have hn := l.1
  have hX := fee_pos X
  have hY := fee_pos Y
  have hp := allowance_pos
  let C := 2 * allowance * M * fee X * ‖A‖ * fee Y * ‖B‖
  have p : 0 ≤ C := by unfold C; positivity
  have k := norm_change ht.1 (slide_deriv (-total Λ D) A B) (exp_barrier C Y.card)
    (by
      intro s hs
      apply (l.bracket w u v a b ⟨hs.1,hs.2.trans ht.2⟩).trans
      exact le_of_eq (by unfold C weight; ring))
  rw [slide_zero, mul_zero, Real.exp_zero, mul_one] at k
  exact k.trans ((sub_le_self _ p).trans (le_of_eq (by unfold C weight; ring)))

theorem Limit.reflect (l : Limit (-total Λ D) M) (w : Light Λ D)
    (u : X ⊆ Λ) (a : Supported X A) (x : Λ) (hx : x.val ∈ X) (j : Axis) :
    ‖test (-total Λ D) (onsite Λ (x,j) * A * onsite Λ (x,j)) - test (-total Λ D) A‖ ≤
      M * fee X * ‖A‖ / 16 := by
  have h := l.move w u (singleton_subset_iff.mpr x.property)
    (a.mul (Supported.onsite x hx j))
    (Supported.onsite x (mem_singleton_self x.val) j) (Set.right_mem_Icc.mpr zero_le_one)
  rw [slide_one, ← mul_assoc, mul_assoc A, onsite_square, mul_one, onsite_norm, mul_one,
    weight, show fee {x.val} = 4 by simp [fee], card_singleton, Nat.cast_one, one_mul] at h
  have e := norm_mul_le A (onsite Λ (x,j))
  rw [onsite_norm, mul_one] at e
  apply h.trans
  have hn := l.1
  have px := fee_pos X
  have pp := allowance_pos
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e
    (by positivity : 0 ≤ 2 * allowance * M * fee X)) (by positivity : 0 ≤ 4 * Real.exp 1)).trans
  exact le_of_eq (by unfold allowance; field_simp; ring)

lemma test_pinch {ι : Type*} [Fintype ι] [DecidableEq ι] (H A U : Op ι) :
    ‖test H (pinch U A) - test H A‖ = ‖test H (U*A*U) - test H A‖ / 2 := by
  have e : test H (pinch U A) - test H A = (2:ℂ)⁻¹ * (test H (U*A*U) - test H A) := by
    simp only [test, pinch_apply, smul_mul_assoc, Matrix.add_mul, trace_smul, trace_add,
      smul_eq_mul]
    ring
  rw [e, norm_mul, norm_inv, Complex.norm_ofNat, div_eq_mul_inv, mul_comm]

theorem Limit.average (l : Limit (-total Λ D) M) (w : Light Λ D)
    (u : X ⊆ Λ) (a : Supported X A) (x : Λ) (hx : x.val ∈ X) :
    ‖test (-total Λ D) (twirl x A) - test (-total Λ D) A‖ ≤ M * fee X * ‖A‖ / 16 := by
  let B := pinch (onsite Λ (x,0)) A
  have h := l.reflect w u a x hx 0
  have k := l.reflect w u ((Supported.onsite x hx 0).pinch a) x hx 2
  have e := mul_le_mul_of_nonneg_left (pinch_norm (onsite_norm Λ (x,0)) A)
    (mul_nonneg l.1 (fee_pos X).le)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (test (-total Λ D) B) _).trans
  rw [twirl, ContinuousLinearMap.comp_apply, test_pinch]
  unfold B
  rw [test_pinch]
  linarith

end Gibbs.Weak
