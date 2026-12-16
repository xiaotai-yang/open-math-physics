import Gibbs.Locality.Shells

/-!
# Summing the shells

A quarter of the decay rate pays for the shift of the profile. Two more
quarters cover the diameter of a shell and the distance of its centre
from the tested site. The last quarter makes the series summable.
-/
noncomputable section
open Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {d : ℕ} {Λ I : Region d} {x : Λ} {C c a B : ℝ}
  {T : Generator (Bits Λ)} {A : Op (Bits Λ)} {h : I.Nonempty} {i : Site d}

lemma single_shell_weight (n : ℕ) (ha : 0 < a) (hc : 4*a = c) :
    exp (-c*n) * exp (a*n) ≤ exp (-a*n) := by
  rw [← exp_add, exp_le_exp, ← hc]
  linarith [mul_nonneg ha.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

lemma double_shell_weight (n : ℕ) (ha : 0 < a) (hc : 4*a = c) (p : Near n x.val i) :
    exp (-c*n) * exp (2*a*n) ≤ exp (-a*n) * decay a (singleton_nonempty i) x.val := by
  have e := radius_le (singleton_nonempty i) (mem_singleton_self i) p.symm
  rw [decay, ← exp_add, ← exp_add, exp_le_exp, ← hc]
  have m : (radius (singleton_nonempty i) x.val : ℝ) ≤ n := Nat.cast_le.mpr e
  linarith [mul_le_mul_of_nonneg_left m ha.le]

lemma one_shell_action (n : ℕ) (hC : 0 ≤ C) (ha : 0 < a) (hc : 4*a = c)
    (u : ActsOn (hood Λ {x.val} n) T) (b : ‖T‖ ≤ C * exp (-c*n))
    (hb : 0 ≤ B) (p : Localized a h B A) :
    ‖T A‖ ≤ vol d n * exp (-a*n) * (C * B * decay a h x.val) := by
  have hv := vol_pos d n
  have hd := decay_pos a h x.val
  apply (p.action ha.le hb u hood_sub (hood_ball Λ x.val n)).trans
  calc
    _ ≤ C * exp (-c*n) * vol d n * exp (a*n) * B * decay a h x.val := by gcongr
    _ = exp (-c*n) * exp (a*n) * (vol d n * C * B * decay a h x.val) := by ring
    _ ≤ exp (-a*n) * (vol d n * C * B * decay a h x.val) :=
      mul_le_mul_of_nonneg_right (single_shell_weight n ha hc) (by positivity)
    _ = _ := by ring

lemma one_shell_defect (n : ℕ) (hC : 0 ≤ C) (ha : 0 < a) (hc : 4*a = c)
    (u : ActsOn (hood Λ {x.val} n) T) (b : ‖T‖ ≤ C * exp (-c*n))
    (hb : 0 ≤ B) (p : Localized a h B A) (hi : i ∈ Λ) :
    ‖defect T T (osc Λ i) A‖ ≤ vol d n * exp (-a*n) *
      (4*C*B * decay a h i * decay a (singleton_nonempty i) x.val) := by
  have hv := vol_pos d n
  have hd := decay_pos a h i
  have hd' := decay_pos a (singleton_nonempty i) x.val
  by_cases hk : i ∈ hood Λ {x.val} n
  · have m := double_shell_weight (x := x) n ha hc (mem_ball.mp (hood_ball Λ x.val n hk))
    apply (p.defect ha.le hb u hood_sub (hood_ball Λ x.val n) hk).trans
    calc
      _ ≤ 4 * (C * exp (-c*n)) * vol d n * exp (2*a*n) * B * decay a h i := by gcongr
      _ = exp (-c*n) * exp (2*a*n) * (4 * C * vol d n * B * decay a h i) := by ring
      _ ≤ exp (-a*n) * decay a (singleton_nonempty i) x.val *
          (4 * C * vol d n * B * decay a h i) :=
        mul_le_mul_of_nonneg_right m (by positivity)
      _ = _ := by ring
  · rw [u.off hi hk, norm_zero]
    positivity

theorem linear_sum_shells (d : ℕ) (ha : 0 < a) (hc : 4*a = c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {C : ℝ}, 0 < C → ∀ {Λ I : Region d} {x : Λ} {T : Generator (Bits Λ)}, Shells C c x T →
      ∀ {A : Op (Bits Λ)} {h : I.Nonempty} {B : ℝ}, 0 ≤ B → Localized a h B A →
      ‖T A‖ ≤ (K*C) * B * decay a h x.val ∧
      ∀ i ∈ Λ, ‖defect T T (osc Λ i) A‖ ≤
        4*(K*C)*B * decay a h i * decay a (singleton_nonempty i) x.val := by
  obtain ⟨K,hK,s⟩ := vol_series d ha
  refine ⟨K,hK,?_⟩
  rintro C hC Λ I x T ⟨N,U,rfl,hU⟩ A h B hb p
  constructor
  · rw [ContinuousLinearMap.sum_apply]
    apply (norm_sum_le _ _).trans
    have hd := decay_pos a h x.val
    apply (sum_le_sum fun n _ => one_shell_action n hC.le ha hc (hU n).1 (hU n).2 hb p).trans
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right (s N)
      (show 0 ≤ C * B * decay a h x.val by positivity)).trans
    exact le_of_eq (by ring)
  · intro i hi
    rw [defect_sum]
    apply (norm_sum_le _ _).trans
    have hd := decay_pos a h i
    have he := decay_pos a (singleton_nonempty i) x.val
    apply (sum_le_sum fun n _ =>
      one_shell_defect n hC.le ha hc (hU n).1 (hU n).2 hb p hi).trans
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right (s N)
      (show 0 ≤ 4*C*B * decay a h i * decay a (singleton_nonempty i) x.val by positivity)).trans
    exact le_of_eq (by ring)

theorem sum_shells (d : ℕ) (hC : 0 < C) (ha : 0 < a) (hc : 4*a = c) :
    ∃ W : ℝ, 0 < W ∧ ∀ {Λ I : Region d} {x : Λ} {T : Generator (Bits Λ)}, Shells C c x T →
      ∀ {A : Op (Bits Λ)} {h : I.Nonempty} {B : ℝ}, 0 ≤ B → Localized a h B A →
      ‖T A‖ ≤ W * B * decay a h x.val ∧
      ∀ i ∈ Λ, ‖defect T T (osc Λ i) A‖ ≤
        4*W*B * decay a h i * decay a (singleton_nonempty i) x.val := by
  obtain ⟨K,hK,q⟩ := linear_sum_shells d ha hc
  exact ⟨K*C,by positivity,q hC⟩

end Gibbs

