import Gibbs.Geometry.Distance

/-!
# Replacing cubic support growth by linear support growth

If the support is exponentially large in the separation, use the trivial
estimate. Otherwise two extra factors of the volume fit in the exponential.
-/
noncomputable section
open Real
namespace Gibbs

lemma reduce_cubic {a C n r p u : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p)
    (z : u ≤ 2*p) (h : u ≤ C*n^3*exp (-(3*a)*r)*p) :
    u ≤ max 2 C * n * exp (-a*r) * p := by
  rcases le_total (exp (a*r)) n with l|l
  · refine z.trans (mul_le_mul_of_nonneg_right ?_ hp)
    calc
      2 = 2*exp (a*r)*exp (-a*r) := by
        rw [mul_assoc,← exp_add,neg_mul,add_neg_cancel,exp_zero,mul_one]
      _ ≤ _ := by gcongr;exact le_max_left _ _
  · refine h.trans (mul_le_mul_of_nonneg_right ?_ hp)
    have e : exp (a*r)^2 * exp (-(3*a)*r) = exp (-a*r) := by
      rw [sq,← exp_add,← exp_add];congr 1;ring
    calc
      _ = C*n * (n^2*exp (-(3*a)*r)) := by ring
      _ ≤ max 2 C * n * (exp (a*r)^2*exp (-(3*a)*r)) := by gcongr;exact le_max_right _ _
      _ = _ := by rw [e]

theorem reduce_buffer (d R : ℕ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ M a : ℝ, 0 < M ∧ 0 < a ∧ ∀ (n N p u : ℝ) (r : ℕ),
      1 ≤ n → 0 ≤ N → N ≤ n * vol d r → 0 ≤ p → u ≤ 2*p →
      (∀ s : ℕ, s+2*R ≤ r → u ≤ C*N^3 * exp (-c*s) * p) →
      u ≤ M * n * exp (-a*r) * p := by
  obtain ⟨K,hK,k⟩ := poly_exp (d*3) (show (0:ℝ) ≤ 2 by norm_num) hc
  let M := max 2 (C * exp (c*(2*R)) * K)
  let a := c/6
  have hM : 2 ≤ M := le_max_left _ _
  have ha : 0 < a := by unfold a;positivity
  refine ⟨M * exp (a*(2*R)),a,by unfold M;positivity,ha,?_⟩
  intro n N p u r hn hN b hp z h
  have n0 := zero_le_one.trans hn
  rcases le_or_gt (2*R) r with g|g
  · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le g
    have e : exp (-c*s) = exp (c*(2*R)) * exp (-c*r) := by
      rw [← exp_add,hs,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      congr 1;ring
    have u' : u ≤ C * exp (c*(2*R)) * K * n^3 * exp (-(3*a)*r) * p := by
      refine (h s (by omega)).trans (mul_le_mul_of_nonneg_right ?_ hp)
      rw [e]
      calc
        _ ≤ C*(n*vol d r)^3*(exp (c*(2*R))*exp (-c*r)) := by gcongr
        _ = (C*exp (c*(2*R))*n^3)*(vol d r^3*exp (-c*r)) := by ring
        _ ≤ (C*exp (c*(2*R))*n^3)*(K*exp (-(c/2)*r)) := by
          have w := k r (by positivity)
          rw [pow_mul] at w
          exact mul_le_mul_of_nonneg_left w (by positivity)
        _ = _ := by unfold a;ring_nf
    refine (reduce_cubic n0 hp z u').trans ?_
    have hx : M ≤ M * exp (a*(2*R)) := le_mul_of_one_le_right
      (le_trans zero_le_two hM) (one_le_exp (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx n0) (exp_nonneg _)) hp
  · have g' : (r:ℝ) ≤ 2*R := by exact_mod_cast g.le
    have m : 1 ≤ exp (a*(2*R)) * exp (-a*r) := by
      rw [← exp_add];exact one_le_exp (by linarith [mul_le_mul_of_nonneg_left g' ha.le])
    refine z.trans (mul_le_mul_of_nonneg_right ?_ hp)
    calc
      2 ≤ M * (exp (a*(2*R)) * exp (-a*r)) :=
        hM.trans (le_mul_of_one_le_right (zero_le_two.trans hM) m)
      _ = M * exp (a*(2*R)) * 1 * exp (-a*r) := by ring
      _ ≤ _ := by have := zero_le_two.trans hM; gcongr

end Gibbs
