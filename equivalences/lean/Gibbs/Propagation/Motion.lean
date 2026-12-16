import Gibbs.Propagation.Agreement

/-!
# Motion of the exterior state

Near seeds are compared with seeds fixing the exterior Gibbs state. Far
seeds are small on localized tests. Both bounds leave the same summable
profile, so no separate bound on the number of retained seeds is needed.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {d R r : ℕ} {S T : Sample d} {J B : ℝ} {I : Region d}

lemma near_or_far {m r : ℕ} {a C W B u : ℝ} (ha : 0 < a)
    (hC : 0 ≤ C) (hW : 0 ≤ W) (hb : 0 ≤ B)
    (p : u ≤ W * B * exp (-a*m))
    (q : ∀ n : ℕ, m+n ≤ r → u ≤ C * exp (-(4*a)*n) * B) :
    u ≤ (C + W) * B * exp (-(a/4)*r) * exp (-(a/2)*m) := by
  rw [mul_assoc ((C + W) * B), ← exp_add]
  by_cases k : 2*m ≤ r
  · have l : m ≤ r := by omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
    apply (q n le_rfl).trans
    rw [mul_right_comm C]
    apply mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hW) hb) _
      (exp_nonneg _) (by positivity)
    have e : (m:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
    rw [exp_le_exp, Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_left e ha.le, mul_nonneg ha.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · apply p.trans
    apply mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hb) _
      (exp_nonneg _) (by positivity)
    have e : (r:ℝ) ≤ 2*m := by exact_mod_cast le_of_not_ge k
    rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left e ha.le]

namespace Window

variable (w : Window S T I r)
include w

lemma seed_change (k : Kinetics d R J) (hr : RangeOn S.sites S.D R)
    (hj : Incident S.sites S.D J) (h : I.Nonempty)
    (E : Exterior S.sites (hood S.sites I r)) {A : Op T.Space} (b : ‖A‖ ≤ B)
    (p : Localized k.a h B A) (x : T.sites) (e : Axis) :
    ‖w.functional E (T.atSeed x e A)‖ ≤
      (k.C + k.W) * B * exp (-(k.a/4)*r) * decay (k.a/2) h x.val := by
  have hb := (norm_nonneg A).trans b
  apply near_or_far k.a_pos k.C_pos.le k.W_pos.le hb
  · exact (w.functional_bound E _).trans
      (k.action T (w.range hr) (w.incident hj) hb p x e)
  · intro n hn
    exact (w.near_seed k hr hj h E x e hn A).trans
      (mul_le_mul_of_nonneg_left b (mul_nonneg k.C_pos.le (exp_nonneg _)))

lemma generator_change (k : Kinetics d R J) (hr : RangeOn S.sites S.D R)
    (hj : Incident S.sites S.D J) (h : I.Nonempty)
    (E : Exterior S.sites (hood S.sites I r)) {A : Op T.Space} (b : ‖A‖ ≤ B)
    (p : Localized k.a h B A) {K : ℝ}
    (q : ∑ x ∈ T.sites, decay (k.a/2) h x ≤ K * I.card) :
    ‖w.functional E (T.sampler A)‖ ≤
      3 * (k.C + k.W) * K * I.card * exp (-(k.a/4)*r) * B := by
  rw [T.sampler_sum]
  simp only [ContinuousLinearMap.sum_apply, map_sum]
  let f := fun y => (k.C + k.W) * B * exp (-(k.a/4)*r) * decay (k.a/2) h y
  apply (sum_by_site _ f (w.seed_change k hr hj h E b p)).trans
  unfold f
  rw [← mul_sum]
  have h₁ := k.W_pos
  have h₂ := k.C_pos
  have h₃ := (norm_nonneg A).trans b
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q
    (show 0 ≤ (k.C + k.W)*B*exp (-(k.a/4)*r) by positivity))
    (show (0:ℝ) ≤ 3 by norm_num)).trans
  exact le_of_eq (by ring)

lemma orbit_bound (k : Kinetics d R J) (O : Op (Bits I)) {t : ℝ} (ht : 0 ≤ t) :
    ‖w.orbit t O‖ ≤ 8 * ‖O‖ * exp (4*k.M*t) := by
  have e := CKG.flow_bound T.energy (onsite T.sites) ht (localOp w.test_sub O)
  apply e.trans
  apply (mul_le_mul_of_nonneg_left (localOp_norm _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  have u := k.M_pos
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 8) (norm_nonneg _)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))

end Window
end Gibbs
