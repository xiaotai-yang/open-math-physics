import Magnets.Signal.Probe

/-! # Many one-site probes, with constants independent of the sample -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

lemma decay_sym (a : ℝ) (i j : Site d) :
    Gibbs.decay a (singleton_nonempty i) j = Gibbs.decay a (singleton_nonempty j) i := by
  have e (x y : Site d) : Gibbs.radius (singleton_nonempty x) y ≤
      Gibbs.radius (singleton_nonempty y) x := by
    obtain ⟨z,h,k⟩ := radius_spec (singleton_nonempty y) x
    rw [mem_singleton.mp h] at k
    exact radius_le _ (mem_singleton_self x) k.symm
  unfold Gibbs.decay
  rw [le_antisymm (e i j) (e j i)]

structure Cone (d R : ℕ) (J : ℝ) extends Kinetics d R J where
  K : ℝ
  K_pos : 0 < K
  sum : ∀ (i : Site d) (Λ : Region d), ∑ x ∈ Λ, Gibbs.decay a (singleton_nonempty i) x ≤ K
  T : ℝ
  T_pos : 0 < T
  tail : ∀ {Λ : Region d} {i : Site d} {A : Op (Bits Λ)} {B : ℝ},
    0 ≤ B → Localized a (singleton_nonempty i) B A → ∀ r : ℕ,
    ∃ O : Op (Bits (hood Λ {i} r)), ‖A - localOp hood_sub O‖ ≤ T * exp (-(a/2)*r) * B

theorem cone_exists (d R : ℕ) (j : 0 ≤ J) : Nonempty (Cone d R J) := by
  obtain ⟨k⟩ := kinetics_exist d R j
  obtain ⟨K,hK,q⟩ := decay_sum d k.a_pos
  obtain ⟨T,hT,l⟩ := localized_tail d k.a_pos
  refine ⟨⟨k,K,hK,fun i Λ => ?_,T,hT,fun {_ i _ _} hb p r => ?_⟩⟩
  · simpa only [card_singleton,Nat.cast_one,mul_one] using q (singleton_nonempty i) Λ
  · simpa only [card_singleton,Nat.cast_one,mul_one] using l (singleton_nonempty i) hb p r

namespace Cone
variable (k : Cone d R J) (hr : RangeOn S.sites S.D R) (hj : Incident S.sites S.D J)
  {x : S.sites} (P : Probe S x)

def rate := (6*k.W*k.K) * exp J

lemma rate_pos : 0 < k.rate := by
  have := k.W_pos
  have := k.K_pos
  unfold rate
  positivity

include hr hj in
lemma cost : ‖S.sampler P.obs‖ ≤ 6*k.W*k.K := by
  have g := localized_initial k.a (singleton_nonempty x.val) (point x) P.test
  rw [P.reflection.norm,mul_one] at g
  have b (y : S.sites) (e : Axis) := k.action S hr hj zero_le_two g y e
  simp only [S.sampler_sum,ContinuousLinearMap.sum_apply,Probe.obs]
  apply (sum_by_site _ (fun i => k.W * 2 * Gibbs.decay k.a (singleton_nonempty x.val) i) b).trans
  rw [← mul_sum]
  have := k.W_pos
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (k.sum _ _) (by positivity))
    (by norm_num : (0:ℝ) ≤ 3)).trans (le_of_eq (by ring))

include hr hj in
lemma signal (ht : 0 ≤ t) :
    exp (-J - k.rate*t) ≤ ‖flow S.sampler t P.obs‖ := by
  have c := (Complex.re_le_norm _).trans (S.energy.form_bound P.obs (-S.sampler P.obs))
  rw [P.refl.norm,one_mul,norm_neg] at c
  have h := c.trans (k.cost hr hj P)
  have a : 6*k.W*k.K ≤ k.rate * (S.energy.form P.obs P.obs).re := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (P.mass hj) k.rate_pos.le)
    rw [rate,mul_assoc _ (exp J),← exp_add,add_neg_cancel,exp_zero,mul_one]
  have u := (time_tangent (S := S) (A := P.obs) P.centered k.rate t).trans
    ((Complex.re_le_norm _).trans (S.energy.form_bound P.obs (flow S.sampler t P.obs)))
  rw [P.refl.norm,one_mul] at u
  refine le_trans ?_ u
  rw [sub_eq_neg_add,← neg_mul,exp_add]
  refine mul_le_mul_of_nonneg_left ((P.mass hj).trans ?_) (exp_nonneg _)
  linarith [mul_le_mul_of_nonneg_left (h.trans a) ht]

include hr hj in
lemma moves (ht : 0 ≤ t) :
    Localized k.a (singleton_nonempty x.val) (8 * exp (4*k.M*t))
       (flow S.sampler t P.obs) := by
  simpa only [P.reflection.norm,mul_one] using
    k.propagate S hr hj (singleton_nonempty x.val) (point x) P.test ht

end Cone
end Magnets
