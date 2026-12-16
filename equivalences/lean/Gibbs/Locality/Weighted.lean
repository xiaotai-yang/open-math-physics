import Gibbs.Locality.Action
import Gibbs.Geometry.Decay

/-!
# A weighted estimate for local observables

An exponential weight around the original support is preserved up to
a time-dependent scalar. All sites use the same scalar.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {d : ℕ} {Λ I Z : Region d} {A : Op (Bits Λ)} {K : Generator (Bits Λ)}
  {a M B : ℝ} {r : ℕ} {x i : Site d} {h : I.Nonempty}

def Localized (a : ℝ) (h : I.Nonempty) (B : ℝ) (A : Op (Bits Λ)) : Prop :=
  ∀ i ∈ Λ, ‖osc Λ i A‖ ≤ B * decay a h i

lemma localized_initial (a : ℝ) (h : I.Nonempty) (u : I ⊆ Λ) (O : Op (Bits I)) :
    Localized a h (2 * ‖O‖) (localOp u O) := by
  intro i hi
  by_cases k : i ∈ I
  · rw [decay_self a h k, mul_one]
    exact (osc_norm i hi _).trans (mul_le_mul_of_nonneg_left (localOp_norm u O) (by norm_num))
  · rw [osc_off u O k, norm_zero]
    exact mul_nonneg (by positivity) (decay_pos _ _ _).le

lemma Localized.sum (p : Localized a h B A) (ha : 0 ≤ a) (hb : 0 ≤ B)
    (u : Z ⊆ Λ) (v : Z ⊆ ball x r) :
    ∑ j ∈ Z, ‖osc Λ j A‖ ≤ vol d r * exp (a * r) * B * decay a h x := by
  have e : (Z.card : ℝ) ≤ vol d r := by
    rw [← vol_cast, ← ball_card x r]
    exact_mod_cast card_le_card v
  calc
    _ ≤ ∑ _j ∈ Z, B * (exp (a*r) * decay a h x) :=
      sum_le_sum fun j hj => (p j (u hj)).trans (mul_le_mul_of_nonneg_left
        (decay_ratio ha h (mem_ball.mp (v hj))) hb)
    _ = (Z.card : ℝ) * (exp (a*r) * B * decay a h x) := by
      rw [sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [mul_assoc (vol d r), mul_assoc (vol d r), mul_assoc (exp _)]
      exact mul_le_mul_of_nonneg_right e
        (mul_nonneg (exp_nonneg _) (mul_nonneg hb (decay_pos _ _ _).le))

lemma Localized.action (p : Localized a h B A) (ha : 0 ≤ a) (hb : 0 ≤ B)
    (k : ActsOn Z K) (u : Z ⊆ Λ) (v : Z ⊆ ball x r) :
    ‖K A‖ ≤ ‖K‖ * vol d r * exp (a*r) * B * decay a h x := by
  apply (k.action u A).trans
  apply (mul_le_mul_of_nonneg_left (p.sum ha hb u v) (norm_nonneg K)).trans
  exact le_of_eq (by ring)

lemma Localized.defect (p : Localized a h B A) (ha : 0 ≤ a) (hb : 0 ≤ B)
    (k : ActsOn Z K) (u : Z ⊆ Λ) (v : Z ⊆ ball x r) (hi : i ∈ Z) :
    ‖Gibbs.defect K K (osc Λ i) A‖ ≤
      4 * ‖K‖ * vol d r * exp (2*a*r) * B * decay a h i := by
  have c := vol_pos d r
  have t := decay_ratio ha h (mem_ball.mp (v hi)).symm
  apply (k.commutator u hi A).trans
  apply (mul_le_mul_of_nonneg_left ((p.sum ha hb u v).trans
    (mul_le_mul_of_nonneg_left t (by positivity))) (by positivity : 0 ≤ 4 * ‖K‖)).trans
  rw [show 2*a*(r:ℝ) = a*r + a*r by ring, exp_add]
  exact le_of_eq (by ring)

def CommutatorBound (a M : ℝ) (K : Generator (Bits Λ)) : Prop :=
  ∀ {I : Region d} (h : I.Nonempty) (A : Op (Bits Λ)) (B : ℝ), 0 ≤ B →
    Localized a h B A → ∀ i ∈ Λ, ‖defect K K (osc Λ i) A‖ ≤ M * B * decay a h i

theorem CommutatorBound.propagate (p : CommutatorBound a M K) (hm : 0 ≤ M)
    (f : ∀ t, 0 ≤ t → ∀ A, ‖flow K t A‖ ≤ 2 * ‖A‖)
    (h : I.Nonempty) (u : I ⊆ Λ) (O : Op (Bits I)) {t : ℝ} (ht : 0 ≤ t) :
    Localized a h (8 * ‖O‖ * exp (4*M*t)) (flow K t (localOp u O)) := by
  intro i hi
  apply (@finite_speed (Op (Bits Λ)) _ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ _) _
    Λ (decay a h) (fun i _ => decay_pos a h i) (osc Λ) osc_norm K f M hm (p h)
    _ _ (by positivity : 0 ≤ 2 * ‖O‖) (localized_initial a h u O) t ht i hi).trans
  exact le_of_eq (by ring)

theorem localized_tail (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I Λ : Region d} (h : I.Nonempty) {A : Op (Bits Λ)}
      {B : ℝ}, 0 ≤ B → Localized a h B A → ∀ r : ℕ,
      ∃ O : Op (Bits (hood Λ I r)),
        ‖A - localOp hood_sub O‖ ≤ C * I.card * exp (-(a/2)*r) * B := by
  obtain ⟨C,hC,q⟩ := decay_tail d ha
  refine ⟨C,hC,fun {I Λ} h {A B} hb p r => ?_⟩
  obtain ⟨O,hO⟩ := truncate (hood_sub : hood Λ I r ⊆ Λ) A
  refine ⟨O,hO.trans ?_⟩
  have l (i) (hi : i ∈ Λ \ hood Λ I r) : r ≤ radius h i := by
    obtain ⟨k,t⟩ := mem_sdiff.mp hi
    exact le_of_not_ge fun a => t ((radius_iff h k).mp a)
  rw [mul_comm _ B]
  apply le_trans _ (mul_le_mul_of_nonneg_left (q h _ r l) hb)
  rw [mul_sum]
  exact sum_le_sum fun i hi => p i (mem_sdiff.mp hi).1

end Gibbs
