import Gibbs.Locality.Support
import Gibbs.Analysis.Speed

/-!
# Local actions and the commutator estimate

This step uses locality and linearity alone. Positivity or reversibility of
an individual summand is unnecessary. In particular differences of successive
open restrictions are allowed.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {α : Type*} [DecidableEq α] {Λ Z W : Finset α}
  {K L : Generator (Bits Λ)} {i : α}

/-- A summand supported on Z, described only by the properties used below. -/
structure ActsOn (Z : Finset α) (K : Generator (Bits Λ)) : Prop where
  kill : ∀ A, Central Z A → K A = 0
  away : ∀ i ∈ Λ, i ∉ Z → ∀ A, K (osc Λ i A) = osc Λ i (K A)

lemma actsOn_of_module (h : K 1 = 0)
    (left : ∀ C, Central Z C → ∀ A, K (C * A) = C * K A)
    (right : ∀ C, Central Z C → ∀ A, K (A * C) = K A * C) :
    ActsOn Z K := by
  constructor
  · intro A hA
    simpa only [mul_one, h, mul_zero] using left A hA 1
  · intro i hi hin A
    let x : Λ := ⟨i,hi⟩
    have step (a : Axis) (B : Op (Bits Λ)) :
        K (pinch (onsite Λ (x,a)) B) = pinch (onsite Λ (x,a)) (K B) := by
      have c : Central Z (onsite Λ (x,a)) := by
        intro y hy
        have p : x.val ≠ y.val := fun e => hin (show x.val ∈ Z from e.symm ▸ hy)
        exact ⟨onsite_commute p _ _, onsite_commute p _ _⟩
      rw [pinch_apply, map_smul, map_add, right _ c, left _ c, pinch_apply]
    rw [osc_apply x, osc_apply x, map_sub, twirl, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, step, step]

lemma ActsOn.weaken (k : ActsOn Z K) (h : Z ⊆ W) : ActsOn W K :=
  ⟨fun A ha => k.kill A (fun i hi => ha i (h hi)),
    fun i hi hw => k.away i hi (fun z => hw (h z))⟩

lemma ActsOn.sub (k : ActsOn Z K) (l : ActsOn Z L) : ActsOn Z (K - L) := by
  constructor
  · intro A hA
    rw [ContinuousLinearMap.sub_apply, k.kill A hA, l.kill A hA, sub_zero]
  · intro i hi hn A
    rw [ContinuousLinearMap.sub_apply, k.away i hi hn, l.away i hi hn,
      ContinuousLinearMap.sub_apply, map_sub]

lemma ActsOn.action (k : ActsOn Z K) (h : Z ⊆ Λ) (A : Op (Bits Λ)) :
    ‖K A‖ ≤ ‖K‖ * ∑ i ∈ Z, ‖osc Λ i A‖ := by
  obtain ⟨B,hB,b⟩ := central_approximation h A
  have q := K.le_opNorm (A - B)
  rw [map_sub, k.kill B hB, sub_zero] at q
  exact q.trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

lemma ActsOn.off (k : ActsOn Z K) (hi : i ∈ Λ) (z : i ∉ Z) (A : Op (Bits Λ)) :
    defect K K (osc Λ i) A = 0 :=
  sub_eq_zero.mpr (k.away i hi z _).symm

theorem ActsOn.commutator (k : ActsOn Z K) (h : Z ⊆ Λ) (hi : i ∈ Z)
    (A : Op (Bits Λ)) :
    ‖defect K K (osc Λ i) A‖ ≤ 4 * ‖K‖ * ∑ j ∈ Z, ‖osc Λ j A‖ := by
  obtain ⟨B,hB,b⟩ := central_approximation h A
  have q := osc_norm i (h hi) (A-B)
  rw [map_sub, hB.osc_eq_zero hi, sub_zero] at q
  unfold defect
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((osc_norm i (h hi) _).trans (mul_le_mul_of_nonneg_left
    (k.action h A) (by norm_num))) ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (q.trans (mul_le_mul_of_nonneg_left b (by norm_num))) (norm_nonneg _)))).trans
  exact le_of_eq (by ring)

lemma defect_sum {β : Type*} (S : Finset β) (P : β → Generator (Bits Λ))
    (i : α) (A : Op (Bits Λ)) :
    defect (∑ x ∈ S, P x) (∑ x ∈ S, P x) (osc Λ i) A =
    ∑ x ∈ S, defect (P x) (P x) (osc Λ i) A := by
  simp only [defect, ContinuousLinearMap.sum_apply, map_sum, sum_sub_distrib]

end Gibbs
