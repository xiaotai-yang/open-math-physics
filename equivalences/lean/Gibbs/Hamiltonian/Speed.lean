import Gibbs.Hamiltonian.Evolution
import Gibbs.Geometry.Interactions
import Gibbs.Locality.Weighted

/-!
# Finite speed for real-time evolution

Each Hamiltonian term is used only at sites it actually meets. This is why
the estimate depends on the incident strength rather than the total energy.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {d : ℕ} {Λ X I : Region d} {D : Interaction d} {R : ℕ} {J b : ℝ}

lemma ham_local (b : ℝ) (u : X ⊆ Λ) (H : Op (Bits X)) :
    ActsOn X (ham b (localOp u H)) := by
  apply actsOn_of_module
  · simp [ham_apply]
  · intro C h A
    rw [ham_apply, ham_apply, ← mul_assoc, (h.commutes u H).symm.eq, mul_assoc,
      mul_assoc, Matrix.mul_smul, Matrix.mul_sub]
  · intro C h A
    rw [ham_apply, ham_apply, ← mul_assoc, mul_assoc A C, (h.commutes u H).eq,
      ← mul_assoc A, Matrix.smul_mul, Matrix.sub_mul]

lemma ham_term_estimate (r : RangeOn Λ D R) (hb : |b| ≤ 1) (k : I.Nonempty)
    {A : Op (Bits Λ)} {B : ℝ} (hB : 0 ≤ B) (p : Localized 1 k B A)
    {i : Site d} (hi : i ∈ Λ) (hX : X ∈ supports Λ) :
    ‖defect (ham b (term Λ D X)) (ham b (term Λ D X)) (osc Λ i) A‖ ≤
      (if i ∈ X then ‖D X‖ else 0) * (8 * vol d R * exp (2*R) * B * decay 1 k i) := by
  have u := (mem_supports.mp hX).2
  have l : ActsOn X (ham b (term Λ D X)) := by
    rw [term_eq u]
    exact ham_local _ _ _
  by_cases hi' : i ∈ X
  · rw [if_pos hi']
    by_cases hd : D X = 0
    · simp [term_eq u, hd, defect, ham_apply]
    have q : X ⊆ ball i R := fun _ hj => mem_ball.mpr (r X hX hd i hi' _ hj)
    have v := p.defect zero_le_one hB l u q hi'
    have e := (ham_bound hb (term Λ D X)).trans
      (mul_le_mul_of_nonneg_left (term_bound _ _ _) (by norm_num))
    have a := vol_pos d R
    have c := decay_pos 1 k i
    apply v.trans
    apply le_trans (b := 4 * (2 * ‖D X‖) * vol d R * exp (2*1*R) * B * decay 1 k i)
    · gcongr
    · exact le_of_eq (by rw [mul_one]; ring)
  · rw [l.off hi hi', norm_zero, if_neg hi', zero_mul]

def hamCost (d R : ℕ) (J : ℝ) := J * (8 * vol d R * exp (2*R))

lemma hamCost_nonneg (d R : ℕ) (hJ : 0 ≤ J) : 0 ≤ hamCost d R J := by
  have := vol_pos d R
  unfold hamCost
  positivity

theorem ham_commutator (r : RangeOn Λ D R) (s : Incident Λ D J) (hb : |b| ≤ 1) :
    CommutatorBound 1 (hamCost d R J) (ham b (total Λ D)) := by
  intro I k A B hB p i hi
  rw [total, ham_sum, defect_sum]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun X hX => ham_term_estimate r hb k hB p hi hX).trans
  rw [← sum_mul]
  have a := vol_pos d R
  have c := decay_pos 1 k i
  apply (mul_le_mul_of_nonneg_right (s i hi)
    (show 0 ≤ 8 * vol d R * exp (2*R) * B * decay 1 k i by positivity)).trans
  exact le_of_eq (by unfold hamCost; ring)

theorem ham_propagate (hr : RangeOn Λ D R) (s : Incident Λ D J) (hJ : 0 ≤ J)
    (h : HermitianOn Λ D) (hb : |b| ≤ 1) (k : I.Nonempty)
    (i : I ⊆ Λ) (A : Op (Bits I)) {t : ℝ} (ht : 0 ≤ t) :
    Localized 1 k (8 * ‖A‖ * exp (4 * hamCost d R J * t))
      (flow (ham b (total Λ D)) t (localOp i A)) := by
  apply CommutatorBound.propagate (ham_commutator hr s hb) (hamCost_nonneg _ _ hJ) _ k i A ht
  intro u _ O
  have p := (Energy.ofHermitian _ h.total).flow_norm b u O
  rw [Energy.ofHermitian_mat] at p
  exact p.trans (by linarith [norm_nonneg O])

end Gibbs
