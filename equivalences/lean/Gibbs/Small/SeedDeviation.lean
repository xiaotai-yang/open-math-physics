import Gibbs.Small.Relaxation

/-!
# A volume-independent Lipschitz estimate at zero

At short times only the commutator with the original Pauli seed is needed.
The exponential allowance for long times is integrated by the CKG filter.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {d : ℕ} {Λ : Region d} {D : Interaction d} {J : ℝ}

lemma Incident.ham_onsite (h : Incident Λ D J) (F : Finset (Region d))
    (u : F ⊆ supports Λ) (x : Λ) (j : Axis) {b : ℝ} (hb : |b| ≤ 1) :
    ‖ham b (∑ Z ∈ F, term Λ D Z) (onsite Λ (x,j))‖ ≤ 2*J := by
  rw [ham_sum, ContinuousLinearMap.sum_apply]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x.val x.property) (show (0:ℝ) ≤ 2 by norm_num))
  rw [Finset.mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg u (by
    intro i _ _; split <;> simp))
  intro Z hz
  by_cases p : x.val ∈ Z
  · rw [if_pos p]
    apply ((ham b (term Λ D Z)).le_opNorm _).trans
    rw [onsite_norm, mul_one]
    exact (ham_bound hb _).trans (mul_le_mul_of_nonneg_left (term_bound Λ D Z) (by norm_num))
  · have v := (mem_supports.mp (u hz)).2
    rw [if_neg p, term_eq v, ham_commute _ (onsite_disjoint x j v p _).symm,
      norm_zero, mul_zero]

namespace CKG
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma flat_flow (b t : ℝ) (A : Op ι) :
    flow (ham b (flat ι).mat) t A = A := by
  simpa using flow_mode (ham b (flat ι).mat) (A := A) (z := 0)
    (by simp [ham_apply]) t

lemma flat_difference {P : Op ι} (H : Energy ι) (hJ : 0 ≤ J)
    (p : ∀ b : ℝ, |b| ≤ 1 → ‖ham b H.mat P‖ ≤ 2*J) :
    Modes.Close (H.modes P) ((flat ι).modes P) (2*J) := by
  intro t
  rw [Energy.modes_signal, Energy.modes_signal, show (flat ι).rotate t P = P from flat_flow 1 _ _, norm_sub_rev]
  obtain ⟨b,hb,e⟩ := sign_choice t
  have k := rotation_comparison (StarAlgHom.id ℂ _) P (ham b (flat ι).mat) H b
    (C := 2*J) (v := 0) (by positivity) (by
      intro u _
      rw [defect, flat_flow, embedding_apply, id_embed, embedding_apply, id_embed,
        flat_mat, show ham b 0 P = 0 by simp [ham_apply], zero_sub, norm_neg,
        zero_mul, exp_zero, mul_one]
      exact p b hb) (abs_nonneg t)
  simpa only [id_embed, flat_flow, Energy.flow_eq_rotate H, e, max_self, zero_add, one_mul] using k

theorem single_difference [Nonempty ι] {P : Op ι} (H : Energy ι) (hp : ‖P‖ ≤ 1)
    (hJ : 0 ≤ J) (p : ∀ b : ℝ, |b| ≤ 1 → ‖ham b H.mat P‖ ≤ 2*J) :
    ‖single H P - single (flat ι) P‖ ≤ 2 * Modes.seedCost * J := by
  have u := Modes.seedCost_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  rw [ContinuousLinearMap.sub_apply, single_modes, single_modes,
    show 2 * Modes.seedCost * J = Modes.seedCost * (2*J) by ring]
  exact Modes.action_difference (by positivity) (modes_unit H hp) (modes_unit (flat ι) hp)
    (flat_difference H hJ p) A

end CKG
end Gibbs
