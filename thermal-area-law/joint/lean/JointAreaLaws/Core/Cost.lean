import JointAreaLaws.Core.Collisions

/-! Combined price of all degrees of freedom left over after reading
the set of occupied labels. -/
noncomputable section
namespace JointAreaLaws.Core
open Matrix Finset Gibbs Real Lower Decode
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {L C E : Type} [Fintype L] [Fintype C] [DecidableEq C]
  [NormedAddCommGroup E]

theorem form_diagonal (d : C → ℝ) (v : C → ℂ) :
    form (diagonal (fun x => (d x:ℂ))) v = ∑ x,d x * ‖v x‖^2 := by
  rw [form_pair]
  apply sum_congr rfl
  intro x _
  rw [mulVec_diagonal,← pairing_self,pairing,pairing,mul_left_comm,Complex.mul_re]
  simp

namespace Alphabet
variable (D : Alphabet L C) (v : Word n C → E)

def swaps := ∑ e,D.edge v e
def invalid := ∑ x, (∑ i, if D.faulty (x i) then (1:ℝ) else 0)*‖v x‖^2

theorem swaps_nn : 0 ≤ D.swaps v := sum_nonneg fun _ _ => D.edge_nn _ _
theorem invalid_nn : 0 ≤ D.invalid v :=
  sum_nonneg fun _ _ => mul_nonneg (sum_nonneg fun _ _ => by split <;> simp) (sq_nonneg _)

theorem junk_cost :
    ∑ x, (D.junk x:ℝ) * ‖v x‖^2 ≤ (n+1:ℝ)^2 * D.swaps v + D.invalid v := by
  simp only [D.junk_real,add_mul,sum_add_distrib]
  exact add_le_add (D.repeat_bound v) le_rfl

theorem path_cost (u : Word n C → ℂ) :
    2*form (path n C) u ≤ D.swaps u := by
  rw [path,form_sum,mul_sum]
  apply sum_le_sum
  intro e _
  rw [unsigned_form]
  apply sum_le_sum
  intro x _
  exact le_add_of_nonneg_right (by split;exact sq_nonneg _;exact le_rfl)

variable [DecidableEq L] [Nonempty C]
omit [DecidableEq L] in
theorem price {m : ℕ} (hm : n+1 = 2^m) {t : ℝ} (ht : 0 < t) :
    ∃ K : Op (Word n C), conditionalHeat D.occupied K (penalty D) (1 + 15*(n+1:ℝ)/t) ∧
      ∀ u, form (K + diagonal (fun x => (penalty D x:ℂ))) u ≤
        (4*t+fee (Fin (n+1)) C)*(n+1:ℝ)^2*D.swaps u + fee (Fin (n+1)) C * D.invalid u := by
  obtain ⟨K,hk,h⟩ := core_heat D hm ht
  refine ⟨K,hk,fun u => ?_⟩
  rw [form_add,form_diagonal]
  simp only [penalty,mul_assoc (fee _ _),← Finset.mul_sum]
  have hp := mul_le_mul_of_nonneg_left (D.path_cost u)
    (show 0 ≤ 4*t*(n+1:ℝ)^2 by positivity)
  have hx := mul_le_mul_of_nonneg_left (D.junk_cost u) (fee_nn (Fin (n+1)) C)
  linarith [h u]

end Alphabet
end JointAreaLaws.Core
