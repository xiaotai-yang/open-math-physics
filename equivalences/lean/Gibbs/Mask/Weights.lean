import Gibbs.Mask.Average
import Gibbs.Dilute.Union
import Gibbs.Dilute.Nonzero

/-! # The corrected expansion preserves factorization -/
noncomputable section
open Finset Gibbs.Dilute Real
namespace Gibbs.Mask
variable {α : Type} [DecidableEq α] {x : α} {S T U A B C : Finset α}
  {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] {f : Finset α → E} {G : Graph α} {r q : ℝ}

lemma part_factors (h : Factors G S f) : Factors G S (part f) := by
  intro A i B j k
  apply of_Z_mul k.disjoint
  intro U u V v
  simp only [reconstruct]
  exact h _ (u.trans i) _ (v.trans j) (k.shrink u v)

lemma pay_factors (h : Factors G S f) (r : ℝ) : Factors G S (pay r f) := by
  intro A i B j k
  rw [pay,pay,pay,h A i B j k,card_union_of_disjoint k.disjoint,pow_add,
    smul_mul_assoc,mul_smul_comm,smul_smul]

lemma corrected_factors (h : Factors G S f) (r : ℝ) : Factors G S (corrected r f) :=
  (pay_factors (part_factors h) _).sum

omit [DecidableEq α] in
lemma pay_major (n : 0 ≤ r) (h : Major S f (fun _ => q)) :
    Major S (pay r f) (fun _ => r*q) := by
  intro U i
  rw [pay,norm_smul,Real.norm_of_nonneg (pow_nonneg n _),prod_const,mul_pow]
  exact mul_le_mul_of_nonneg_left (by simpa only [prod_const] using h U i) (pow_nonneg n _)

omit [DecidableEq α] [NormedAlgebra ℝ E] in
lemma sum_bound (h : Major S f (fun _ => q)) (u : U ⊆ S) :
    ‖Z f U‖ ≤ (1+q)^U.card := by
  apply le_trans (norm_sum_le _ _)
  have g := prod_one_add (f := fun _ => q) U
  rw [prod_const] at g
  rw [g]
  exact sum_le_sum fun T i => h _ ((mem_powerset.mp i).trans u)

lemma corrected_bound (a : 0 < r) (p : 0 ≤ q) (b : correction r * q ≤ 1)
    (h : Major S (part f) (fun _ => q)) (u : U ⊆ S) :
    ‖corrected r f U‖ ≤ 2^U.card := by
  have n : 0 ≤ correction r := by unfold correction; positivity
  exact (sum_bound (pay_major n h) u).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) _)


end Gibbs.Mask
