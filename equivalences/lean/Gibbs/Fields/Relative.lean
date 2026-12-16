import Gibbs.Fields.RealAxis

/-! # Exchange absolute accuracy of each factor for relative accuracy -/
noncomputable section
open Finset Filter Gibbs.Continuation
open scoped Topology Classical
namespace Gibbs.Fields
variable {α ι : Type} [Fintype α] {wt : α → ℝ} {b c : α → ι → Bool}
  {A S : Finset ι} {i : ι} {K δ C B p q : ℝ} {z : ℂ} {m n : ℕ}
lemma enough (u : 0 ≤ K) (h : ∀ s, 0 < wt s) (r : i ∉ A)
    (a : Z wt b A K ≠ 0) : Real.exp (-K) ≤ ‖step wt b A i K‖ := by
  rw [step,norm_div,le_div_iff₀ (norm_pos_iff.mpr a),Z_real h,Z_real h]
  exact prob_add h b r (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith))

lemma relative {X Y : ℂ} {ε : ℝ} (l : 0 < p) (t : p ≤ ‖Y‖)
    (a : ‖X-Y‖ ≤ ε) : ‖X‖ ≤ ‖Y‖*(1+ε/p) := by
  have j := mul_le_mul_of_nonneg_right t (div_nonneg ((norm_nonneg _).trans a) l.le)
  rw [mul_div_cancel₀ _ l.ne'] at j
  rw [mul_add,mul_one]
  linarith [norm_sub_norm_le X Y]

lemma actual (n : Z wt b A K ≠ 0) (i : ι) :
    ‖Z wt b (insert i A) K‖ = ‖Z wt b A K‖ * ‖step wt b A i K‖ := by
  rw [step,norm_div,mul_div_cancel₀ _ (norm_pos_iff.mpr n).ne']

end Gibbs.Fields
