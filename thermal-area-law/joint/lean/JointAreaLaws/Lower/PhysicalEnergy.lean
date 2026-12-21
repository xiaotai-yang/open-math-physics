import JointAreaLaws.Lower.Amplitudes

/-!
The physical quadratic form pays for the exclusion and winding comparison,
and pays at least one unit per unit of mass outside the legal span.
-/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Gibbs Matrix Equiv Real Finset
variable {m n : ℕ} [NeZero m]

theorem split_count (i : Fin n) (f : World m n → ℝ) :
    ∑ x ∈ legal m n, f x =
      ∑ y ∈ frames m i, ∑ c ∈ sector (access y i) m, f (Function.update y i c) := by
  have h := split_world i (fun x => f x / wt x)
  simp only [mul_div_cancel₀ _ (wt_pos _).ne',mul_sum,← mul_assoc,← wt_update] at h
  exact h

namespace Cmd

theorem diff_eq (V : World m n → Wave m n) (x : World m n) (e : Fin n) (g : Cmd m) (c : Clock m) :
    ‖diff V e g (Function.update x e c)‖^2 = edge (access x e) (action e) (fiber V x e) c g := by
  simp only [diff,edge,applyAt,Function.update_self,access_eq,Function.update_idem,fiber]

theorem paid (v : Space m n → ℂ) (e : Fin n) :
    localEnergy (amplitudes v) action e ≤ 12 * ∑ g : Cmd m, form (g.device e).term v := by
  let V := amplitudes v
  have he := sum_le_sum (s := univ) (fun g _ => device_sum v e g)
  rw [sum_comm] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 12))
  rw [split_count e,mul_sum,localEnergy]
  refine sum_le_sum fun x _ => ?_
  apply (mul_le_mul_of_nonneg_left (cost_le _ _ _) (outside_pos _ _).le).trans
  rw [mul_left_comm, budget,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun c _ => ?_
  rw [bill,mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [diff_eq]
  have hc := conduct_sq (Function.update x e c) e g
  rw [outside_update] at hc
  exact mul_le_mul_of_nonneg_right hc (edge_nn _ _ _ _ _)

end Cmd

variable (v : Space m n → ℂ)

open Classical in
def off (v : Space m n → ℂ) := ∑ y, if y ∈ Set.range (code m n) then 0 else ‖v y‖^2

theorem off_nonneg : 0 ≤ off v := sum_nonneg fun _ _ => by split;exact le_rfl;exact sq_nonneg _

theorem check_form (z : Site m n) : form (check z) v = ∑ y,bad z y * ‖v y‖^2 := by
  rw [form_pair]
  refine sum_congr rfl fun y _ => ?_
  rw [check,mulVec_diagonal,← pairing_self,pairing,pairing,mul_left_comm,Complex.mul_re]
  simp

theorem off_le : off v ≤ ∑ z, form (check z) v := by
  simp only [check_form]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_mul]
  split
  · exact mul_nonneg (sum_nonneg fun z _ => bad_nonneg _ _) (sq_nonneg _)
  · rename_i h
    exact le_mul_of_one_le_left (sq_nonneg _) (bad_illegal _ h)

theorem physical_energy :
    off v + dirichlet (amplitudes v) action / 12 ≤ form (ham m n) v := by
  rw [ham_eq,form_add,form_sum,form_sum]
  refine add_le_add (off_le v) ?_
  have h := sum_le_sum (s := univ) (fun e _ => Cmd.paid v e)
  rw [← mul_sum] at h
  simp only [form_sum,dirichlet]
  linarith

theorem ham_nonneg : 0 ≤ form (ham m n) v :=
  (add_nonneg (off_nonneg v) (div_nonneg (dirichlet_nn _ _) (by norm_num))).trans (physical_energy v)

theorem off_bound : off v ≤ form (ham m n) v :=
  (le_add_of_nonneg_right (div_nonneg (dirichlet_nn _ _) (by norm_num))).trans (physical_energy v)

theorem dirichlet_bound : dirichlet (amplitudes v) action ≤ 12*form (ham m n) v := by
  linarith [off_nonneg v,physical_energy v]

end JointAreaLaws.Lower.Tape
