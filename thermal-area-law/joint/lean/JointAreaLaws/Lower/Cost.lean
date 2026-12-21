import JointAreaLaws.Lower.Budget

/-! All preparation, winding and link costs are paid by actual moves. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape.Cmd
open Finset Equiv
variable {m : ℕ} [NeZero m] {E : Type} [NormedAddCommGroup E]
  (a : Access) (U : E → E) (V : Clock m → E)

theorem prefix_bill : prefixCost (prep V) (a.cap m) ≤ 6*budget a U V := by
  have hi := (idle_bill a U V).trans (phaseBill_le a U V (by rw [reach_arm (by omega)];omega))
  have hm (j : ℕ) (hj : j ≤ 1) :
      ∑ i ∈ range (a.cap m),phaseBill a U V (arm (i+j)) ≤ budget a U V := by
    have ht (i : ℕ) (h : i ∈ range (a.cap m)) : reach (arm (m := m) (i+j)) = i+j :=
      reach_arm (by have := mem_range.mp h;have := a.bound (m := m);omega)
    apply phaseBill_sum a U V _ (fun i => arm (i+j))
    · intro i h;rw [ht _ h];have := mem_range.mp h;omega
    · intro i hi k hk h
      have e := congrArg reach h
      rw [ht i hi,ht k hk] at e
      omega
  have h₁ := hm 1 le_rfl
  have h₀ := hm 0 (by decide)
  simp only [Nat.add_zero] at h₀
  unfold prefixCost
  apply (add_le_add hi (sum_le_sum (fun i hi => advance_bill a U V (mem_range.mp hi)))).trans
  rw [sum_add_distrib,← mul_sum]
  linarith

theorem exit_bill (i : Fin m) :
    passage (transport U i) (cycle V i) (cycle V ((finRotate m).symm i)) ≤
      2*phaseBill a U V (wind i) := by
  refine le_trans ?_ (reset_bill a U V _ .exit (endBit (2*m)) true)
  apply sum_le_sum
  intro x _
  simp only [Function.comp_apply,edge,cycle,wind,turn,act,twist,reset,Function.update_self,
    if_true,decide_eq_true_eq,transport]
  simp [toggle]

theorem ring_bill :
    ringCost U (cycle V) ≤ 4*budget .full U V := by
  have he := phaseBill_sum .full U V univ (fun i : Fin m => wind i)
    (fun _ _ => le_rfl) (fun _ _ _ _ h => Sum.inr.inj h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
  rw [ringCost,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hm := NeZero.pos m
  have hi := effort_bill .full U V (r := 2*m-1) (wind i) (by rw [reach_wind];omega)
  have hx := exit_bill .full U V i
  unfold cycle at *
  linarith

theorem link_bill : linkCost (prep V) (cycle V) ≤ 2 * budget .full U V := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (phaseBill_le .full U V (p := wind 0) le_rfl) (by norm_num))
  refine le_trans ?_ (reset_bill .full U V _ .link (endBit (2*m)) true)
  apply sum_le_sum
  intro x _
  simp only [edge,twist,act,connect,reset,Function.update_self,if_true,swap_apply_right,
    Bool.false_eq_true,if_false,id_eq,cycle,prep,Function.comp_apply,le_refl]

theorem cost_le : cost a U V ≤ 12 * budget a U V := by
  rw [cost]
  have hh := prefix_bill a U V
  split
  · subst a;linarith [ring_bill U V,link_bill U V]
  linarith [budget_nn a U V]

end JointAreaLaws.Lower.Tape.Cmd
