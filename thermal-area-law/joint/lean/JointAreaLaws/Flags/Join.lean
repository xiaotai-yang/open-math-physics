import JointAreaLaws.Flags.Passes

/-! Restarting the sweep at a merge costs only the norm of the restored interaction, independently of either interval length. -/
noncomputable section
namespace JointAreaLaws.Flags
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I J K X Y T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype T] [DecidableEq T] [Nonempty T]
    {d b : ℝ} {L : Finset I → Energy X} {R : Finset J → Energy Y} {E : Finset K → Energy T}

def weights (d : ℝ) (E : Finset I → Energy X) : Weights I :=
  fun F => (d^F.card)^2 * (E F).Z

omit [Fintype I] [DecidableEq I] [Nonempty X] in
theorem weight_empty (d : ℝ) (E : Finset I → Energy X) : weights d E ∅ = (E ∅).Z := by
  simp [weights]

theorem z_compare (A B : Energy X) (h : ‖A.mat - B.mat‖ ≤ b) :
    A.Z ≤ exp b * B.Z := by
  have hu := A.pressure_one_side B
  rw [norm_sub_rev] at hu
  rw [← log_le_log_iff A.Z_pos (mul_pos (exp_pos _) B.Z_pos),
    log_mul (exp_pos _).ne' B.Z_pos.ne',log_exp]
  linarith

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem join_weight (e : Finset K ≃ Finset I × Finset J)
    (hc : ∀ F,F.card = (e F).1.card + (e F).2.card)
    (u : T ≃ X × Y)
    (h : ∀ F,‖(E F).mat - (((L (e F).1).pair (R (e F).2)).relabel u).mat‖ ≤ b)
    (d : ℝ) : mass (weights d E) ≤ exp b * (mass (weights d L) * mass (weights d R)) := by
  rw [mass,mass,mass,Finset.sum_mul_sum,← Fintype.sum_prod_type
    (fun F : Finset I × Finset J => weights d L F.1 * weights d R F.2),← e.sum_comp,
    Finset.mul_sum]
  apply sum_le_sum
  intro F _
  have hu := z_compare _ _ (h F)
  rw [Energy.relabel_Z,Energy.pair_Z] at hu
  rw [weights,hc,pow_add,weights,weights]
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq (by ring)

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem join (e : Finset K ≃ Finset I × Finset J)
    (he : e ∅ = (∅,∅)) (hc : ∀ F,F.card = (e F).1.card + (e F).2.card)
    (u : T ≃ X × Y)
    (h : ∀ F,‖(E F).mat - (((L (e F).1).pair (R (e F).2)).relabel u).mat‖ ≤ b)
    (hl : mass (weights d L) ≤ 2 * (L ∅).Z) (hr : mass (weights d R) ≤ 2 * (R ∅).Z) :
    mass (weights d E) ≤ exp (2*b+2) * weights d E ∅ := by
  have hu := h ∅
  rw [he,norm_sub_rev] at hu
  have hv := z_compare _ _ hu
  rw [Energy.relabel_Z,Energy.pair_Z] at hv
  change (L ∅).Z * (R ∅).Z ≤ exp b * (E ∅).Z at hv
  have hm : 0 ≤ mass (weights d R) :=
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Energy.Z_pos _).le
  have hd := mul_le_mul hl hr hm (mul_nonneg (by norm_num) (Energy.Z_pos _).le)
  have h4 : (2:ℝ)*2 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add];gcongr <;> exact add_one_le_exp 1
  rw [weight_empty]
  calc
    _ ≤ exp b * ((2*(L ∅).Z)*(2*(R ∅).Z)) :=
      (join_weight e hc u h d).trans (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
    _ = exp b * (2*2*((L ∅).Z*(R ∅).Z)) := by ring
    _ ≤ exp b * (exp 2*(exp b*(E ∅).Z)) := mul_le_mul_of_nonneg_left
      (mul_le_mul h4 hv (mul_nonneg (Energy.Z_pos _).le (Energy.Z_pos _).le) (exp_pos _).le)
      (exp_pos _).le
    _ = _ := by rw [exp_add,two_mul,exp_add];ring


end JointAreaLaws.Flags
