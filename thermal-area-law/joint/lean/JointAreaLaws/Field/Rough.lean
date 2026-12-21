import JointAreaLaws.Field.Layout
import JointAreaLaws.Flags.Join

/-! Crude thermodynamic comparison for removing any collection of groups. In the weak regime the zero fields already suffice. -/
noncomputable section
namespace JointAreaLaws.Field
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Step
variable {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {P : I → Pair Y Z} {soft : Bool} {b w : ℝ}

namespace Line
variable (H : Line I X Y Z)

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem bare_diff (hp : Legal P) (F : Finset I) :
    (H.energy soft hp ∅).mat - (H.energy soft hp F).mat =
      ∑ i ∈ F,oneFactor i (H.tag soft hp i).mat := by
  rw [total_eq,total_eq,totals,totals,compl_empty,add_sub_add_left_eq_sub]
  rw [← sum_add_sum_compl F (fun i => oneFactor i (H.tag soft hp i).mat)]
  exact add_sub_cancel_right _ _

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem drift (hp : Legal P) (hb : ∀ i,‖(H.tag soft hp i).mat‖ ≤ b) (F : Finset I) :
    ‖(H.energy soft hp ∅).mat - (H.energy soft hp F).mat‖ ≤ F.card*b := by
  rw [bare_diff]
  exact (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => b) fun i _ => by
    rw [Replica.single_map];exact (embed_norm _ _).trans (hb i)).trans_eq
    (by rw [sum_const,nsmul_eq_mul]))

theorem total_lower (hp : Legal P) (soft : Bool) (w : ℝ) :
    (H.energy soft hp ∅).Z ≤ total w (H.energy soft hp) univ := by
  simpa only [total,card_empty,pow_zero,one_pow,one_mul] using
    single_le_sum (f := fun F : Finset I => (w^F.card)^2*(H.energy soft hp F).Z)
      (fun _ _ => mul_nonneg (sq_nonneg _) (Energy.Z_pos _).le) (mem_univ ∅)

theorem total_upper (hp : Legal P) (hb : ∀ i,‖(H.tag soft hp i).mat‖ ≤ b) (w : ℝ) :
    total w (H.energy soft hp) univ ≤
      exp (Fintype.card I*(w^2*exp b)) * (H.energy soft hp ∅).Z := by
  have hu : (∑ F : Finset I,(w^2*exp b)^F.card) ≤ exp (Fintype.card I*(w^2*exp b)) := by
    have he := prod_one_add (f := fun _ : I => w^2*exp b) univ
    simp only [prod_const,card_univ,powerset_univ] at he
    rw [← he,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm];apply add_one_le_exp) _
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (Energy.Z_pos _).le)
  rw [total,Finset.sum_mul]
  apply sum_le_sum
  intro F _
  have he := Flags.z_compare (b := F.card*b) (H.energy soft hp F) (H.energy soft hp ∅)
    (by rw [norm_sub_rev];exact H.drift hp hb F)
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  rw [exp_nat_mul,mul_pow,← pow_mul,Nat.mul_comm F.card,pow_mul,← mul_assoc]

end Line

variable {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B] {k : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    [∀ i,Nonempty (W i)] {H : Line I (Space A B W) Y Z} {M : I → Group Y Z A B W}

theorem Layout.weak_upper (h : Layout H M b) (w : ℝ) :
    total w (H.energy false legal_zero) univ ≤
      exp (Fintype.card I*(w^2*exp (3*b))) * (H.energy false legal_zero ∅).Z := by
  apply H.total_upper
  intro i;simpa using h.tag_norm legal_zero h.limit_weak i


end JointAreaLaws.Field
