import JointAreaLaws.Device.Soft

/-! Incidence bounds for blocked transfers and the contact with the
lead at each leaf. Only the flags at the start of a row are read. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Finset Gibbs Real Tree Clock
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ}

omit [Fintype R] [DecidableEq R] in
theorem jam_le {e : Joint R m n} {i} (hi : incident e i) : jamWeight e.2 ≤ 2*budget i.2 := by
  by_cases h : splitEdge e.2 = true
  · rcases e with ⟨r,k|(_|(_|u))⟩ <;> try contradiction
    rcases hi with rfl|rfl
    · change quota (amount n) (parent u) ≤ 2*quota (amount n) (parent u)
      linarith [quota_pos (amount_pos n) (parent u)]
    exact (half_quota _ _).symm.le
  rw [jamWeight,if_neg h]
  exact mul_nonneg (by norm_num) (budget_pos _).le

theorem jam_sum (f : Slot R m n → ℝ) (h : ∀ i, 0 ≤ f i) :
    ∑ e : Joint R m n, jamWeight e.2*(f (up e)+f (down e)) ≤
      6 * ∑ i,budget i.2 * f i := by
  have hd (e : Joint R m n) :
      ∑ i, touches e i (f i) = f (up e)+f (down e) := by
    have ht (i) : touches e i (f i) =
        (if up e = i then f i else 0)+(if down e = i then f i else 0) := by
      unfold touches incident
      by_cases he : up e = i
      · subst i;simp [Ne.symm (distinct e)]
      simp [he]
    simp only [ht,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  simp only [← hd,mul_sum,touches,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter]
  refine le_trans (b := ∑ _ ∈ edgesAt i,2*budget i.2*f i) ?_ ?_
  · exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (jam_le (mem_filter.mp hj).2) (h _)
  rw [sum_const,nsmul_eq_mul]
  have he : ((edgesAt i).card:ℝ) ≤ 3 := by exact_mod_cast at_le i
  linarith [mul_le_mul_of_nonneg_right he (mul_nonneg (budget_pos i.2).le (h i))]

theorem blocked_close (z : Raw R m n) :
    |congestion (coded z) - blocked z.2.1| ≤ 6*faultTotal z := by
  rw [congestion,blocked,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => ?_).trans
    (jam_sum (fun i => faultAt i z) (fun i => fault_nn i z)))
  rw [← mul_sub,abs_mul,abs_of_nonneg (mark_nn _)]
  apply mul_le_mul_of_nonneg_left _ (mark_nn _)
  apply bit_cost (add_nonneg (fault_nn _ _) (fault_nn _ _))
  rcases flag_paid z (up e) with hl|hl
  · rcases flag_paid z (down e) with hr|hr
    · exact Or.inl (by rw [marked,hl,hr])
    exact Or.inr (hr.trans (le_add_of_nonneg_left (fault_nn _ _)))
  exact Or.inr (hl.trans (le_add_of_nonneg_right (fault_nn _ _)))

omit [Fintype R] [DecidableEq R] in
theorem leaf_inject : Function.Injective (leafAt (R := R) (m := m) n) :=
  fun _ _ h => Prod.ext (congrArg (fun v : Slot R m n => v.1) h)
    (leaf_inj (external_inj (congrArg Prod.snd h)))

theorem leaf_correct {x : Record m} {j : Key m}
    (h : accepts (alphabet m) (external (n := n) (leaf j)) x) :
    flag x = decide (x = (alphabet m).code j) := by
  rcases h with h|⟨i,hi,he⟩
  · rw [h,decide_eq_false (Ne.symm ((alphabet m).ne j))];rfl
  have e := (belongs_leaf i j).mp he
  subst j
  rw [← hi,decide_eq_true rfl];rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def contact (O : Address R m → Tree.Test E) (x : Book R m n) (u : E) :=
  amount n / 2^m * ∑ a, if flag (x (leafAt n a)) then (O a).value u else 0

theorem contact_error (O : Address R m → Tree.Test E) (u : E) (z : Raw R m n) :
    |contact O (coded z) u - tip (alphabet m) O z.2.1 u| ≤ faultTotal z * ‖u‖^2 := by
  have he (a : Address R m) :
      |(if flag (coded z (leafAt n a)) then (O a).value u else 0) -
        (if z.2.1 (leafAt n a) = (alphabet m).code a.2 then (O a).value u else 0)| ≤
        faultAt (leafAt n a) z * ‖u‖^2 := by
    rcases equality_or_paid z (leafAt n a) with hh|hh
    · have ht : flag (z.2.1 (leafAt n a)) = decide (z.2.1 (leafAt n a) = (alphabet m).code a.2) :=
        leaf_correct hh.2
      simp only [hh.1,ht,decide_eq_true_eq,sub_self,abs_zero]
      exact mul_nonneg (fault_nn _ _) (sq_nonneg _)
    apply le_trans _ (le_mul_of_one_le_left (sq_nonneg _) hh)
    split_ifs <;> simp [(O a).bound u]
  have hp : 0 ≤ amount n / 2^m := div_nonneg (amount_pos _).le (by positivity)
  rw [contact,tip,← mul_sub,abs_mul,abs_of_nonneg hp,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => he a)) hp).trans ?_
  rw [← sum_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mul_sum]
  refine Lower.Tape.sum_embed (leafAt n) (fun i => mul_nonneg (budget_pos _).le (fault_nn _ _))
    (fun _ _ => mem_univ _) leaf_inject.injOn ?_
  intro a _
  change _ ≤ quota (amount n) (leaf a.2) * _
  rw [quota,weight_leaf]

end JointAreaLaws.Device
