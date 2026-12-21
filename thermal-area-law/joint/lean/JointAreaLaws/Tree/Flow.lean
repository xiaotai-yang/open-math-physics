import JointAreaLaws.Tree.Observable

/-! Weighted transfer of the signal along one edge. Only an empty
child can receive an address. Simultaneous occupations are charged
separately, so no large branching register or balancing test is needed. -/
noncomputable section
namespace JointAreaLaws.Tree
open Matrix Gibbs Real Core Finset Equiv
set_option synthInstance.maxSize 512

variable {R C E : Type} {m n : ℕ} [DecidableEq C] [DecidableEq R]
  (D : Alphabet (Key m) C) [NormedAddCommGroup E] [NormedSpace ℝ E]

def region : Edge m n → Node m
  | .inr (.inr (.inr u)) => child u
  | _ => root m

def send (e : Joint R m n) (x : Data R C m n) :=
  x (down e) = D.blank ∧ ∃ i,D.code i = x (up e) ∧ belongs (region e.2) i

instance (e : Joint R m n) (x) : Decidable (send D e x) := by unfold send;infer_instance

def openEdge (e : Joint R m n) (x : Data R C m n) := splitEdge e.2 = false ∨ send D e x
instance (e : Joint R m n) (x) : Decidable (openEdge D e x) := by unfold openEdge;infer_instance

def both (e : Joint R m n) (x : Data R C m n) := x (up e) ≠ D.blank ∧ x (down e) ≠ D.blank
instance (e : Joint R m n) (x) : Decidable (both D e x) := by unfold both;infer_instance

def swapAt (e : Joint R m n) : Perm (Data R C m n) := exchange (up e) (down e)

omit [DecidableEq C] in
@[simp] theorem swap_up (e : Joint R m n) (x : Data R C m n) : swapAt e x (up e) = x (down e) := by
  rw [swapAt,exchange_at,swap_apply_left]
omit [DecidableEq C] in
@[simp] theorem swap_down (e : Joint R m n) (x : Data R C m n) : swapAt e x (down e) = x (up e) := by
  rw [swapAt,exchange_at,swap_apply_right]
omit [DecidableEq C] in
@[simp] theorem swap_twice (e : Joint R m n) (x : Data R C m n) : swapAt e (swapAt e x) = x :=
  exchange_twice _ _ _

omit [DecidableEq C] in
theorem both_swap (e : Joint R m n) (x : Data R C m n) :
    both D e (swapAt e x) ↔ both D e x := by simp [both,and_comm]

def ratio (e : Edge m n) : ℝ := if splitEdge e then 1/2 else 1
def drag (e : Edge m n) := √(ratio e)
theorem ratio_pos (e : Edge m n) : 0 < ratio e := by unfold ratio;split <;> norm_num
theorem ratio_le (e : Edge m n) : ratio e ≤ 1 := by unfold ratio;split <;> norm_num
theorem drag_sq (e : Edge m n) : drag e ^ 2 = ratio e := Real.sq_sqrt (ratio_pos _).le

variable [Fintype R] [Fintype C] (O : Address R m → Test E) (v : Data R C m n → E)

def mass (v : Data R C m n → E) := ∑ x,‖v x‖^2

def loadCost (e : Joint R m n) (x : Data R C m n) :=
  if openEdge D e x then ‖v x - drag e.2 • v (swapAt e x)‖^2 else 0
def jamCost (e : Joint R m n) (x : Data R C m n) :=
  if splitEdge e.2 ∧ both D e x then ‖v x‖^2 else 0

def toll (e : Joint R m n) := ∑ x,loadCost D v e x
def jam (e : Joint R m n) := ∑ x,jamCost D v e x

def meter (u : Slot R m n) (a : Node m) :=
  ∑ x,(select D O u.1 a (x u)).value (v x)

omit [NormedSpace ℝ E] [DecidableEq C] in
theorem mass_nn : 0 ≤ mass v := sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype R] [Fintype C] in
theorem loadCost_nn (e : Joint R m n) (x) : 0 ≤ loadCost D v e x :=
  by unfold loadCost;split;exact sq_nonneg _;exact le_rfl

omit [NormedSpace ℝ E] [DecidableEq R] [Fintype R] [Fintype C] in
theorem jamCost_nn (e : Joint R m n) (x) : 0 ≤ jamCost D v e x :=
  by unfold jamCost;split;exact sq_nonneg _;exact le_rfl

theorem toll_nn (e : Joint R m n) : 0 ≤ toll D v e :=
  sum_nonneg fun _ _ => loadCost_nn _ _ _ _

omit [NormedSpace ℝ E] in
theorem jam_nn (e : Joint R m n) : 0 ≤ jam D v e :=
  sum_nonneg fun _ _ => jamCost_nn _ _ _ _

omit [Fintype R] [Fintype C] in
theorem reading_step (e : Joint R m n) (x : Data R C m n) {b : ℝ} (hb : 0 < b) :
    let T := select D O e.1 (region e.2) (x (up e))
    |T.value (v x) - ratio e.2 * T.value (v (swapAt e x))| ≤
      b*loadCost D v e x + (‖v x‖^2 + ‖v (swapAt e x)‖^2)/b +
      (jamCost D v e x + jamCost D v e (swapAt e x)) := by
  intro T
  have he : 0 ≤ b*loadCost D v e x :=
    mul_nonneg hb.le (loadCost_nn _ _ _ _)
  have hg : 0 ≤ (‖v x‖^2 + ‖v (swapAt e x)‖^2)/b := by positivity
  have ht := add_nonneg (jamCost_nn D v e x) (jamCost_nn D v e (swapAt e x))
  by_cases ho : openEdge D e x
  · refine le_trans ?_ (le_add_of_nonneg_right ht)
    have h := T.vary (v x) (drag e.2 • v (swapAt e x)) hb
    rw [T.scale,drag_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,drag_sq] at h
    rw [loadCost,if_pos ho]
    exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _) (ratio_le _))) hb.le))
  by_cases hj : splitEdge e.2 ∧ both D e x
  · refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg he hg))
    rw [jamCost,jamCost,if_pos hj,if_pos ⟨hj.1,(both_swap _ _ _).mpr hj.2⟩]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (ratio_pos _)]
    exact add_le_add (T.bound _) ((mul_le_of_le_one_left (abs_nonneg _) (ratio_le _)).trans (T.bound _))
  have hbad : ¬∃ i,D.code i = x (up e) ∧ belongs (region e.2) i := by
    rintro ⟨i,hi,hu⟩
    have ha : splitEdge e.2 := Bool.eq_true_of_not_eq_false (fun h => ho (Or.inl h))
    have hh : x (up e) ≠ D.blank := by rw [← hi];exact D.ne _
    have hw : x (down e) = D.blank := of_not_not (fun h => hj ⟨ha,hh,h⟩)
    exact ho (Or.inr ⟨hw,i,hi,hu⟩)
  have hm : T = silent E := dif_neg hbad
  rw [hm];simp only [silent,mul_zero,sub_zero,abs_zero]
  exact add_nonneg (add_nonneg he hg) ht

theorem reading_edge (e : Joint R m n) {b : ℝ} (hb : 0 < b) :
    |meter D O v (up e) (region e.2) - ratio e.2 * meter D O v (down e) (region e.2)| ≤
    b*toll D v e + 2*mass v/b + 2*jam D v e := by
  have he : meter D O v (down e) (region e.2) = ∑ x,
      (select D O e.1 (region e.2) (x (up e))).value (v (swapAt e x)) := by
    rw [meter,← Equiv.sum_comp (swapAt e)];simp only [swap_down];rfl
  rw [he,meter,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (fun x _ => reading_step D O v e x hb))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_div,sum_add_distrib,← mul_sum,
    Equiv.sum_comp (swapAt e) (fun x => ‖v x‖^2),Equiv.sum_comp (swapAt e) (jamCost D v e)]
  unfold mass toll jam
  exact le_of_eq (by ring)

end JointAreaLaws.Tree
