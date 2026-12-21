import JointAreaLaws.Tree.Flow

/-! Summing all transfers in the binary part. Both the pressure and
the signal-error charges use the reciprocal domain weights. -/
noncomputable section
namespace JointAreaLaws.Tree
open Matrix Gibbs Real Core Finset Equiv
set_option synthInstance.maxSize 512
variable {R C E : Type} {m n : ℕ} [DecidableEq C] [DecidableEq R] [Fintype C] [Fintype R]
  (D : Alphabet (Key m) C) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (O : Address R m → Test E) (v : Data R C m n → E)

def amount (n : ℕ) : ℝ := (n:ℝ)+1
theorem amount_pos (n : ℕ) : 0 < amount n := by unfold amount;positivity

def nodeRead (r : R) (u : Node m) :=
  meter D O v (r,external u) u

def routed (r : R) (e : Branch m) :=
  meter D O v (r,external (parent e)) (child e)

theorem split_read (r : R) (d : Fin m) (p : Key d.val) :
    routed D O v r ⟨d,p,true⟩ + routed D O v r ⟨d,p,false⟩ =
      nodeRead D O v r ⟨d.castSucc,p⟩ := by
  unfold routed meter nodeRead
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => select_split _ _ r d p _ _

theorem sum_meters (s : ℝ) (r : R) :
    (∑ e,quota s (parent e)*routed D O v r e) +
      s/2^m * ∑ i,nodeRead D O v r (leaf i) =
        ∑ u, quota s u * nodeRead D O v r u := by
  rw [sum_inner (fun u => quota s u * nodeRead D O v r u),Fintype.sum_sigma]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl;intro d _
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_bool]
    change quota s (⟨d.castSucc,p⟩:Node m) * routed _ _ _ _ _ +
      quota s ⟨d.castSucc,p⟩ * routed _ _ _ _ _ = _
    rw [← mul_add,split_read]
  rw [mul_sum];exact sum_congr rfl fun i _ => by rw [quota,weight_leaf]

def output (r : R) := amount n / 2^m * ∑ i,nodeRead D O v r (leaf i)

def incoming (r : R) (e : Branch m) :=
  quota (amount n) (parent e) * (routed D O v r e - 1/2 * nodeRead D O v r (child e))

theorem telescoping (r : R) :
    ∑ e,incoming D O v r e =
    amount n*nodeRead D O v r (root m) - output D O v r := by
  have h := sum_meters D O v (amount n) r
  rw [sum_nodes,show quota (amount n) (root m) = amount n by rw [quota,weight_root,div_one]] at h
  have he (e : Branch m) :
      incoming D O v r e =
      quota (amount n) (parent e)*routed D O v r e -
      quota (amount n) (child e)*nodeRead D O v r (child e) := by
    rw [incoming,← half_quota]
    ring
  simp only [he,sum_sub_distrib,output]
  linarith

def branchCost (b : ℝ) (r : R) (e : Branch m) :=
  quota (amount n) (parent e)*(b*toll D v (r,link e) + 2*jam D v (r,link e))

theorem branch_quota (s : ℝ) (m : ℕ) :
    ∑ e : Branch m,quota s (parent e) = 2*m*s := by
  have h := total_quota s m
  rw [sum_nodes,show quota s (root m) = s by rw [quota,weight_root,div_one]] at h
  simp only [← half_quota,← mul_sum]
  linarith

theorem branch_error {b : ℝ} (hb : 0 < b) (r : R) :
    |amount n*nodeRead D O v r (root m) - output D O v r| ≤
      (∑ e,branchCost D v b r e) + 4*m*amount n*mass v/b := by
  rw [← telescoping]
  apply (abs_sum_le_sum_abs _ _).trans
  have h (e : Branch m) : |incoming D O v r e| ≤ branchCost D v b r e +
      quota (amount n) (parent e)*(2*mass v/b) := by
    rw [incoming,abs_mul,abs_of_nonneg (quota_ge (amount_pos _).le _),branchCost,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (quota_ge (amount_pos _).le _)
    rw [add_right_comm]
    exact reading_edge D O v (r,link e) hb
  refine (sum_le_sum fun i _ => h i).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,branch_quota]; ring

end JointAreaLaws.Tree
