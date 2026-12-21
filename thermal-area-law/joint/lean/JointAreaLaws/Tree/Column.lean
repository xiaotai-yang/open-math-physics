import JointAreaLaws.Tree.Branches

/-! Average the core along its path, and join it to the binary tree.
The port separates the rates of the two parts. -/
noncomputable section
namespace JointAreaLaws.Tree
open Matrix Gibbs Real Core Finset Equiv
set_option synthInstance.maxSize 512
variable {R C E : Type} {m n : ℕ} [DecidableEq C] [DecidableEq R] [Fintype C] [Fintype R]
  (D : Alphabet (Key m) C) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (O : Address R m → Test E) (v : Data R C m n → E)

theorem path_difference (f : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    |f i - f (Fin.last n)| ≤ ∑ e : Fin n, |f e.castSucc - f e.succ| := by
  let h (j : Fin (n+1)) := (univ.filter fun e : Fin n => j.val ≤ e.val)
  have he (j : Fin (n+1)) : |f j - f (Fin.last n)| ≤
      ∑ e ∈ h j, |f e.castSucc - f e.succ| := by
    induction j using Fin.reverseInduction with
    | last => simp only [sub_self,abs_zero];exact sum_nonneg fun _ _ => abs_nonneg _
    | cast e ih =>
      have hx : h e.castSucc = insert e (h e.succ) := Core.Alphabet.remaining_step _
      rw [hx,sum_insert (by simp [h])]
      exact (abs_sub_le _ (f e.succ) _).trans (add_le_add le_rfl ih)
  exact (he i).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _))

def samples (r : R) (i : Fin (n+1)) := meter D O v (r,storage i) (root m)
def coreRead (r : R) := ∑ i,samples D O v r i

theorem column_error {b : ℝ} (hb : 0 < b) (r : R) :
    |coreRead D O v r - amount n*samples D O v r (Fin.last n)| ≤
      (∑ i : Fin n, b*amount n^2*toll D v (r,aisle i)) + 2*amount n*mass v/b := by
  let f := samples D O v r
  let M := amount n
  have hm : 0 < M := amount_pos _
  have hn : (Fintype.card (Fin (n+1)):ℝ) = M := by simp [M,amount]
  have ht (e : Fin n) : |f e.castSucc - f e.succ| ≤
      (b*M)*toll D v (r,aisle e) + 2*mass v/(b*M) := by
    have he := reading_edge D O v (r,aisle e) (mul_pos hb hm)
    have hz : jam D v (r,aisle e) = 0 := by
      exact sum_eq_zero fun _ _ => if_neg (fun h => Bool.false_ne_true h.1)
    rw [hz,mul_zero,add_zero,show ratio (aisle (m := m) e) = 1 from rfl,one_mul] at he
    exact he
  have he : coreRead D O v r - amount n * samples D O v r (Fin.last n) =
      ∑ i, (f i - f (Fin.last n)) := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hn];rfl
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply (sum_le_sum (s := univ) (fun i _ => (path_difference f i).trans
    (sum_le_sum fun j _ => ht j))).trans
  rw [sum_const,card_univ,nsmul_eq_mul,hn,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_add,← mul_sum,← mul_sum]
  apply add_le_add
  · change _ ≤ b*M^2*_
    exact le_of_eq (by ring)
  have he' : (n:ℝ) ≤ M := by unfold M amount;linarith
  have hv := mass_nn v
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ 2*mass v/(b*M))) hm.le).trans_eq
  change _ = 2*M*mass v/b
  field_simp

def trunk (r : R) := meter D O v (r,port m n) (root m)

theorem last_error {b : ℝ} (hb : 0 < b) (r : R) :
    |samples D O v r (Fin.last n) - trunk D O v r| ≤
      b*toll D v (r,last m n) + 2*mass v/b := by
  have h := reading_edge D O v (r,last m n) hb
  have hz : jam D v (r,last m n) = 0 :=
    sum_eq_zero fun _ _ => if_neg (fun h => Bool.false_ne_true h.1)
  rw [hz,mul_zero,add_zero,show ratio (last m n) = 1 from rfl,one_mul] at h
  exact h

theorem entry_error {b : ℝ} (hb : 0 < b) (r : R) :
    |trunk D O v r - nodeRead D O v r (root m)| ≤
      b*toll D v (r,entry m n) + 2*mass v/b := by
  have h := reading_edge D O v (r,entry m n) hb
  have hz : jam D v (r,entry m n) = 0 :=
    sum_eq_zero fun _ _ => if_neg (fun h => Bool.false_ne_true h.1)
  rw [hz,mul_zero,add_zero,show ratio (entry m n) = 1 from rfl,one_mul] at h
  exact h

def capacityEdge : Edge m n → ℝ
  | .inl _ => amount n ^ 2
  | .inr (.inr (.inr e)) => quota (amount n) (parent e)
  | _ => amount n

theorem capacity_pos (e : Edge m n) : 0 < capacityEdge e := by
  rcases e with i|(_|(_|u))
  · exact pow_pos (amount_pos _) _
  · exact amount_pos _
  · exact amount_pos _
  exact quota_pos (amount_pos _) _

def energy (b : ℝ) (e : Joint R m n) :=
  capacityEdge e.2*(b*toll D v e + 2*jam D v e)

theorem transfer {b : ℝ} (hb : 0 < b) (r : R) :
    |coreRead D O v r - output D O v r| ≤
      (∑ e : Edge m n,energy D v b (r,e)) + (6+4*m)*amount n*mass v/b := by
  have h₁ := column_error D O v hb r
  have h₂ := mul_le_mul_of_nonneg_left (last_error D O v hb r) (amount_pos n).le
  have h₃ := mul_le_mul_of_nonneg_left (entry_error D O v hb r) (amount_pos n).le
  rw [← abs_of_pos (amount_pos n), ← abs_mul,abs_of_pos (amount_pos n),mul_sub] at h₂ h₃
  have h₄ := branch_error D O v hb r
  have hs (e : Fin n) : energy D v b (r,aisle e) = b*amount n^2*toll D v (r,aisle e) := by
    have he : jam D v (r,aisle e) = 0 :=
      sum_eq_zero fun _ _ => if_neg (fun h => Bool.false_ne_true h.1)
    rw [energy,he,show capacityEdge ((r,aisle (m := m) e)).2 = amount n ^2 from rfl];ring
  have ha : jam D v (r,last m n) = 0 :=
    sum_eq_zero fun _ _ => if_neg (fun h => Bool.false_ne_true h.1)
  have hc : jam D v (r,entry m n) = 0 :=
    sum_eq_zero fun _ _ => if_neg (fun h => Bool.false_ne_true h.1)
  rw [sum_edges]
  simp only [hs,show ∀ e,energy D v b (r,link e) = branchCost D v b r e from fun _ => rfl]
  rw [energy,energy,ha,hc,
    show capacityEdge (last m n) = amount n from rfl,show capacityEdge (entry m n) = amount n from rfl]
  simp only [div_eq_mul_inv] at *
  simp only [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith

end JointAreaLaws.Tree
