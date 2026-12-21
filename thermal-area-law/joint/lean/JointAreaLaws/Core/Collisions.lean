import JointAreaLaws.Core.Repeated

/-! A repeated label is moved one site toward its next occurrence.
Summing over every initial configuration costs one factor of the core
length for the path and one for the possible starting sites. -/
noncomputable section
namespace JointAreaLaws.Core
open Finset Matrix Real Gibbs Lower Equiv

theorem weighted_square {E : Type} [NormedAddCommGroup E] (x y : E) {a : ℝ} (ha : 0 ≤ a) :
    a*‖x‖^2 ≤ (a+1)*(a*‖x-y‖^2 + ‖y‖^2) := by
  have ht : ‖x‖ ≤ ‖x-y‖+‖y‖ := by
    simpa using norm_add_le (x-y) y
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) ha
  linarith [sq_nonneg (a*‖x-y‖-‖y‖)]

namespace Alphabet
variable {n : ℕ} {L C E : Type} [Fintype L] [Fintype C] [DecidableEq C]
  [NormedAddCommGroup E] (D : Alphabet L C)

abbrev Word (n : ℕ) (C : Type) := Register (n+1) C
def move (e : Fin n) : Perm (Word n C) := Equiv.arrowCongr (Equiv.swap e.castSucc e.succ) (Equiv.refl _)

omit [Fintype C] [DecidableEq C] in
theorem move_at (e : Fin n) (x : Word n C) (i : Fin (n+1)) :
    move e x i = x (Equiv.swap e.castSucc e.succ i) := rfl

def collision (x : Word n C) (e : Fin n) := D.valid (x e.castSucc) ∧ x e.castSucc = x e.succ
instance (x : Word n C) (e) : Decidable (D.collision x e) := by unfold collision;infer_instance

omit [Fintype C] [DecidableEq C] [Fintype L] in
theorem repeat_step {x : Word n C} {e : Fin n}
    (h : D.repeated x e.castSucc) (hc : ¬D.collision x e) : D.repeated (move e x) e.succ := by
  obtain ⟨hv,j,hj,he⟩ := h
  have hn : j ≠ e.succ := by rintro rfl;exact hc ⟨hv,he.symm⟩
  refine ⟨?_,j,?_,?_⟩
  · rw [move_at,swap_apply_right];exact hv
  · simp only [Fin.lt_def,Fin.val_castSucc] at hj
    have ht : j.val ≠ e.val+1 := fun h => hn (Fin.ext h)
    rw [Fin.lt_def,Fin.val_succ];omega
  rw [move_at,move_at,swap_apply_right,swap_apply_of_ne_of_ne (Ne.symm hj.ne) hn];exact he

variable (v : Word n C → E)
def charge (e : Fin n) (x : Word n C) :=
  ‖v x-v (move e x)‖^2 + if D.collision x e then ‖v x‖^2 else 0
def hit (i : Fin (n+1)) (x : Word n C) := if D.repeated x i then ‖v x‖^2 else 0
def edge (e : Fin n) := ∑ x,D.charge v e x

omit [Fintype C] in
theorem charge_nn (e : Fin n) (x : Word n C) : 0 ≤ D.charge v e x :=
  add_nonneg (sq_nonneg _) (by split;exact sq_nonneg _;exact le_rfl)
omit [Fintype C] in
theorem hit_nn (i : Fin (n+1)) (x : Word n C) : 0 ≤ D.hit v i x :=
  by unfold hit;split;exact sq_nonneg _;exact le_rfl
theorem edge_nn (e : Fin n) : 0 ≤ D.edge v e := sum_nonneg fun _ _ => D.charge_nn _ _ _

omit [Fintype C] in
theorem charge_step (e : Fin n) (x : Word n C) {a : ℝ} (ha : 0 ≤ a) :
    a*D.hit v e.castSucc x ≤
    (a+1)*(a*D.charge v e x + D.hit v e.succ (move e x)) := by
  by_cases h : D.repeated x e.castSucc
  · unfold hit
    rw [if_pos h]
    by_cases hc : D.collision x e
    · rw [charge,if_pos hc]
      have ht : 0 ≤ (if D.repeated (move e x) e.succ then ‖v (move e x)‖^2 else 0) :=
        D.hit_nn v e.succ _
      exact le_trans (le_add_of_nonneg_left (mul_nonneg ha (sq_nonneg ‖v x-v (move e x)‖)))
        (by
          rw [← mul_add]
          exact (le_add_of_nonneg_right ht).trans (le_mul_of_one_le_left (by positivity) (by linarith)))
    rw [if_pos (D.repeat_step h hc),charge,if_neg hc,add_zero]
    exact weighted_square _ _ ha
  rw [hit,if_neg h,mul_zero]
  exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg ha (D.charge_nn _ _ _)) (D.hit_nn _ _ _))

def remaining (i : Fin (n+1)) := univ.filter fun e : Fin n => i.val ≤ e.val

theorem remaining_step (e : Fin n) : remaining e.castSucc = insert e (remaining e.succ) := by
  ext j
  simp [remaining,Fin.ext_iff]
  omega

theorem hit_bound (i : Fin (n+1)) : (∑ x,D.hit v i x) ≤
    ((n:ℝ)+1-i.val)*∑ e ∈ remaining i, D.edge v e := by
  induction i using Fin.reverseInduction with
  | last =>
    have h (x : Word n C) : ¬ D.repeated x (Fin.last n) :=
      fun ⟨_,j,hj,_⟩ => (Fin.le_last j).not_gt hj
    simp only [hit,if_neg (h _),sum_const_zero]
    exact mul_nonneg (by simp) (sum_nonneg fun _ _ => D.edge_nn _ _)
  | cast e ih =>
    let a : ℝ := n-e.val
    have ha : 0 < a := sub_pos.mpr (by exact_mod_cast e.isLt)
    have ht := sum_le_sum (s := univ) (fun x _ => D.charge_step v e x ha.le)
    have he : (∑ x,D.hit v e.succ (move e x)) = ∑ x,D.hit v e.succ x :=
      Equiv.sum_comp (move e) _
    rw [← mul_sum,← mul_sum,sum_add_distrib,he,← mul_sum,← edge] at ht
    rw [Fin.val_succ,Nat.cast_add,Nat.cast_one,show (n:ℝ)+1-(e.val+1:ℝ) = a by unfold a;ring] at ih
    rw [remaining_step,sum_insert (by simp [remaining]),Fin.val_castSucc,
      show (n:ℝ)+1-e.val = a+1 by unfold a;ring]
    apply le_of_mul_le_mul_left _ ha
    linarith [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ a+1)]

theorem repeat_bound :
    (∑ x,(∑ i,if D.repeated x i then (1:ℝ) else 0)*‖v x‖^2) ≤
      (n+1:ℝ)^2 * ∑ e, D.edge v e := by
  simp only [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : Fin (n+1),(n+1:ℝ)*∑ e,D.edge v e := by
      refine sum_le_sum fun i _ => (D.hit_bound v i).trans ?_
      exact mul_le_mul (by simp) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => D.edge_nn _ _)) (sum_nonneg fun _ _ => D.edge_nn _ _) (by positivity)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];push_cast;ring

end Alphabet
end JointAreaLaws.Core
