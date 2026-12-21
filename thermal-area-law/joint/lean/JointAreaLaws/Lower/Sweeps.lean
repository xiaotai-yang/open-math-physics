import JointAreaLaws.Lower.Bits

/-! Weighted path estimates on one tape. No minimum over bit strings
is taken. A partial sweep is a permutation and resetting a bit costs a
multiplicity of at most two. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Finset Equiv
variable {l : ℕ} {E : Type} [NormedAddCommGroup E]

def flipCost (f : Bits l → E) (i : Fin l) := dev f (f ∘ toggle i)
def hopCost (f : Bits l → E) (n : ℕ) := ∑ i ∈ range n, dev f (f ∘ push (hop l i))

theorem flip_nn (f : Bits l → E) (i : Fin l) : 0 ≤ flipCost f i := dev_nn _ _
theorem hop_nn (f : Bits l → E) (n : ℕ) : 0 ≤ hopCost f n :=
  sum_nonneg fun _ _ => dev_nn _ _

theorem sweep (f : Bits l → E) (n : ℕ) :
    dev f (f ∘ push (roll l n)) ≤ n * hopCost f n := by
  let g (k) := f ∘ push (roll l k)
  have h (i : ℕ) : dev (g i) (g (i+1)) = dev f (f ∘ push (hop l i)) := by
    rw [← dev_reindex (push (roll l i)) f (f ∘ push (hop l i))]
    rfl
  have he := dev_sum (n := n) g
  simp_rw [h] at he
  exact he

theorem reset_cost (f : Bits l → E) (i : Fin l) (b : Bool) :
    dev f (f ∘ reset i b) ≤ flipCost f i := by
  unfold flipCost dev
  apply sum_le_sum;intro x _
  simp only [Function.comp_apply,reset_eq]
  split
  · rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)];exact sq_nonneg _
  · exact le_rfl

theorem reset_sum (i : Fin l) (b : Bool) (f : Bits l → ℝ) (h : ∀ x, 0 ≤ f x) :
    ∑ x, f (reset i b x) ≤ 2 * ∑ x,f x := by
  calc
    _ ≤ ∑ x, (f x + f (toggle i x)) := by
      apply sum_le_sum; intro x _
      rw [reset_eq]
      split
      · exact le_add_of_nonneg_right (h _)
      · exact le_add_of_nonneg_left (h _)
    _ = _ := by rw [sum_add_distrib,Equiv.sum_comp,two_mul]

theorem reset_image (f g : Bits l → E) (i : Fin l) (b : Bool) :
    dev (f ∘ reset i b) (g ∘ reset i b) ≤ 2 * dev f g :=
  reset_sum i b (fun x => ‖f x - g x‖ ^ 2) fun _ => sq_nonneg _

theorem sweep_to [NeZero l] (f : Bits l → E) (i : Fin l) (b : Bool) :
    dev f (f ∘ reset i b ∘ push (roll l i.val)) ≤
      2 * (flipCost f 0 + 2 * (i.val * hopCost f i.val)) := by
  have e : reset i b ∘ push (roll l i.val) = push (roll l i.val) ∘ reset 0 b := by
    funext x; simp [push_reset,roll_first]
  rw [e,← Function.comp_assoc]
  refine (dev_triangle _ (f ∘ reset 0 b) _).trans ?_
  have h := (reset_image f (f ∘ push (roll l i.val)) 0 b).trans
    (mul_le_mul_of_nonneg_left (sweep f i.val) (by norm_num))
  exact mul_le_mul_of_nonneg_left (add_le_add (reset_cost _ _ _) h) (by norm_num)

theorem bridge [NeZero l] (f g : Bits l → E) (i : Fin l) :
    dev f (g ∘ push (roll l i.val)) ≤
      4*(flipCost f 0 + 2*(i.val * hopCost f i.val)) +
      4*(dev (f ∘ reset i false) (g ∘ reset i false) + flipCost g i) := by
  let p := push (roll l i.val)
  let a := f ∘ reset i false
  let b := g ∘ reset i false
  refine (dev_triangle f (a ∘ p) (g ∘ p)).trans ?_
  have h := sweep_to f i false
  change dev f (a ∘ p) ≤ _ at h
  have h' := (dev_triangle a b g)
  have h'' : dev b g ≤ flipCost g i := (dev_symm b g).trans_le (reset_cost _ _ _)
  rw [dev_reindex]
  change _ ≤ _ + 4*(dev a b + _)
  linarith

def mask (x : Bits l) (k : ℕ) : Perm (Bits l) where
  toFun y i := if i.val < k ∧ x i then !y i else y i
  invFun y i := if i.val < k ∧ x i then !y i else y i
  left_inv y := by funext i; dsimp;split <;> simp
  right_inv y := by funext i; dsimp;split <;> simp

theorem mask_step (x : Bits l) (i : Fin l) :
    mask x (i.val+1) = if x i then (mask x i.val).trans (toggle i) else mask x i.val := by
  apply Equiv.ext; intro y
  funext j
  by_cases e : j = i
  · subst j
    cases h : x i <;> simp [mask,toggle,h]
  have h : j ≤ i ↔ j < i := by omega
  cases hj : x i <;> simp [mask,toggle,hj,Function.update_of_ne e,h]

theorem mask_dev (x : Bits l) (f : Bits l → E) :
    dev f (f ∘ mask x l) ≤ l * ∑ i,flipCost f i := by
  let g (k) := f ∘ mask x k
  have h : g 0 = f := by
    have h' : mask x 0 = Equiv.refl _ := by ext; simp [mask]
    simp [g,h']
  have he := dev_sum (n := l) g
  rw [h] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← Fin.sum_univ_eq_sum_range (fun k => dev (g k) (g (k+1)))]
  apply sum_le_sum; intro i _
  unfold g
  rw [mask_step]
  split
  · exact (dev_reindex _ f (f ∘ toggle i)).le
  · rw [dev_self];exact flip_nn _ _

theorem idle_dev [NormedSpace ℝ E] (f : Bits l → E) :
    dev f (fun _ => mean f) ≤ l * ∑ i, flipCost f i := by
  apply (dev_mean f).trans
  have he : (∑ x,∑ y, ‖f x - f y‖^2) = ∑ z,dev f (f ∘ mask z l) := by
    unfold dev; rw [sum_comm (f := fun z x => ‖f x - (f ∘ mask z l) x‖^2)]
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (mask x l)]
    refine sum_congr rfl fun z _ => ?_
    have eq : mask x l z = mask z l x := by
      funext i
      cases hx : x i <;> cases hz : z i <;> simp [mask,hx,hz]
    rw [eq];rfl
  rw [he,div_le_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := Bits l))),mul_comm _ (Fintype.card (Bits l):ℝ),
    ← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun z _ => mask_dev z f

end JointAreaLaws.Lower.Tape
