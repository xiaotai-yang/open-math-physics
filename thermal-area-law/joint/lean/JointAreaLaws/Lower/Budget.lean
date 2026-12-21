import JointAreaLaws.Lower.Commands

/-!
Charge the analytical comparison costs to the command graph. A bit reset
can identify two bit strings. No counting factor depends on the length.
-/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Finset Equiv

theorem sum_embed {I J : Type} {s : Finset I} {t : Finset J} {f : I → ℝ} {g : J → ℝ}
    (p : I → J) (hg : ∀ j, 0 ≤ g j)
    (hm : ∀ i ∈ s, p i ∈ t) (hi : Set.InjOn p s) (he : ∀ i ∈ s, f i ≤ g (p i)) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, g j := by
  classical
  apply (sum_le_sum he).trans
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm) (fun j _ _ => hg j)

namespace Cmd
variable {m : ℕ} [NeZero m] {E : Type} [NormedAddCommGroup E]
  (a : Access) (U : E → E) (V : Clock m → E)

def edge (c : Clock m) (g : Cmd m) :=
  ‖V c - (if twist c g then U else id) (V (act a c g))‖^2

def bill (c : Clock m) := ∑ g, edge a U V c g
def phaseBill (p : Phase m) := ∑ x, bill a U V (p,x)
def budget := ∑ c ∈ sector a m,bill a U V c

theorem edge_nn (c : Clock m) (g : Cmd m) : 0 ≤ edge a U V c g := sq_nonneg _
theorem bill_nn (c : Clock m) : 0 ≤ bill a U V c := sum_nonneg fun _ _ => edge_nn _ _ _ _ _
theorem phaseBill_nn (p : Phase m) : 0 ≤ phaseBill a U V p := sum_nonneg fun _ _ => bill_nn _ _ _ _
theorem budget_nn : 0 ≤ budget a U V := sum_nonneg fun _ _ => bill_nn _ _ _ _

theorem bill_le (c : Clock m) (g : Cmd m) : edge a U V c g ≤ bill a U V c :=
  single_le_sum (fun i _ => edge_nn _ _ _ _ i) (mem_univ g)

theorem phaseBill_le {p : Phase m} (hp : reach p ≤ a.cap m) : phaseBill a U V p ≤ budget a U V :=
  sum_embed (fun x => (p,x)) (bill_nn _ _ _) (fun _ _ => mem_filter.mpr ⟨mem_univ _,hp⟩)
    (fun _ _ _ _ h => congrArg Prod.snd h) (fun _ _ => le_rfl)

theorem phaseBill_sum {I : Type} (s : Finset I) (p : I → Phase m)
    (hp : ∀ i ∈ s, reach (p i) ≤ a.cap m) (hi : Set.InjOn p s) :
    ∑ i ∈ s,phaseBill a U V (p i) ≤ budget a U V := by
  unfold phaseBill
  rw [← sum_product']
  exact sum_embed (fun ix => (p ix.1,ix.2)) (bill_nn _ _ _)
    (fun _ h => mem_filter.mpr ⟨mem_univ _,hp _ (mem_product.mp h).1⟩)
    (fun _ h _ k he => Prod.ext (hi (mem_product.mp h).1 (mem_product.mp k).1
      (congrArg Prod.fst he)) (congrArg (fun z : Clock m => z.2) he)) (fun _ _ => le_rfl)

theorem reset_bill (p : Phase m) (g : Cmd m) (j : Fin (2*m)) (b : Bool) :
    ∑ x,edge a U V (p,reset j b x) g ≤ 2*phaseBill a U V p := by
  apply (reset_sum j b (fun x => edge a U V (p,x) g) (fun x => edge_nn _ _ _ _ _)).trans
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => bill_le _ _ _ _ _) (by norm_num)

theorem flip_bill (p : Phase m) (i : Fin (2*m)) (h : i.val = 0 ∨ reach p ≤ i.val) :
    flipCost (fun x => V (p,x)) i ≤ phaseBill a U V p := by
  apply sum_le_sum
  intro x _
  apply le_trans _ (bill_le a U V (p,x) (.flip i))
  simp only [edge,act,twist,if_pos h,Bool.false_eq_true,if_false,id_eq,Function.comp_apply,le_refl]

theorem effort_bill {r : ℕ} (p : Phase m) (hr : r+1 ≤ reach p) :
    effort (fun x => V (p,x)) r ≤ 2*phaseBill a U V p := by
  rw [effort,two_mul (phaseBill a U V p)]
  refine add_le_add (flip_bill a U V p _ (Or.inl rfl)) ?_
  rw [hopCost]
  simp only [dev]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have h := reach_le p
  apply sum_embed (fun i => Cmd.hop (index (2*m) i)) (edge_nn _ _ _ _) (fun _ _ => mem_univ _)
  · intro i hi j hj he
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    have he' := congrArg Fin.val (Cmd.hop.inj he)
    rwa [index_val (by omega : i < 2*m),index_val (by omega : j < 2*m)] at he'
  · intro i hi
    have h₁ := mem_range.mp hi
    simp only [edge,twist,act,index_val (by omega : i < 2*m),if_pos (by omega : i+1 < reach p),
      Bool.false_eq_true,if_false,id_eq,Function.comp_apply,le_refl]

theorem idle_bill : (∑ i,flipCost (prep V 0) i) ≤ phaseBill a U V (arm 0) := by
  unfold flipCost dev
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  apply sum_embed Cmd.flip (edge_nn _ _ _ _) (fun _ _ => mem_univ _)
    (fun _ _ _ _ he => Cmd.flip.inj he)
  intro i _
  simp only [edge,twist,act,prep,reach_arm (Nat.zero_le _),Nat.zero_le,or_true,if_true,
    Bool.false_eq_true,if_false,id_eq,Function.comp_apply,le_refl]

theorem step_bill {i : ℕ} (hi : i < a.cap m) :
    dev (prep V (i+1) ∘ reset (index (2*m) i) false)
      (prep V i ∘ reset (index (2*m) i) false) ≤ 2*phaseBill a U V (arm (i+1)) := by
  have h := index_val (hi.trans_le a.bound)
  refine le_trans ?_ (reset_bill a U V _ (.step (index (2*m) i)) (index (2*m) i) false)
  apply sum_le_sum
  intro x _
  simp only [edge,twist,act,advance,reset,Function.update_self,h,hi,and_self,if_true,
    swap_apply_right,Bool.false_eq_true,if_false,id_eq,prep,Function.comp_apply,le_refl]

theorem advance_bill {i : ℕ} (hi : i < a.cap m) :
    advanceCost (prep V) i ≤ 4*phaseBill a U V (arm (i+1)) + phaseBill a U V (arm i) := by
  have h := hi.trans_le a.bound
  have h₁ := effort_bill a U V (arm (i+1)) (le_of_eq (reach_arm h).symm)
  have h₂ := flip_bill a U V (arm i) (index (2*m) i)
    (Or.inr (by rw [reach_arm h.le,index_val h]))
  have h₃ := step_bill a U V hi
  unfold advanceCost prep at *
  linarith

end Cmd
end JointAreaLaws.Lower.Tape
