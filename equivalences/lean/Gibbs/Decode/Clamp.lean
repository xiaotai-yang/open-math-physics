import Gibbs.Parity.Code
import Gibbs.Polymer.Constants

/-! # A prescribed set of binary defects costs at least its bare penalty -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Polymer
open scoped Classical symmDiff
namespace Gibbs.Decode
local infixl:64 " ⊻ " => combine
variable {d R L n a : ℕ} {Λ A B C S T X Y : Region d}
  {x y z : Site d} {Z : Code Λ} {p : ℝ} {s t u : Bits Λ}

def clamp (Z : Code Λ) (S : Region d) : Code Λ where
  cells := Z.cells
  inside := Z.inside
  read s := Z.read s ∩ S
  sub s := inter_subset_left.trans (Z.sub s)
  plus s t := by
    rw [Z.plus]
    ext i
    by_cases j : i ∈ S <;> simp [mem_symmDiff,j]

def amt (Z : Code Λ) (p : ℝ) (B S T : Region d) :=
  ∑ s ∈ fiber (clamp Z S) B, p ^ (Z.read s ∩ T).card

lemma clamped : s ∈ fiber (clamp Z S) B ↔ Z.read s ∩ S = B := in_fiber

lemma add_clamp (e : x ∉ B) :
    fiber (clamp Z (insert x S)) B =
      (fiber (clamp Z S) B).filter fun s => x ∉ Z.read s := by
  ext s
  rw [mem_filter,clamped,clamped]
  by_cases j : x ∈ Z.read s
  · exact iff_of_false (fun h => e (h ▸ mem_inter.mpr ⟨j,mem_insert_self _ _⟩))
      (fun h => h.2 j)
  · have g : Z.read s ∩ insert x S = Z.read s ∩ S := by
      ext a
      by_cases w : a = x
      · subst a;simp [j]
      · simp [w]
    rw [g,and_iff_left j]

lemma pay_one (e : x ∉ B) (u : x ∉ T) (p : ℝ) :
    amt Z p B S (insert x T) =
      p * amt Z p B S T + (1-p)*amt Z p B (insert x S) T := by
  rw [amt,amt,amt,add_clamp e,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases i : x ∈ Z.read s
  · rw [inter_insert_of_mem i,card_insert_of_notMem (by simp [u]),pow_succ',if_neg (not_not.mpr i),
      mul_zero,_root_.add_zero]
  · rw [inter_insert_of_notMem i,if_pos i,sub_mul,one_mul,add_sub_cancel]


end Gibbs.Decode
