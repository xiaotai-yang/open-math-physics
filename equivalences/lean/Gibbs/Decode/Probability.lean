import Gibbs.Decode.Tail

/-! # A finite-volume failure probability for the decoder -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical symmDiff
namespace Gibbs.Decode
local infixl:64 " ⊻ " => combine
variable {d R L n a : ℕ} {Λ A B C S T X Y : Region d}
  {x y z : Site d} {Z : Code Λ} {p : ℝ} {s t u : Bits Λ}

lemma bad_piece (b : ¬Good Z R n s) :
    ∃ C ∈ large Λ R n, C ⊆ Z.read s := by
  unfold Good at b
  push Not at b
  obtain ⟨C,j,t⟩ := b
  exact ⟨C,mem_filter.mpr ⟨parts_sub ((Z.sub s).trans Z.inside) j,t⟩,(mem_parts.mp j).1⟩

def errors (Z : Code Λ) (p : ℝ) (R n : ℕ) :=
  ∑ s with ¬Good Z R n s, price Z p s

lemma union_bound (Z : Code Λ) (o : 0 < p) (u : p ≤ 1) (R n : ℕ) :
    errors Z p R n ≤ (∑ C ∈ large Λ R n, p^C.card) * total Z p := by
  let f (C : Region d) (s : Bits Λ) := if C ⊆ Z.read s then price Z p s else 0
  have h (C : Region d) (s : Bits Λ) : 0 ≤ f C s := by
    unfold f
    split
    · exact (price_pos _ o _).le
    · exact le_rfl
  have a : errors Z p R n ≤ ∑ s, ∑ C ∈ large Λ R n, f C s := by
    rw [errors,sum_filter]
    refine sum_le_sum fun s _ => ?_
    split
    next b =>
      obtain ⟨C,i,j⟩ := bad_piece b
      have e := single_le_sum (f := fun C => f C s) (fun _ _ => h _ _) i
      exact le_trans (le_of_eq (if_pos j).symm) e
    next => exact sum_nonneg fun _ _ => h _ _
  apply a.trans
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro C _
  simpa only [sum_filter,f] using occupation Z o.le u C

theorem reliable (Z : Code Λ) (c : Scale d R L) (o : 0 < p) (u : p ≤ c.q) (n : ℕ) :
    errors Z p R n ≤ (Λ.card * Real.exp (-n : ℝ)) * total Z p :=
  (union_bound Z o (u.trans c.small) R n).trans
    (mul_le_mul_of_nonneg_right (tail c o.le u Λ n) (total_pos Z o).le)


end Gibbs.Decode
