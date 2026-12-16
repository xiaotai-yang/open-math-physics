import Gibbs.Parity.Exchange
import Gibbs.Mask.Local

/-! # Product-state evaluation of disjoint matrix tests -/
noncomputable section
open Finset
open scoped Classical symmDiff
namespace Gibbs.Parity
variable {d : ℕ} {Λ X Y U V A B C : Region d} {L : Code Λ} {s t v w : Bits Λ}
local infixl:64 " ⊻ " => combine
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {H P Q Z : Op (Bits Λ)}

lemma reads_diag (u : X ⊆ Λ) (h : Supported X P) : Reads X fun s => P s s := by
  obtain ⟨M,rfl⟩ := Central.support h u
  intro s t g
  have e : selectBits u s = selectBits u t :=
    funext fun i => g ⟨_,u i.property⟩ i.property
  simp only [localOp_entry,e,if_pos (show AgreeOff X s s from fun _ _ => rfl),
    if_pos (show AgreeOff X t t from fun _ _ => rfl)]

lemma off_diagonal (u : X ⊆ Λ) (h : Supported X P) (e : P s t ≠ 0) :
    AgreeOff X s t := by
  obtain ⟨M,rfl⟩ := Central.support h u
  exact Classical.byContradiction fun n => e (by rw [localOp_entry,if_neg n])

lemma entry_product (u : X ⊆ Λ) (v : Y ⊆ Λ) (g : Disjoint X Y) (p : Supported X P)
    (q : Supported Y Q) (s : Bits Λ) : (P*Q) s s = P s s * Q s s := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem s (mem_univ _)]
  intro t _ n
  by_cases a : P s t = 0
  · rw [a,zero_mul]
  by_cases b : Q t s = 0
  · rw [b,mul_zero]
  apply (n _).elim
  funext i
  by_cases m : i.val ∈ X
  · exact off_diagonal v q b i (disjoint_left.mp g m)
  · exact (off_diagonal u p a i m).symm

def view (L : Code Λ) (A : Region d) (P : Op (Bits Λ)) := avg L A fun s => P s s

lemma CanSplit.mul (h : CanSplit L A B X Y) (i : Disjoint A B)
    (u : X ⊆ Λ) (v : Y ⊆ Λ) (g : Disjoint X Y) (p : Supported X P)
    (q : Supported Y Q) : view L (A ∪ B) (P*Q) = view L A P * view L B Q := by
  simp only [view,entry_product u v g p q]
  exact h.factor i (reads_diag u p) (reads_diag v q)

@[simp] lemma view_empty (L : Code Λ) : view L ∅ 1 = 1 := by
  have n : (multiplicity L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (multiplicity_pos L).ne'
  rw [view,avg,div_eq_iff n,one_mul]
  simp [tally,multiplicity]

lemma view_norm (L : Code Λ) (A : Region d) (P : Op (Bits Λ)) : ‖view L A P‖ ≤ ‖P‖ := by
  have n := multiplicity_pos L
  rw [view,avg,norm_div,Complex.norm_of_nonneg n.le,div_le_iff₀ n]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (sum_le_sum (fun s _ => entry_le_norm P s s))
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (fiber_bound L A)) (norm_nonneg _)


end Gibbs.Parity
