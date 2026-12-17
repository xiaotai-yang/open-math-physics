import Magnets.AxisOrder.Majority
import Magnets.Barrier.Slow

/-! # The cost of a small-support flip is paid only in the balanced window -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open scoped ComplexOrder
namespace AxisOrder
variable {E' I L : Finset (Edge d)} {K g h u₀ q : ℝ}
  {i j : Λ} {A B U V : Op (Bits Λ)}

variable [Nonempty Λ]

variable {D : Energy (Bits Λ)} {r : Anisotropy} {a : Site d} {n : ℕ} {Q : Region d}

variable {s s' : Bits Λ} {W : Region d} {ε : ℝ}
open Contour

def window (Λ : Region d) [Nonempty Λ] (Q : Region d) : Op (Bits Λ) :=
  diagonal fun s => if balanced Q (spin s) then 1 else 0

def centralMass (D : Energy (Bits Λ)) (Q : Region d) :=
  ∑ s, if balanced Q (spin s) then law D s else 0

lemma window_size (D : Energy (Bits Λ)) (Q : Region d) :
    Barrier.size D (window Λ Q) ^ 2 = centralMass D Q := by
  rw [Barrier.size_sq,window,diagonal_conjTranspose,diagonal_mul_diagonal,
    State.mean,trace,Complex.re_sum]
  apply sum_congr rfl
  intro s _
  rw [diag_apply,mul_diagonal,Pi.star_apply]
  split <;> simp [law]

lemma majority_spread (D : Energy (Bits Λ)) (Q : Region d) :
    1 - centralMass D Q ≤ (D.gibbs.mean ((majority Λ Q)ᴴ * majority Λ Q)).re := by
  rw [majority,diagonal_conjTranspose,diagonal_mul_diagonal,State.mean,trace,Complex.re_sum,
    ←law_one D,centralMass,←sum_sub_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [diag_apply,mul_diagonal,Pi.star_apply]
  have p := law_pos D s
  have k := total_sides Q (spin s) false
  rw [Bool.not_false] at k
  by_cases e : balanced Q (spin s)
  · rw [if_pos e,sub_self]
    unfold vote
    split_ifs <;> simp [law] at p ⊢ <;> exact p
  rw [if_neg e,sub_zero]
  unfold balanced minority at e
  unfold vote
  split_ifs <;> first | omega | simp [law]

lemma localized (l : Q ⊆ Λ) (h : Supported W A) (u : 4*W.card ≤ Q.card) :
    brack (majority Λ Q) A * window Λ Q = brack (majority Λ Q) A := by
  ext s' s : 1
  rw [window,mul_diagonal]
  by_cases k : balanced Q (spin s)
  · rw [if_pos k,mul_one]
  rw [if_neg k,mul_zero,brack_apply,sub_apply,majority,diagonal_mul,mul_diagonal]
  by_cases y : A s' s = 0
  · simp [y]
  have j : AgreeOff W s' s := by
    intro i p
    exact Classical.byContradiction fun o => y ((h i (mem_sdiff.mpr ⟨i.property,p⟩)).zero _ _ o)
  rw [vote_step l j u k,mul_comm,sub_self]

lemma move_size (D : Energy (Bits Λ)) (l : Q ⊆ Λ) (h : Supported W A)
    (u : 4*W.card ≤ Q.card) :
    Barrier.size D (brack (majority Λ Q) A) ≤ 2 * ‖A‖ * Barrier.size D (window Λ Q) := by
  rw [←localized l h u]
  exact (Barrier.size_left _ _ _).trans
    (mul_le_mul_of_nonneg_right (SpatialGradient.simple (majority_norm _ _) _) (Barrier.size_nn _ _))

end AxisOrder
end Magnets
