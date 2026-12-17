import Magnets.AxisOrder.Barrier

/-! # The sign of the majority is unchanged by a small local move away from balance -/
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

def vote (Q : Region d) (s : Bits Λ) : ℂ :=
  if 2*(side Q (spin s) false).card < Q.card then 1
  else if 2*(side Q (spin s) true).card < Q.card then -1 else 0

def majority (Λ : Region d) [Nonempty Λ] (Q : Region d) : Op (Bits Λ) := diagonal (vote Q)

lemma vote_norm (s : Bits Λ) (Q : Region d) : ‖vote Q s‖ ≤ 1 := by
  unfold vote
  split_ifs <;> simp

lemma majority_norm (Λ : Region d) [Nonempty Λ] (Q : Region d) : ‖majority Λ Q‖ ≤ 1 := by
  rw [majority,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun _ => vote_norm _ _

lemma vote_local (h : ∀ x ∈ Q, spin s x = spin s' x) :
    vote Q s = vote Q s' := by
  have e (z) : side Q (spin s) z = side Q (spin s') z :=
    filter_congr fun x hx => by rw [h x hx]
  rw [vote,vote,e,e]

lemma majority_supported (h : Q ⊆ Λ) : Supported Q (majority Λ Q) := by
  intro i m
  constructor
  · have g (s : Bits Λ) : vote Q (flipBit i s) = vote Q s := by
      apply vote_local
      intro x w
      exact flip_there (by rw [pt_val (h w)]
                           exact fun e => (mem_sdiff.mp m).2 (e ▸ w)) _
    unfold Commute SemiconjBy
    ext s t : 1
    rw [majority,diagonal_mul,mul_diagonal,onsite_x]
    by_cases j : t = flipBit i s
    · subst t;simp [g]
    simp [j]
  unfold Commute SemiconjBy
  rw [majority,onsite_z,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1;funext;exact mul_comm _ _

lemma vote_step (b : Q ⊆ Λ) (h : AgreeOff W s' s) (u : 4*W.card ≤ Q.card)
    (k : ¬balanced Q (spin s)) : vote Q s' = vote Q s := by
  have e (z) : (side Q (spin s') z).card ≤ (side Q (spin s) z).card + W.card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro x r
    obtain ⟨y,v⟩ := mem_filter.mp r
    by_cases w : x ∈ W
    · exact mem_union_right _ w
    have j : spin s' x = spin s x := h (pt Λ x) (by rw [pt_val (b y)];exact w)
    exact mem_union_left _ (mem_filter.mpr ⟨y,j ▸ v⟩)
  have f := total_sides Q (spin s') false
  have g := total_sides Q (spin s) false
  simp only [Bool.not_false] at f g
  unfold balanced minority at k
  have l := e true
  have r := e false
  unfold vote
  split_ifs <;> first | rfl | omega

end AxisOrder
end Magnets
