import Magnets.Block.Cone
import Magnets.AxisOrder.Dynamic

/-! # The Hamiltonian commutator in a rotated sign basis -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

open AxisOrder
variable [Nonempty Λ] {m : ℕ} {Δ : Interaction d}


lemma in_band (g : Expands u M) (l : Q ⊆ Λ) (i : X ⊆ Λ) (h : Supported X A)
    (y : 4*(M*X.card) ≤ Q.card) :
    brack (majority Λ Q) (turn u A) * window Λ Q = brack (majority Λ Q) (turn u A) := by
  obtain ⟨Y,_,f,k⟩ := g i h
  exact localized l k ((Nat.mul_le_mul_left 4 f).trans y)

lemma window_ham (g : Expands u M) (l : Q ⊆ Λ) (e : D.mat = total Λ Δ) (r : RangeOn Λ Δ m)
    (y : 4*(M*(2*m+1)^d) ≤ Q.card) :
    brack (frame u D).mat (majority Λ Q) * window Λ Q =
    brack (frame u D).mat (majority Λ Q) := by
  have k : brack (majority Λ Q) (frame u D).mat * window Λ Q =
      brack (majority Λ Q) (frame u D).mat := by
    rw [frame_mat,e,total,map_sum,map_sum,Finset.sum_mul]
    refine sum_congr rfl fun X h => ?_
    have a := mem_supports.mp h
    rw [term_eq a.2]
    by_cases v : Δ X = 0
    · rw [v,map_zero,map_zero,map_zero,Matrix.zero_mul]
    exact in_band g l a.2 (Supported.of_local a.2 _) ((Nat.mul_le_mul_left 4
      (Nat.mul_le_mul_left M (small_card (r X h v) a.1))).trans y)
  rw [show brack (frame u D).mat (majority Λ Q) = -brack (majority Λ Q) (frame u D).mat by
    rw [brack_apply,brack_apply,neg_sub],Matrix.neg_mul,k]

def voteTest (u : Gate (Bits Λ)) (Q : Region d) := turn u⁻¹ (majority Λ Q)

lemma voteTest_norm (u : Gate (Bits Λ)) (Q : Region d) : ‖voteTest u Q‖ ≤ 1 := by
  rw [voteTest,turn_norm]; exact majority_norm _ _

lemma window_size_ham (g : Expands u M) (l : Q ⊆ Λ) (i : I ⊆ Λ)
    (k : Supported I (voteTest u Q)) (e : D.mat = total Λ Δ)
    (r : RangeOn Λ Δ m) (w : Incident Λ Δ J₀) (y : 4*(M*(2*m+1)^d) ≤ Q.card) :
    Barrier.size D (brack D.mat (voteTest u Q)) ≤
      2*(J₀ * I.card) * Barrier.size (frame u D) (window Λ Q) := by
  have v : turn u (brack D.mat (voteTest u Q)) =
      brack (frame u D).mat (majority Λ Q) := by rw [turn_brack,frame_mat,voteTest,turn_undo]
  rw [←size_turn u,v,←window_ham g l e r y]
  apply (Barrier.size_left _ _ _).trans
  refine mul_le_mul_of_nonneg_right ?_ (Barrier.size_nn _ _)
  rw [←v,turn_norm,e]
  exact brack_bound w i k (voteTest_norm _ _)

lemma window_size_seed (g : Expands u M) (l : Q ⊆ Λ) (a : 4*M ≤ Q.card)
    (D : Energy (Bits Λ)) (i : Λ) (j : Axis) :
    Barrier.size D (brack (voteTest u Q) (onsite Λ (i,j))) ≤
      2 * Barrier.size (frame u D) (window Λ Q) := by
  have t := singleton_subset_iff.mpr i.property
  obtain ⟨Y,_,f,k⟩ := g t (Supported.onsite i (mem_singleton_self _) j)
  rw [card_singleton,mul_one] at f
  rw [←size_turn u,turn_brack,voteTest,turn_undo]
  apply (move_size _ l k ((Nat.mul_le_mul_left _ f).trans a)).trans_eq
  rw [turn_norm,onsite_norm,mul_one]

end Chiral
end Magnets
