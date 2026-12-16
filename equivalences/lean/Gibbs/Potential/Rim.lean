import Gibbs.Potential.Select
import Gibbs.Transport.Edge

/-! # A clipped square has at most a linear number of interior crossing sites -/
noncomputable section
open Finset Real
namespace Gibbs.Potential
open Marginals Transport
variable {d R r s m n w : ℕ} {Λ I S U Q T V P B W X Y Z Ω : Region d}
  {ρ ν : State (Bits Λ)} {x y z : Site d} {J a b c u ε δ t η : ℝ}
open Response

def rim (Λ : Region 2) (x : Site 2) (w R : ℕ) :=
  patch Λ (2*w) x \ patch Λ (2*w-R) x

lemma rim_edge (Λ : Region 2) (x : Site 2) (p : R ≤ w) :
    Edge Λ (patch Λ (2*w) x) R (rim Λ x w R) := by
  intro y h z k l t
  refine mem_sdiff.mpr ⟨h,fun a => l ?_⟩
  exact near_patch.mpr ⟨k,((near_patch.mp a).2.trans t).mono (by omega)⟩

lemma rim_count (Λ : Region 2) (x : Site 2) (p : R ≤ w) :
    (rim Λ x w R).card ≤ 8*R*(2*w+1) := by
  have h : rim Λ x w R ⊆ ball x (2*w) \ ball x (2*w-R) := by
    intro y g
    obtain ⟨k,t⟩ := mem_sdiff.mp g
    obtain ⟨i,n⟩ := near_patch.mp k
    exact mem_sdiff.mpr ⟨mem_ball.mpr n,fun m => t (near_patch.mpr ⟨i,mem_ball.mp m⟩)⟩
  have g : ball x (2*w-R) ⊆ ball x (2*w) :=
    fun _ h => mem_ball.mpr ((mem_ball.mp h).mono (by omega))
  apply (card_le_card h).trans
  rw [card_sdiff_of_subset g,ball_card,ball_card,tsub_le_iff_right]
  generalize e : 2*w-R = k
  have t : 2*w = k + R := by omega
  rw [show 2*(2*w)+1 = 2*(k+R)+1 by omega,t]
  nlinarith

end Gibbs.Potential
