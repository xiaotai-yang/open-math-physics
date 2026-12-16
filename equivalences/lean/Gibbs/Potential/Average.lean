import Gibbs.Potential.Monotone
import Gibbs.Response.Patches

/-! # Information summed over overlapping blocks -/
noncomputable section
open Finset Real
namespace Gibbs.Potential
open Marginals Transport
variable {d R r s m n w : ℕ} {Λ I S U Q T V P B W X Y Z Ω : Region d}
  {ρ ν : State (Bits Λ)} {x y z : Site d} {J a b c u ε δ t η : ℝ}
open Response

def score (ρ : State (Bits Λ)) (Ω : Region d) (w : ℕ) (W : Region d) :=
  (∑ z ∈ Ω, block ρ (patch Λ (2*w) z) W) / (2*(w:ℝ)+1)^d

lemma nonneg (v : ρ.Faithful) (p : W ⊆ Λ) (Ω : Region d) (w : ℕ) :
    0 ≤ score ρ Ω w W := div_nonneg
  (sum_nonneg fun _ _ => block_nonneg v p _) (by positivity)

lemma mono (v : ρ.Faithful) (p : V ⊆ W) (q : W ⊆ Λ) (Ω : Region d) (w : ℕ) :
    score ρ Ω w V ≤ score ρ Ω w W :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => block_mono v p q _) (by positivity)

lemma contains (v : W ⊆ Λ) (p : R ≤ w) (k : z ∈ ball x w) :
    patch W R x ⊆ patch Λ (2*w) z := by
  intro y h
  obtain ⟨b,u⟩ := near_patch.mp h
  exact near_patch.mpr ⟨v b,((mem_ball.mp k).symm.trans u).mono (by omega)⟩

lemma nested (W Λ : Region d) (k : z ∈ ball x w) :
    W ∩ patch Λ (2*w) z ⊆ patch W (3*w) x := by
  intro y h
  obtain ⟨b,u⟩ := mem_inter.mp h
  exact near_patch.mpr ⟨b,((mem_ball.mp k).trans (near_patch.mp u).2).mono (by omega)⟩

end Gibbs.Potential
