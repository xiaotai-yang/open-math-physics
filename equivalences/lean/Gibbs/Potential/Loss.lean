import Gibbs.Potential.Average

/-! # Each small neighborhood is charged to a full ball of block centers -/
noncomputable section
open Finset Real
namespace Gibbs.Potential
open Marginals Transport
variable {d R r s m n w : ℕ} {Λ I S U Q T V P B W X Y Z Ω : Region d}
  {ρ ν : State (Bits Λ)} {x y z : Site d} {J a b c u ε δ t η : ℝ}
open Response

def loss (ρ : State (Bits Λ)) (W : Region d) (R w : ℕ) (x : Site d) :=
  missed ρ (patch W R x) (patch W (3*w) x) W

lemma payment (a : ρ.Faithful) (v : W ⊆ Λ) (p : R ≤ w) (k : z ∈ ball x w) :
    loss ρ W R w x ≤ block ρ (patch Λ (2*w) z) W -
      block ρ (patch Λ (2*w) z) (W \ patch W R x) := by
  rw [inside ρ (contains v p k)]
  exact shrink a (subset_inter hood_sub (contains v p k)) (nested _ _ k) v hood_sub

theorem drop (a : ρ.Faithful) (v : W ⊆ Λ) (p : R ≤ w) (k : ball x w ⊆ Ω) :
    loss ρ W R w x ≤ score ρ Ω w W - score ρ Ω w (W \ patch W R x) := by
  rw [score,score,←sub_div,←sum_sub_distrib,le_div_iff₀ (by positivity)]
  let g (z : Site d) := block ρ (patch Λ (2*w) z) W -
      block ρ (patch Λ (2*w) z) (W \ patch W R x)
  calc
    _ = ∑ _z ∈ ball x w, loss ρ W R w x := by
      rw [sum_const,nsmul_eq_mul,ball_card,mul_comm]
      push_cast
      rfl
    _ ≤ ∑ z ∈ ball x w, g z := sum_le_sum fun z h => payment a v p h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg k fun _ _ _ =>
      sub_nonneg.mpr (block_mono a sdiff_subset v _)

end Gibbs.Potential
