import Magnets.Pressure.Aggregate

/-! # Choose the tilt first, then the patch spacing -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {X Y Z : Doubled Λ}
open Gibbs.Response
variable {I : Region 2} {o z₀ : Site 2} {D : Energy (Bits Λ)} {α β J : ℝ} {R : ℕ}

lemma far_enough (k : 0 < a) (C : ℝ) (w : 0 < t) :
    ∃ n : ℕ, C * exp (-a*n) ≤ t^2 := by
  obtain ⟨n,y⟩ := exists_nat_gt (C/t^2/a)
  rw [div_lt_iff₀' k] at y
  refine ⟨n,?_⟩
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm]
  apply (div_le_iff₀ (sq_pos_of_pos w)).mp
  exact y.le.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

theorem choose (p : 0 < δ) (k : 0 < a) (ℓ : ℕ) (w : 0 < u) :
    ∃ (t : ℝ) (n : ℕ), 0 < t ∧ Scale δ a t ℓ n ∧ size ℓ * (9*t) ≤ u^2 := by
  let t := min (min 1 (width δ (area ℓ)/2)) (u^2/(9*size ℓ))
  have b := size_pos ℓ
  have z := width_pos p (area ℓ)
  have q : 0 < t := by unfold t;positivity
  obtain ⟨n,f⟩ := far_enough k (2*area ℓ) q
  have e : t ≤ min 1 (width δ (area ℓ)/2) := min_le_left _ _
  have y : t ≤ u^2/(9*size ℓ) := min_le_right _ _
  refine ⟨t,n,q,⟨p,?_,?_,f⟩,?_⟩
  · rw [abs_of_pos q];exact e.trans (min_le_left _ _)
  · rw [abs_of_pos q]
    linarith only [e.trans (min_le_right _ _)]
  · linarith only [(le_div_iff₀ (by positivity : 0 < 9*size ℓ)).mp y]

end Magnets.Lee.Flow
