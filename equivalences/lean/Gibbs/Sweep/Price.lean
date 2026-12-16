import Gibbs.Sweep.Discrepancy

/-! # Paying for all crossing terms at a prescribed linear rate -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
variable {f : Site 2 → ℝ} {τ : ℝ}
open Recovery

def rate (R : ℕ) (J B : ℝ) := 2*(piecesPerTerm 2 R * J * (4*B+1) + 6*J)

lemma price_bound (g : 0 ≤ J) (u : 0 ≤ τ)
    (k : (V.card:ℝ) ≤ (4*B+1)*r) (h : (D.card:ℝ) ≤ 3*τ*r) :
    2 * Transport.price 2 R J τ V D ≤ rate R J B * τ * r := by
  have e := pieces_pos 2 R
  calc
    _ ≤ 2*(piecesPerTerm 2 R * τ * (J*((4*B+1)*r)) + 2 * (J*(3*τ*r))) := by
      rw [Transport.price]
      gcongr
    _ = _ := by rw [rate];ring

lemma accuracy (R : ℕ) (h : 0 ≤ J) (u : 0 < B) (g : 0 < ε) :
    ∃ τ, 0 < τ ∧ τ ≤ 1 ∧ rate R J B * τ ≤ ε / 2 := by
  have k : 0 ≤ rate R J B := by
    have := pieces_pos 2 R
    unfold rate
    positivity
  let a := ε / 2 / (1 + rate R J B)
  have l : 0 < a := by unfold a;positivity
  refine ⟨min 1 a,by positivity,min_le_left _ _,?_⟩
  apply (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) a) k).trans
  apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) l.le).trans
  exact (mul_div_cancel₀ _ (by positivity : 1 + rate R J B ≠ 0)).le

end Gibbs.Sweep
