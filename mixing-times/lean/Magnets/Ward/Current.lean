import Magnets.Ward.Physical

/-! # Commutators with filtered currents -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}


lemma Expansion.short (E : Expansion X r K) (i : 1 ≤ K) (a b : Axis) (j : 0 < α)
    (p : Lipschitz (α*invs s) f) (q : Packet x s γ g) :
    ‖X a f ◃ₘ X b g‖ ≤ rate K α γ := by
  have w := zero_lt_one.trans_le i
  have y := invs_pos q.positive
  have o := q.height
  have v := E.power a w.le p (by positivity)
  refine (v.pieces (by positivity) (by decide : 0 ≤ 2)
    (E.pieces b q.small q.slope q.pos.le (by decide))).norm.trans ?_
  have t := mul_le_mul_of_nonneg_left (ball_cost x q.positive)
    (show 0 ≤ K^2*α*γ by positivity)
  unfold rate
  linarith only [t,show 0 ≤ K^2*α*γ by positivity]

lemma Expansion.linked (E : Expansion X r K) (i : 1 ≤ K) (a b : Axis) (j : 0 < α)
    (p : Lipschitz (α*invs s) f) (q : Packet x s γ g) :
    Linked (X a f) (X b (star f)) (src X a g) (src X b (star g)) (rate K α γ) := by
  have l := zero_lt_one.trans_le i
  have y := invs_pos q.positive
  have o := q.height
  have v := E.power a l.le p (by positivity)
  have w := E.power b l.le p.starred (by positivity)
  have a₀ := Power.spin_bound Λ a o.le q.size
  have b₀ := Power.spin_bound Λ b o.le q.starred.size
  have m : 0 < K*(α*invs s) := by positivity
  have n := E.pieces a q.small q.slope q.pos.le (by decide : 3 ≤ 7)
  have t := E.pieces b q.starred.small q.starred.slope q.pos.le (by decide : 3 ≤ 7)
  have d : γ*(K*(α*invs s)*(K*(α*invs s)*(K*(ball x s).card*(γ*invs s))))
      ≤ (rate K α γ)^2 := by
    apply le_trans _ (rate_cube i j.le o.le q.positive x)
    linarith only [show 0 ≤ K^3*(ball x s).card*(invs s)^2*α^2*γ^2 by positivity,
      mul_le_mul_of_nonneg_right (invs_le q.positive)
        (show 0 ≤ K^3*(ball x s).card*(invs s)^2*α^2*γ^2 by positivity)]
  exact ⟨(power_triple b₀ w v o m m n).trans d,(power_triple a₀ w v o m m t).trans d,
    (power_triple w v a₀ m m o t).trans (le_trans (le_of_eq (by ring)) d),
    E.short i a a j p q,E.short i b b j p.starred q.starred⟩

theorem Expansion.mild (E : Expansion X r K) (i : 1 ≤ K) (e : Frame a b c z)
    (p : Packet y t γ f) (q : Packet x s γ g) (l : r ≤ s) :
    Mild (src X a (offset f x)) (src X b (star (offset f x)))
      (src X a g) (src X b (star g)) (rate K (2*γ*s*invs t) γ) := by
  have v := p.shift x l q.positive
  have u := invs_pos p.positive
  have w := q.height
  have n := q.positive
  have j : 0 < 2*γ*s*invs t := by positivity
  exact ⟨E.physical i e v q,E.linked i a b j v.slope q,E.opposite i e v q,
    E.short i a b j v.slope q.starred,E.short i b a j v.starred.slope q⟩

end Magnets.Ward
