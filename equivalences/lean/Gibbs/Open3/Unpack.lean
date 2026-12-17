import Gibbs.Open3.Exceptional

/-! # The full sum over both scales at complex coefficients -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d n T r : ℕ} {S : Slab d} {Λ A B E F P C X Y : Region d}
  {x y z : Site d} {Q : Bath.Index d}
namespace Slab

open Bath
variable {H J : Bath S.sites} {M N : Sensor S.sites} {U : ListOf d}
  {τ : Site d → ℝ} {g g' : Gas.Parameters d 50 480} {K W : ℝ}

open Real
variable {e : Economy d} {b : ℝ}

namespace Tracks
variable (a : Tracks S E e.T H.n H.paths C)
include a

lemma pay (z : H.code = S.checks E) (h : e.Admits H M)
    (pos : ∀ x ∈ C, 0 ≤ τ x)
    (bound : ∀ x ∈ C, S.interior e.T H.n x →
      H.response M (S.sheet 1) (S.tube e.T H.n x) ≤ τ x)
    (i : U ⊆ H.objects) (j : Packed (Polymer.grid id 50) U) :
    ∑ Q ∈ book S.sites, H.entry M Q U ≤
      ((∑ x ∈ C, τ x) + 3) + e.K/2 * (flat U).card := by
  refine (a.estimate z h.simple h.regular h.gas h.fast h.box.tails e.toll
    i j pos bound).trans ?_
  have k : 2*e.W ≤ e.K/2 := by linarith [e.margin]
  linarith [mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α := ℝ) (flat U).card)]

theorem sum_upper (z : H.code = S.checks E) (h : e.Admits H M)
    (pos : ∀ x ∈ C, 0 ≤ τ x)
    (bound : ∀ x ∈ C, S.interior e.T H.n x →
      H.response M (S.sheet 1) (S.tube e.T H.n x) ≤ τ x)
    (u : H.code.cells ⊆ H.allowedSites ∪ F) (p : H.Priced F e.K b) :
    ‖H.sum M‖ ≤ ‖H.small M ∅‖ * exp ((∑ x ∈ C, τ x) + (b+1) * F.card + 4) := by
  have k := series_upper (fun _ _ => (exp_pos _).le) (h.box.with_side u)
    (w := fun V => H.cost V * H.small M V)
    (fun _ i => term_cost p h.regular h.simple h.gas (fun _ => a.pay z h pos bound) i)
  simp only [cost_empty,one_mul] at k
  refine k.trans_eq ?_
  congr 2
  ring

theorem sum_lower (z : H.code = S.checks E) (h : e.Admits H M)
    (bound : ∀ x ∈ C, S.interior e.T H.n x →
      H.response M (S.sheet 1) (S.tube e.T H.n x) ≤ 0)
    (u : H.code.cells ⊆ H.allowedSites)
    (p : ∀ x ∈ H.code.cells, ‖H.price x‖ ≤ exp (-e.K)) :
    ‖H.small M ∅‖ * exp (-1) ≤ ‖H.sum M‖ := by
  have k := series_lower (fun _ _ => (exp_pos _).le) (h.box.without_side u)
    (w := fun V => H.cost V * H.small M V)
  simp only [cost_empty,one_mul] at k
  apply k
  intro V i
  have q := term_cost (ordinary_price p) h.regular h.simple h.gas
    (fun _ => a.pay z h (τ := fun _ => 0) (fun _ _ => le_rfl) bound) i
  simpa [priceAt] using q

end Tracks
end Slab
end Gibbs.Open3
