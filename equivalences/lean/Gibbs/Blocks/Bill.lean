import Gibbs.Blocks.Cover

/-! # The error on long sides and the error near the exceptional points -/
noncomputable section
open Finset Real
namespace Gibbs.Blocks
open Exchange

variable {R s k w n : ℕ} {Λ G X Y : Region 2} {K c : ℝ}
  {B C E M N : Finset (Region 2)} {m L : Finset ℤ}
  {f : Finset (Region 2) → ℂ}

namespace Chart
variable {q : Chart}

def coefficient (a : ℕ) (K : ℝ) := 2*(2*((a:ℝ)*(a*1001)))*K

lemma Fits.cost {a : ℕ} {M₀ : Finset ℤ}
    (e : q.Fits Λ G E m R w) (h : 0 < s) (u : R ≤ s) (v : s ≤ w)
    (t : m ⊆ M₀) (b : B ⊆ E) (x : q.Avoids Λ E B M₀ s) (p : Prices Λ G E R K c f)
    (z : 0 < K) (j : ∀ X ∈ E\B, q.along X ∈ L) (r : m.card ≤ a)
    (g : L.card ≤ a*(1001*n)) :
    ‖f (q.processed E B M₀ s)-f B‖ ≤ coefficient a K * n^1 * exp (-c*s) := by
  apply (e.iterate h u v t b x p (fun X l => labeled (e.mark X (mem_sdiff.mp l).1) (j X l) s)).trans
  rw [address_size]
  have m₀ := (card_image_le (s:=L) (f:=slot s)).trans g
  have w₀ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul r m₀)
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr w₀) zero_le_two) (by positivity))
  unfold coefficient
  push_cast
  exact le_of_eq (by ring)

lemma Fits.coarse_cost {a : ℕ} (e : q.Fits Λ G E m R w) (h : 0 < w) (u : R ≤ w)
    (p : Prices Λ G E R K c f) (z : 0 < K) (j : ∀ X ∈ E, q.along X ∈ L)
    (r : m.card ≤ a) (g : L.card ≤ a*n) :
    ‖f (q.coarse E m w)-f ∅‖ ≤ coefficient a K * n^1 * exp (-c*w) := by
  apply e.cost h u le_rfl (Subset.refl _) (empty_subset E) _ p z
    (fun X l => j X (mem_sdiff.mp l).1) r (g.trans (Nat.mul_le_mul_left _ (by omega)))
  exact fun _ _ _ _ y => (notMem_empty _ y).elim

lemma Fits.fine_cost {a : ℕ} (e : q.Fits Λ G E m R w) (h : 0 < s) (u : R ≤ s) (v : s ≤ w)
    (p : Prices Λ G E R K c f) (z : 0 < K) (r : m.card ≤ a) :
    ‖f (q.fine E m w s)-f (q.coarse E m w)‖ ≤ coefficient a K * w^1 * exp (-c*s) :=
  e.cost h u v original_marks (processed_sub (empty_subset _)) (e.refined h u v) p z
    (fun _ l => in_band (h.trans_le v) (left_over.mp l).2) r
    ((band_size m (h.trans_le v)).trans (Nat.mul_le_mul_right _ r))

end Chart

end Gibbs.Blocks
