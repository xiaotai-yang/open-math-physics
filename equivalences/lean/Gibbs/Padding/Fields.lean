import Gibbs.Padding.Incidence
import Gibbs.Noisy.Obstruction

/-! # Local implementation of complex terminal penalties -/
noncomputable section
open Matrix Finset Gibbs.Physical Gibbs.Terminals Gibbs.Noisy
open scoped Matrix.Norms.L2Operator Classical
namespace Gibbs.Padding
variable {k : ℕ} {Λ : Region 2} {x : Site 2} {K δ t : ℝ}
  {r : Bits (ends k)} {A : Finset ↥(ends k)} {v w : ↥(ends k) → ℂ}
def matrix (r : Bits (ends k)) (v : ↥(ends k) → ℂ) (i : ↥(ends k)) :
    Op (Bits (site i)) := diagonal fun s =>
  v i * if (s ⟨i.val,mem_singleton_self _⟩ ^^ r i) then 1 else 0

def direct (r : Bits (ends k)) (v : ↥(ends k) → ℂ) :=
  Assembly.make site (matrix r v)

lemma strength (h : 0 ≤ δ) (l : ∀ i, ‖v i‖ ≤ δ) (i : ↥(ends k)) :
    ‖matrix r v i‖ ≤ δ := by
  refine norm_diagonal_bound h fun s => ?_
  split
  · simpa using l i
  simpa using h

lemma field_incident (h : 0 ≤ δ) (l : ∀ i, ‖v i‖ ≤ δ) : Incident Λ (direct r v) δ := by
  have e := Assembly.incident _ (matrix r v) h (strength h l) (single_count k) Λ
  rwa [Nat.cast_one,one_mul] at e

lemma field_range : RangeOn Λ (direct r v) 0 :=
  Assembly.finite_range _ _ small _

lemma field_total (r : Bits (ends k)) (v : ↥(ends k) → ℂ) :
    total (square k) (direct r v) = diagonal fun s => Fields.charge (mismatch r) s v := by
  rw [direct,Assembly.retain _ _ site_inside site_nonempty]
  simp only [matrix,localOp_diagonal]
  rw [sum_diagonal]
  rfl

end Gibbs.Padding
