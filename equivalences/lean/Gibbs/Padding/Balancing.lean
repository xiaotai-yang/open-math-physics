import Gibbs.Padding.Fields

/-! # Balance each onsite term by its negative on the pair touching the added layer -/
noncomputable section
open Matrix Finset Gibbs.Physical Gibbs.Terminals Gibbs.Noisy
open scoped Matrix.Norms.L2Operator Classical
namespace Gibbs.Padding
variable {k : ℕ} {Λ : Region 2} {x : Site 2} {K δ t : ℝ}
  {r : Bits (ends k)} {A : Finset ↥(ends k)} {v w : ↥(ends k) → ℂ}
def cancel (r : Bits (ends k)) (v : ↥(ends k) → ℂ) (i : ↥(ends k)) : Op (Bits (pair i)) :=
  -localOp (pair_includes i) (matrix r v i)

def balanced (r : Bits (ends k)) (v : ↥(ends k) → ℂ) : Interaction 2 :=
  direct r v + Assembly.make pair (cancel r v)

lemma balanced_total (r : Bits (ends k)) (v : ↥(ends k) → ℂ) :
    total (padded k) (balanced r v) = 0 := by
  rw [balanced,total_add,direct,
    Assembly.retain _ _ (fun i => (site_inside i).trans (inner _)) site_nonempty,
    Assembly.retain _ _ pair_inside (fun i => (site_nonempty i).mono (pair_includes i)),
    ← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  rw [cancel,map_neg,localOp_trans,add_neg_cancel]

lemma cut_total (r : Bits (ends k)) (v : ↥(ends k) → ℂ) :
    total (square k) (balanced r v) = diagonal fun s => Fields.charge (mismatch r) s v := by
  rw [balanced,total_add,Assembly.discard _ _ pair_outside,add_zero,field_total]

lemma balanced_range : RangeOn Λ (balanced r v) 1 :=
  field_range.add (Assembly.finite_range _ _ small_pair _)

lemma balanced_incident (h : 0 ≤ K) (l : ∀ i, ‖v i‖ ≤ K) :
    Incident Λ (balanced r v) (K+(9:ℕ)*K) := by
  apply (field_incident h l).add
  apply Assembly.incident _ _ h _ (pair_count _) _
  intro i
  rw [cancel,norm_neg]
  exact (localOp_norm ..).trans (strength h l _)

end Gibbs.Padding
