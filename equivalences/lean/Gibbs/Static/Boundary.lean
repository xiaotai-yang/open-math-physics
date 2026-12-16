import Gibbs.Tables.Spatial
import Gibbs.Analysis.Absorb

/-!
# Passing to a single radius

The quantitative threshold theorem is a named target, with rate and radius
quantifiers visible. It is never installed as an axiom.
-/
noncomputable section
open Matrix Finset Real
namespace Gibbs
variable {d : ℕ} {F : Family d}

theorem AllSizes.boundary (h : AllSizes F) : Boundary F := by
  obtain ⟨C,c,hC,hc,b⟩ := h
  intro a
  obtain ⟨K,hK,k⟩ := bound_from_card (d := d) hC hc a
  refine ⟨K,c/2,hK,by positivity,?_⟩
  intro r S hS I hi hn hd
  exact (b S hS I hi hn r).relax le_rfl (k r I.card (small_card hd hn))

theorem Boundary.qualitative (h : Boundary F) : Qualitative F := by
  intro a ε he
  obtain ⟨C,c,hC,hc,b⟩ := h a
  obtain ⟨N,k⟩ := exp_eventually_small hC hc he
  exact ⟨N,fun r hr => (b r).relax (k r hr)⟩

/-- Fixing the local data must fix the thresholds before the family is chosen.
The rate may depend on the common witness radius. -/
def OneRadius (d R : ℕ) (J : ℝ) : Prop :=
  ∃ (a r₀ : ℕ) (ε : ℝ), 0 < ε ∧ ∀ r ≥ r₀, ∃ α : ℝ, 0 < α ∧
    ∀ S : Sample d, RangeOn S.sites S.D R → Incident S.sites S.D J →
      BoundaryAt {S} a r ε → CompleteAt S.sampler S.target α

lemma Qualitative.witness (q : Qualitative F) (a r₀ : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ r ≥ r₀, BoundaryAt F a r ε := by
  obtain ⟨N,k⟩ := q a ε he
  exact ⟨max N r₀,le_max_right _ _, k _ (le_max_left _ _)⟩

theorem complete_from_one_radius {R : ℕ} {J : ℝ}
    (one : OneRadius d R J) (h : Bounds F R J) (q : Qualitative F) : CompleteMLSI F := by
  obtain ⟨a,r₀,ε,he,k⟩ := one
  obtain ⟨r,hr,b⟩ := q.witness a r₀ he
  obtain ⟨α,ha,u⟩ := k r hr
  refine ⟨α,ha,fun S hS => u S (h.range S hS) (h.incident S hS) ?_⟩
  exact b.weaken (Set.singleton_subset_iff.mpr hS)

end Gibbs
