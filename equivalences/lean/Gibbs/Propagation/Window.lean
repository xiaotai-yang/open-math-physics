import Gibbs.Propagation.Input

/-!
# Comparing an exterior state with a sampler on one window

Only equality of the input marginal on the buffer is needed. We isolate the
operator truncation error from the change of expectation in the exterior
Gibbs state. The first is charged twice and the second once.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {d : ℕ} {S T : Sample d} {I : Region d} {r : ℕ}

structure Window (S T : Sample d) (I : Region d) (r : ℕ) : Prop where
  inside : T.sites ⊆ S.sites
  same : T.D = S.D
  include_test : I ⊆ S.sites
  cover : hood S.sites I r ⊆ T.sites

namespace Window

def full (r : ℕ) (i : I ⊆ S.sites) : Window S S I r :=
  ⟨Subset.refl _,rfl,i,hood_sub⟩

variable (w : Window S T I r)
include w

lemma test_sub : I ⊆ T.sites := (sub_hood w.include_test).trans w.cover

lemma clipped : hood T.sites I r = hood S.sites I r := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a,k⟩ := mem_hood.mp hx
    exact mem_hood.mpr ⟨w.inside a,k⟩
  · intro x hx
    exact mem_hood.mpr ⟨w.cover hx,(mem_hood.mp hx).2⟩

def Matches (E : Exterior S.sites (hood S.sites I r)) (ρ : State T.Space) : Prop :=
  ∀ A, ρ.mean (localOp w.cover A) = E.value S.energy (localOp hood_sub A)

lemma exists_input (E : Exterior S.sites (hood S.sites I r)) :
    ∃ ρ : State T.Space, w.Matches E ρ := by
  obtain ⟨σ,p⟩ := E.physical S.energy
  obtain ⟨ρ,h⟩ := σ.local_marginal w.inside
  refine ⟨ρ,fun A => ?_⟩
  rw [h, localOp_trans, p]

def orbit (t : ℝ) (A : Op (Bits I)) := flow T.sampler t (localOp w.test_sub A)

/-- At time t, tests on I can be approximated on the buffer. -/
def Truncates (t δ : ℝ) : Prop :=
  ∀ A : Op (Bits I), ∃ B : Op (Bits (hood S.sites I r)),
    ‖w.orbit t A - localOp w.cover B‖ ≤ δ * ‖A‖

/-- Small motion of the actual exterior Gibbs state, evaluated on the window. -/
def Motion (t δ : ℝ) : Prop :=
  ∀ (E : Exterior S.sites (hood S.sites I r)) (A : Op (Bits I)),
    ‖E.value S.energy (localOp w.inside (w.orbit t A)) -
      E.value S.energy (localOp w.include_test A)‖ ≤ δ * ‖A‖

def Tracks (t δ : ℝ) : Prop :=
  ∀ (E : Exterior S.sites (hood S.sites I r)) (ρ : State T.Space), w.Matches E ρ →
    ∀ A : Op (Bits I), ‖ρ.mean (w.orbit t A) -
      E.value S.energy (localOp w.include_test A)‖ ≤ δ * ‖A‖

lemma tracks_of_estimates {t u v : ℝ} (p : w.Truncates t u) (q : w.Motion t v) :
    w.Tracks t (2*u+v) := by
  intro E ρ h A
  obtain ⟨B,hB⟩ := p A
  obtain ⟨σ,k⟩ := E.physical S.energy
  have a : ρ.mean (localOp w.cover B) = σ.mean (localOp w.inside (localOp w.cover B)) := by
    rw [h B, localOp_trans, k]
  have b : ‖ρ.mean (w.orbit t A) - ρ.mean (localOp w.cover B)‖ ≤ u * ‖A‖ := by
    rw [← State.mean_diff]
    exact (ρ.mean_bound _).trans hB
  have z : ‖ρ.mean (localOp w.cover B) -
      E.value S.energy (localOp w.inside (w.orbit t A))‖ ≤ u * ‖A‖ := by
    rw [a, ← k, norm_sub_rev, ← State.mean_diff, ← map_sub]
    exact (σ.mean_bound _).trans ((localOp_norm _ _).trans hB)
  rw [add_mul, mul_assoc, two_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (E.value S.energy (localOp w.inside (w.orbit t A))) _).trans
  exact add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (ρ.mean (localOp w.cover B)) _).trans
    (add_le_add b z)) (q E A)

end Window

/-- This is the locality statement needed by both directions of the proof.
It is an explicit analytic target, independent of any mixing or gap hypothesis. -/
def Propagates (F : Family d) : Prop :=
  ∃ κ C c : ℝ, 0 < κ ∧ 0 < C ∧ 0 < c ∧
    ∀ S ∈ F, ∀ (T : Sample d) (I : Region d) (r : ℕ) (w : Window S T I r),
      I.Nonempty → w.Tracks (κ*r) (C * I.card * exp (-c*r))

end Gibbs
