import Gibbs.Small.DefectBound
import Gibbs.Locality.Supported
import Gibbs.Tables.Spatial

/-!
# Exponential relaxation of tests on arbitrary supports

The factor multiplying the exponential is proportional to the size of the
test, even for disconnected sets. The initial state can be arbitrary.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {d : ℕ} {Λ I : Region d} {S : Sample d} {a B t : ℝ}

lemma oscillation_bound (ρ σ : State (Bits Λ)) (A : Op (Bits Λ)) :
    ‖ρ.mean A - σ.mean A‖ ≤ 2 * ∑ x ∈ Λ, ‖osc Λ x A‖ := by
  obtain ⟨C,hC,k⟩ := central_approximation (Subset.refl Λ) A
  have u : Supported ∅ C := fun x hx => hC x (mem_sdiff.mp hx).1
  obtain ⟨z,rfl⟩ := u.scalar
  have e : ρ.mean A - σ.mean A = ρ.mean (A - z • 1) - σ.mean (A - z • 1) := by
    simp
  rw [e, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((ρ.mean_bound _).trans k) ((σ.mean_bound _).trans k))

lemma SmallDefect.damp (p : SmallDefect S a) (h : I.Nonempty) (u : I ⊆ S.sites)
    (O : Op (Bits I)) (ht : 0 ≤ t) :
    Localized a h (8*‖O‖*exp (-(CKG.rate/2)*t)) (flow S.sampler t (localOp u O)) := by
  intro i hi
  have z := @damped_speed (Op S.Space) _ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ _) _
    S.sites (decay a h) (fun i _ => decay_pos a h i) (osc S.sites)
    (fun i hi => osc_norm i hi) S.sampler S.rest (fun i _ => S.rest_bound i)
    CKG.rate CKG.rate_pos (fun A c hc r => p h A c hc r) (localOp u O)
    (2*‖O‖) (by positivity) (localized_initial a h u O) t ht i hi
  exact z.trans (le_of_eq (by ring))

/-- A stronger mixing estimate in which volume is replaced by test size. -/
def Relaxes (S : Sample d) (K b : ℝ) :=
  ∀ (I : Region d) (h : I ⊆ S.sites), I.Nonempty → ∀ t : ℝ, 0 ≤ t →
    ∀ (ρ : State S.Space) (A : Op (Bits I)), ‖ρ.mean (flow S.sampler t (localOp h A)) -
      S.target.mean (localOp h A)‖ ≤ K * I.card * exp (-b*t) * ‖A‖

theorem small_relaxes (d R : ℕ) :
    ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧ ∀ S : Sample d, RangeOn S.sites S.D R →
      Incident S.sites S.D δ → Relaxes S K (CKG.rate/2) := by
  obtain ⟨a,δ,ha,hδ,g⟩ := small_defect d R
  obtain ⟨C,hC,k⟩ := decay_sum d ha
  refine ⟨δ,1+16*C,hδ,by linarith,?_⟩
  intro S hr hj I u h t ht ρ A
  have m := SmallDefect.damp (g S hr hj) h u A ht
  rw [← flow_stationary _ S.stationary t]
  apply (oscillation_bound _ _ _).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum m) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (k h S.sites)
    (by positivity : 0 ≤ 8 * ‖A‖ * exp (-(CKG.rate/2)*t))) (by norm_num : (0:ℝ) ≤ 2)).trans
  linarith [show 0 ≤ (I.card:ℝ) * exp (-(CKG.rate/2)*t) * ‖A‖ by positivity]

end Gibbs
