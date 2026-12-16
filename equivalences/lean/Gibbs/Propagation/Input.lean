import Gibbs.Quantum.Additivity
import Gibbs.Static.Cut

/-!
# A low-cost input that matches a chosen marginal

Switch off every term touching F and leave the other terms intact. The new
Gibbs state is maximally mixed on F tensored with a Gibbs state on the
complement. Replacing the first factor costs at most |F| log 2. Switching
back to the original reference costs at most 2J|F|.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
namespace Gibbs

variable {d : ℕ} {Λ F Q : Region d} {J : ℝ}

theorem Exterior.physical (E : Exterior Λ F) (D : Energy (Bits Λ)) :
    ∃ ρ : State (Bits Λ), ∀ A, ρ.mean A = E.value D A := by
  let f := LinearMap.toContinuousLinearMap (leftOp (Bits Λ) (Bath E.m)).toLinearMap
  have u : f 1 = 1 := map_one (leftOp _ _)
  apply state_of_positive ((E.energy D).gibbs.meanMap.comp f)
  · simp [u]
  · exact fun _ hA => (E.energy D).gibbs.mean_nonneg (hA.kronecker PosSemidef.one)

namespace Sample
variable (S : Sample d)

lemma remove_touching (b : Incident S.sites S.D J) (f : F ⊆ S.sites) :
    ‖S.energy.mat -
      localOp (sdiff_subset : S.sites \ F ⊆ S.sites) (total (S.sites \ F) S.D)‖ ≤ J * F.card := by
  have k := supports_mono (sdiff_subset : S.sites \ F ⊆ S.sites)
  rw [energy_mat, total_restrict, total, ← sum_sdiff k, add_sub_cancel_right]
  apply b.norm_sum f _ sdiff_subset
  intro X h hdis
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  obtain ⟨a,c⟩ := mem_supports.mp u
  exact v (mem_supports.mpr ⟨a, subset_sdiff.mpr ⟨c,hdis⟩⟩)

def blank (F : Region d) : Energy (Bits F) :=
  Energy.ofHermitian (0 : Op (Bits F)) isHermitian_zero

@[simp] lemma blank_mat (F : Region d) : (blank F).mat = 0 := Energy.ofHermitian_mat _ _

def reference (f : F ⊆ S.sites) : Energy S.Space :=
  ((blank F).pair (S.piece (sdiff_subset : S.sites \ F ⊆ S.sites))).relabel (split f)

lemma reference_mat (f : F ⊆ S.sites) :
    (S.reference f).mat =
      localOp (sdiff_subset : S.sites \ F ⊆ S.sites) (total (S.sites \ F) S.D) := by
  rw [reference, Energy.relabel_mat, Energy.pair_mat, blank_mat, piece_mat, localOp_complement f]
  simp

def replace (f : F ⊆ S.sites) (ρ : State (Bits F)) : State S.Space :=
  (ρ.prod (S.piece (sdiff_subset : S.sites \ F ⊆ S.sites)).gibbs).relabel (split f)

lemma replace_mean (f : F ⊆ S.sites) (ρ : State (Bits F)) (A : Op (Bits F)) :
    (S.replace f ρ).mean (localOp f A) = ρ.mean A := by
  rw [replace, localOp, onFactor_apply, State.relabel_mean, State.prod_mean,
    State.mean_one, mul_one]

lemma replace_reference (f : F ⊆ S.sites) (ρ : State (Bits F)) :
    (S.replace f ρ).entropy (S.reference f).gibbs = ρ.entropy (blank F).gibbs := by
  rw [replace, reference, Energy.relabel_gibbs, State.relabel_entropy, Energy.entropy_prod_fixed]

theorem replace_cost (b : Incident S.sites S.D J) (f : F ⊆ S.sites)
    (ρ : State (Bits F)) :
    (S.replace f ρ).entropy S.target ≤ (2*J + log 2)*F.card := by
  apply ((S.reference f).entropy_change S.energy _).trans
  rw [replace_reference, reference_mat]
  have k := (blank F).entropy_bound ρ
  rw [card_bits, Nat.cast_pow, Nat.cast_ofNat, log_pow, blank_mat, norm_zero] at k
  linarith [S.remove_touching b f]

/-- The input may come from an external bath with no energy or range bound. -/
theorem cheap_input (b : Incident S.sites S.D J) (f : F ⊆ S.sites)
    (E : Exterior S.sites F) :
    ∃ ρ : State S.Space,
      (∀ A, ρ.mean (localOp f A) = E.value S.energy (localOp f A)) ∧
      ρ.entropy S.target ≤ (2*J + log 2)*F.card := by
  obtain ⟨σ,k⟩ := E.physical S.energy
  obtain ⟨τ,h⟩ := σ.local_marginal f
  exact ⟨S.replace f τ, fun A => (S.replace_mean f τ A).trans ((h A).trans (k _)),
    S.replace_cost b f τ⟩

end Sample
end Gibbs
