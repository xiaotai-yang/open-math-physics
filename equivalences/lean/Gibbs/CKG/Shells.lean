import Gibbs.CKG.Locality
import Gibbs.CKG.Support
import Gibbs.Locality.Shells

/-!
# A uniform, exponentially decaying decomposition of the CKG sampler

The interaction table and all spectator sites are retained while the
Hamiltonian is restricted to successively larger balls.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Sample

variable {d : ℕ} (S : Sample d) {Q : Region d}

def embeddedEnergy (u : Q ⊆ S.sites) : Energy S.Space :=
  Energy.ofHermitian (localOp u (total Q S.D))
    (embed_hermitian _ (S.herm.restrict u).total)

lemma embeddedEnergy_mat (u : Q ⊆ S.sites) :
    (S.embeddedEnergy u).mat = localOp u (total Q S.D) := Energy.ofHermitian_mat _ _

lemma embeddedEnergy_full : S.embeddedEnergy (Subset.refl S.sites) = S.energy := by
  unfold embeddedEnergy
  generalize_proofs
  simp only [localOp_id]
  rfl

def atSeed (x : S.sites) (a : Axis) := CKG.single S.energy (onsite S.sites (x,a))

def openSeed (x : S.sites) (a : Axis) (n : ℕ) :=
  CKG.single (S.embeddedEnergy (hood_sub : hood S.sites {x.val} n ⊆ S.sites))
    (onsite S.sites (x,a))

lemma openSeed_support (x : S.sites) (a : Axis) (n : ℕ) :
    ActsOn (hood S.sites {x.val} n) (S.openSeed x a n) :=
  CKG.onsite_local hood_sub _ (S.embeddedEnergy_mat _) x a
    (sub_hood (singleton_subset_iff.mpr x.property) (mem_singleton_self _))

lemma openSeed_full (x : S.sites) (a : Axis) : ∃ n, S.openSeed x a n = S.atSeed x a := by
  obtain ⟨n,k⟩ := hood_all S.sites (singleton_nonempty x.val)
  have q : ∀ (Q : Region d) (u : Q ⊆ S.sites), Q = S.sites → S.embeddedEnergy u = S.energy := by
    rintro Q u rfl
    exact S.embeddedEnergy_full
  exact ⟨n, by rw [openSeed, q _ _ (k n le_rfl), atSeed]⟩

lemma sampler_sum : S.sampler = ∑ x : S.sites, ∑ a : Axis, S.atSeed x a :=
  Fintype.sum_prod_type _

end Gibbs.Sample

namespace Gibbs.CKG

variable {d R : ℕ} {J C c : ℝ}

theorem SeedBound.shells (p : SeedBound d R J C c) (hC : 0 ≤ C) (S : Sample d)
    (hr : RangeOn S.sites S.D R) (hj : Incident S.sites S.D J)
    (x : S.sites) (a : Axis) : Shells (shellCost Modes.seedCost C c) c x (S.atSeed x a) := by
  apply shells_of_approximants (S.openSeed x a) hC Modes.seedCost_pos.le (S.openSeed_support x a)
    (single_norm _ (onsite_norm _ _).le) _ (S.openSeed_full x a)
  intro n
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  let u := (hood_sub : hood S.sites {x.val} n ⊆ S.sites)
  have q (s : ℕ) (e : s+2*R = n) :
      Agrees (hood_sub : hood S.sites {x.val} (s+R) ⊆ S.sites) (total S.sites S.D)
        (StarAlgHom.id ℂ _) (S.embeddedEnergy u).mat := by
    rw [S.embeddedEnergy_mat]
    exact agrees_cut hr u (hood_mono (by omega))
  exact p x a n S.herm hr hj S.energy_mat q A

end Gibbs.CKG
