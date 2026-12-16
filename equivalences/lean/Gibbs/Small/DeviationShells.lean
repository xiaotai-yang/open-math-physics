import Gibbs.Small.SeedDeviation
import Gibbs.CKG.Speed

/-!
# Shells of the deviation from an uncoupled generator

Take the smaller of the Lipschitz bound and the real-time locality bound.
Giving up half the spatial rate makes the prefactor uniformly small as well.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {d R : ℕ} {Λ : Region d} {D : Interaction d} {ε J K : ℝ}

lemma Incident.mono (h : Incident Λ D J) (p : J ≤ K) : Incident Λ D K :=
  fun x hx => (h x hx).trans p

lemma half_decay {q M c : ℝ} (hM : 0 ≤ M) (p : 0 ≤ ε) (n : ℕ)
    (h : q ≤ M * ε^2) (k : q ≤ M * exp (-(2*c)*n)) : q ≤ M * ε * exp (-c*n) := by
  rcases le_total ε (exp (-c*n)) with e|e
  · exact h.trans (by rw [sq, ← mul_assoc]; gcongr)
  · rw [show -(2*c)*(n:ℝ) = -c*n + -c*n by ring, exp_add, ← mul_assoc] at k
    exact k.trans (by gcongr)

namespace Sample

variable (S : Sample d) (x : S.sites) (a : Axis)

def idleSeed := CKG.single (CKG.flat S.Space) (onsite S.sites (x,a))
def deviation := S.atSeed x a - S.idleSeed x a

lemma idle_support : ActsOn {x.val} (S.idleSeed x a) :=
  CKG.onsite_local (singleton_subset_iff.mpr x.property) (CKG.flat S.Space)
    (H := 0) (by rw [CKG.flat_mat, map_zero]) x a (mem_singleton_self _)

lemma diff_bound (hj : Incident S.sites S.D J) (hJ : 0 ≤ J) :
    ‖S.deviation x a‖ ≤ 2 * CKG.Modes.seedCost * J := by
  apply CKG.single_difference S.energy (onsite_norm S.sites (x,a)).le hJ
  intro b hb
  rw [S.energy_mat]
  exact hj.ham_onsite _ (Subset.refl _) x a hb

lemma open_diff_bound (hj : Incident S.sites S.D J) (hJ : 0 ≤ J) (n : ℕ) :
    ‖S.openSeed x a n - S.idleSeed x a‖ ≤ 2 * CKG.Modes.seedCost * J := by
  apply CKG.single_difference _ (onsite_norm S.sites (x,a)).le hJ
  intro b hb
  rw [S.embeddedEnergy_mat, total_restrict]
  exact hj.ham_onsite _ (supports_mono hood_sub) x a hb

end Sample

namespace Kinetics

variable (k : Kinetics d R 1)
def devPrefactor := 4*CKG.Modes.seedCost + k.C

lemma dev_pos : 0 < k.devPrefactor :=
  add_pos (mul_pos (by norm_num) CKG.Modes.seedCost_pos) k.C_pos

def devShell := shellCost k.devPrefactor k.devPrefactor (2*k.a)

lemma devShell_pos : 0 < k.devShell := shellCost_pos k.dev_pos k.dev_pos.le _

theorem diff_shells (S : Sample d) (hr : RangeOn S.sites S.D R)
    (hj : Incident S.sites S.D (ε^2)) (p : 0 < ε) (e : ε ≤ 1)
    (x : S.sites) (a : Axis) :
    Shells (k.devShell * ε) (2*k.a) x (S.deviation x a) := by
  let F := fun n => S.openSeed x a n - S.idleSeed x a
  have s := CKG.Modes.seedCost_pos
  have hC := k.C_pos
  have u : ε^2 ≤ ε := by nlinarith
  have v := hj.mono (u.trans e)
  have vp := mul_pos k.dev_pos p
  rw [show k.devShell * ε =
    shellCost (k.devPrefactor * ε) (k.devPrefactor * ε) (2*k.a) by
      unfold devShell shellCost; ring]
  apply shells_of_approximants F vp.le vp.le
  · exact fun n => (S.openSeed_support x a n).sub ((S.idle_support x a).weaken
      (sub_hood (singleton_subset_iff.mpr x.property)))
  · exact (S.open_diff_bound x a hj (sq_nonneg _) 0).trans
      (mul_le_mul (by unfold devPrefactor; linarith) u (sq_nonneg _) k.dev_pos.le)
  · intro n
    refine half_decay k.dev_pos.le p.le n ?_ ?_
    · refine (norm_sub_le (S.deviation x a) (F n)).trans ?_
      apply (add_le_add (S.diff_bound x a hj (sq_nonneg _))
        (S.open_diff_bound x a hj (sq_nonneg _) n)).trans
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by unfold devPrefactor; linarith) (sq_nonneg _)
    · dsimp only [Sample.deviation,F]
      rw [sub_sub_sub_cancel_right, show 2*(2*k.a) = 4*k.a by ring]
      have j : k.C ≤ k.devPrefactor := by unfold devPrefactor; linarith
      apply le_trans _ (mul_le_mul_of_nonneg_right j (exp_nonneg _))
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro A
      let z := (hood_sub : hood S.sites {x.val} n ⊆ S.sites)
      have agree (m : ℕ) (h : m+2*R = n) :
          Agrees (hood_sub : hood S.sites {x.val} (m+R) ⊆ S.sites)
            (total S.sites S.D) (StarAlgHom.id ℂ _) (S.embeddedEnergy z).mat := by
        rw [S.embeddedEnergy_mat]
        exact agrees_cut hr z (hood_mono (by omega))
      exact k.seeds x a n S.herm hr v S.energy_mat agree A
  · obtain ⟨n,h⟩ := S.openSeed_full x a
    exact ⟨n,by unfold F Sample.deviation; rw [h]⟩

end Kinetics
end Gibbs
