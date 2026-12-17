import Magnets.Noise.Local

/-! # Summing the quadratic error over the concentric open restrictions -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

namespace Cone
variable (k : Cone d R J) (hr : RangeOn S.sites S.D R) (hj : Incident S.sites S.D J)
  (x : S.sites) (a : Axis)

include hr hj in
lemma distance (n : ℕ) :
    ‖S.atSeed x a - S.openSeed x a n‖ ≤ k.C * exp (-(4*k.a)*n) := by
  have := k.C_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  let i := (hood_sub : hood S.sites {x.val} n ⊆ S.sites)
  have q (s : ℕ) (e : s+2*R = n) :
      Agrees (hood_sub : hood S.sites {x.val} (s+R) ⊆ S.sites) (total S.sites S.D)
        (StarAlgHom.id ℂ _) (S.embeddedEnergy i).mat := by
    rw [S.embeddedEnergy_mat]
    exact agrees_cut hr i (hood_mono (by omega))
  exact k.seeds x a n S.herm hr hj S.energy_mat q A

include hr hj in
lemma increment (n : ℕ) :
    ‖S.openSeed x a (n+1) - S.openSeed x a n‖ ≤
      k.C * (1 + exp (4*k.a)) * exp (-(4*k.a)*((n+1:ℕ):ℝ)) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (S.atSeed x a) _).trans
  rw [norm_sub_rev _ (S.atSeed x a)]
  refine (add_le_add (k.distance hr hj x a (n+1)) (k.distance hr hj x a n)).trans ?_
  have v : exp (-(4*k.a)*n) = exp (4*k.a)*exp (-(4*k.a)*((n+1:ℕ):ℝ)) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [v]
  exact le_of_eq (by ring)

end Cone

section
variable {A : Op S.Space} {B : ℝ} (x : S.sites) (a : Axis)
  (h : ∀ i ∈ S.sites, ‖osc S.sites i A‖ ≤ B) (p : 0 ≤ B)

include h p in
lemma first_shell :
    ‖defectSq A (S.openSeed x a 0)‖ ≤ 3 * CKG.Modes.seedCost * B^2 := by
  obtain ⟨Y,e,z⟩ := hood_residual x 0 h p
  simp [vol] at z
  rw [← open_shift x a 0 A Y e]
  apply (defectSq_bound _ _).trans
  have b : ‖S.openSeed x a 0‖ ≤ CKG.Modes.seedCost := CKG.single_norm _ (onsite_norm _ _).le
  have := CKG.Modes.seedCost_pos
  gcongr

include h p in
lemma next_shell (k : Cone d R J) (hr : RangeOn S.sites S.D R)
    (hj : Incident S.sites S.D J) (n : ℕ) :
    ‖defectSq A (S.openSeed x a (n+1)) - defectSq A (S.openSeed x a n)‖ ≤
      (3 * (k.C * (1+exp (4*k.a))) * B^2) *
      (vol (d+d) (n+1) * exp (-(4*k.a)*((n+1:ℕ):ℝ))) := by
  obtain ⟨Y,e,z⟩ := hood_residual x (n+1) h p
  have f : Central (hood S.sites {x.val} n) Y :=
    fun i hi => e i (hood_mono (Nat.le_succ n) hi)
  rw [← open_shift x a (n+1) A Y e, ← open_shift x a n A Y f,← defectSq_sub]
  have := k.C_pos
  apply (defectSq_bound _ _).trans
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (k.increment hr hj x a n)
    (by norm_num : (0:ℝ) ≤ 3)) (pow_le_pow_left₀ (norm_nonneg _) z 2)
      (sq_nonneg _) (by positivity)).trans ?_
  rw [show vol (d+d) (n+1) = vol d (n+1) ^ 2 by unfold vol; rw [pow_add,sq]]
  exact le_of_eq (by ring)

end

theorem Cone.noise (k : Cone d R J) :
    ∃ U : ℝ, 0 < U ∧ ∀ (S : Sample d), RangeOn S.sites S.D R → Incident S.sites S.D J →
      ∀ (A : Op S.Space) (B : ℝ), 0 ≤ B → (∀ i ∈ S.sites, ‖osc S.sites i A‖ ≤ B) →
      ‖defectSq A S.sampler‖ ≤ U * B^2 * S.size := by
  have := k.a_pos
  have := k.C_pos
  obtain ⟨K,b,g⟩ := vol_series (d+d) (show 0 < 4*k.a by positivity)
  let W := 3 * (k.C * (1+exp (4*k.a)))
  let U := W*K + 3*CKG.Modes.seedCost
  have := CKG.Modes.seedCost_pos
  have u : 0 < U := by unfold U W; positivity
  refine ⟨3*U,by positivity,fun S hr hj A B p h => ?_⟩
  have q (x : S.sites) (a : Axis) : ‖defectSq A (S.atSeed x a)‖ ≤ U * B^2 := by
    obtain ⟨N,m⟩ := S.openSeed_full x a
    let f := fun n => defectSq A (S.openSeed x a n)
    have j := g (N+1)
    rw [sum_range_succ'] at j
    have l := le_trans (le_add_of_nonneg_right (mul_nonneg (vol_pos (d+d) 0).le
      (exp_nonneg _))) j
    have w : 0 < W := by unfold W; positivity
    rw [← m]
    change ‖f N‖ ≤ _
    rw [← sub_add_cancel (f N) (f 0), ← sum_range_sub f N]
    refine (norm_add_le _ _).trans (le_trans (add_le_add
      ((norm_sum_le _ _).trans (sum_le_sum fun n _ => next_shell x a h p k hr hj n))
      (first_shell x a h p)) ?_)
    rw [← mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left l (show 0 ≤ W*B^2 by positivity)) le_rfl).trans ?_
    exact le_of_eq (by unfold U; ring)
  rw [S.sampler_sum,defectSq_sum]
  simp_rw [defectSq_sum]
  apply (sum_by_site _ (fun _ => U * B^2) q).trans
  rw [sum_const,nsmul_eq_mul,Sample.size]
  exact le_of_eq (by ring)

end Magnets
