import Gibbs.CKG.Shells
import Gibbs.Locality.ShellSum
import Gibbs.Quantum.Numerical

/-!
# Finite speed of the exact sampler

All constants are chosen before the site set, the Hamiltonian and the
exterior. The same estimates therefore hold on every open cube.
-/
noncomputable section
open Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {d R : ℕ} {J : ℝ}

lemma sum_by_site {X : Type*} [NormedAddCommGroup X] {Λ : Region d}
    (F : Λ → Axis → X) (b : Site d → ℝ) (h : ∀ x a, ‖F x a‖ ≤ b x.val) :
    ‖∑ x, ∑ a, F x a‖ ≤ 3 * ∑ x ∈ Λ, b x := by
  rw [← Finset.sum_coe_sort Λ b, mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun x _ => (norm_sum_le _ _).trans ?_
  apply (sum_le_sum fun a _ => h x a).trans
  simp [Axis]

/-- Locality estimates with common constants for the whole class. -/
structure Kinetics (d R : ℕ) (J : ℝ) where
  a : ℝ
  W : ℝ
  M : ℝ
  C : ℝ
  a_pos : 0 < a
  W_pos : 0 < W
  M_pos : 0 < M
  C_pos : 0 < C
  seeds : CKG.SeedBound d R J C (4*a)
  action : ∀ (S : Sample d), RangeOn S.sites S.D R → Incident S.sites S.D J →
    ∀ {I : Region d} {A : Op S.Space} {h : I.Nonempty} {B : ℝ}, 0 ≤ B →
      Localized a h B A → ∀ (x : S.sites) (e : Axis),
        ‖S.atSeed x e A‖ ≤ W * B * decay a h x.val
  comm : ∀ (S : Sample d), RangeOn S.sites S.D R → Incident S.sites S.D J →
    CommutatorBound a M S.sampler

theorem kinetics_exist (d R : ℕ) (hJ : 0 ≤ J) : Nonempty (Kinetics d R J) := by
  obtain ⟨C,c,hC,hc,p⟩ := CKG.seed_locality d R hJ
  let a := c/4
  have ha : 0 < a := by unfold a; positivity
  have e : 4*a = c := by unfold a; ring
  have z := shellCost_pos CKG.Modes.seedCost_pos hC.le c
  obtain ⟨W,hW,q⟩ := sum_shells d z ha e
  obtain ⟨K,hK,k⟩ := decay_sum d ha
  refine ⟨a,W,12*W*K,C,ha,hW,by positivity,hC,?_,?_,?_⟩
  · rw [e]
    exact p
  · intro S hr hj I A h B hb dA x b
    exact (q (CKG.SeedBound.shells p hC.le S hr hj x b) hb dA).1
  · intro S hr hj I h A B hb dA i hi
    have u (x : S.sites) (b : Axis) :=
      (q (CKG.SeedBound.shells p hC.le S hr hj x b) hb dA).2 i hi
    rw [S.sampler_sum, defect_sum]
    simp_rw [defect_sum]
    let f := fun x : Site d => 4*W*B * decay a h i * decay a (singleton_nonempty i) x
    apply (sum_by_site _ f u).trans
    unfold f
    rw [← mul_sum]
    have g : ∑ x ∈ S.sites, decay a (singleton_nonempty i) x ≤ K := by
      simpa only [card_singleton, Nat.cast_one, mul_one] using k (singleton_nonempty i) S.sites
    have hp := decay_pos a h i
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g
      (show 0 ≤ 4*W*B * decay a h i by positivity)) (by norm_num : (0:ℝ) ≤ 3)).trans
    exact le_of_eq (by ring)

theorem Kinetics.propagate (k : Kinetics d R J) (S : Sample d)
    (hr : RangeOn S.sites S.D R) (hj : Incident S.sites S.D J)
    {I : Region d} (h : I.Nonempty) (i : I ⊆ S.sites)
    (O : Op (Bits I)) {t : ℝ} (ht : 0 ≤ t) :
    Localized k.a h (8 * ‖O‖ * exp (4*k.M*t)) (flow S.sampler t (localOp i O)) :=
  CommutatorBound.propagate (k.comm S hr hj) k.M_pos.le
    (fun _ hu => CKG.flow_bound _ _ hu) h i O ht

end Gibbs
