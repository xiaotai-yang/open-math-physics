import Gibbs.Small.SeedDeviation
import Gibbs.CKG.Shells
import Gibbs.Entropy.Erasure

/-!
# Complete MLSI for the exact zero-energy CKG sampler

The bound holds for every size of the memory with a single explicit rate.
An interaction table may sum to zero on the original system without doing
so on its open restrictions.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open scoped Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {d : ℕ} {S : Sample d}

lemma Sample.tracial (h : S.energy.mat = 0) (X : Op S.Space) : Commute X S.target.mat := by
  have e := S.energy.boltzmann
  rw [h,neg_zero,NormedSpace.exp_zero] at e
  have p : (S.energy.Z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.energy.Z_pos.ne'
  have g : S.target.mat = (S.energy.Z:ℂ)⁻¹ • (1 : Op S.Space) := by
    rw [← e, inv_smul_smul₀ p]
    rfl
  rw [g]
  exact (Commute.one_right _).smul_right _

lemma Sample.zero_sampler (h : S.energy.mat = 0) :
    S.sampler = ∑ x : S.sites, relaxer CKG.rate (twirl x) := by
  rw [S.sampler_sum]
  refine sum_congr rfl fun x _ => ?_
  have k (a : Axis) : S.atSeed x a =
      CKG.single (CKG.flat S.Space) (onsite S.sites (x,a)) := by
    have m := CKG.single_difference S.energy (onsite_norm S.sites (x,a)).le
      (le_refl (0:ℝ)) (by intro b _; simp [h,ham_apply])
    rw [mul_zero] at m
    exact sub_eq_zero.mp (norm_le_zero_iff.mp m)
  apply ContinuousLinearMap.ext
  intro A
  simp only [ContinuousLinearMap.sum_apply,k,flat_sum,osc_apply,relaxer,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    neg_smul,smul_sub]
  abel

theorem Sample.complete_zero (h : S.energy.mat = 0) :
    CompleteAt S.sampler S.target CKG.rate := by
  intro m η ρ hρ t ht
  let E := fun x : S.sites => amplify (twirl x) (Fin m)
  obtain ⟨P,dec,data,c,fixed⟩ := commuting_resets E (fun x => qubit_reset x)
    (fun x y => qubit_commute x y) CKG.rate_pos.le ht univ
  have k : Push P (S.target.prod η) (S.target.prod η) := fixed _
    (fun x _ => uniform_reset (S.tracial h) η x)
  have out : Push P ρ (S.target.prod η) := by
    intro A
    rw [k A]
    apply mean_memory (S.target.prod_marginal η) hρ
    apply memory_only
    intro x
    change E x (P A) = P A
    rw [← ContinuousLinearMap.mul_apply,(c x).symm.eq,data x (mem_univ _)]
  have z : amplify S.sampler (Fin m) = ∑ x, relaxer CKG.rate (E x) := by
    rw [S.zero_sampler h,amplify_sum]
    exact sum_congr rfl fun x _ => amplify_relaxer _ _
  rw [← z] at dec
  obtain ⟨σ,g⟩ := dec.updates.output ρ
  exact ⟨σ,g,Evolves.marginal g S.unital hρ,dec.entropy g out⟩

theorem complete_of_zero {F : Family d} (h : ∀ S ∈ F, S.energy.mat = 0) :
    CompleteMLSI F :=
  ⟨CKG.rate,CKG.rate_pos,fun S hs => S.complete_zero (h S hs)⟩

end Gibbs
