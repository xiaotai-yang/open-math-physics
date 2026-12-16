import Gibbs.Small.DeviationShells
import Gibbs.Analysis.Damping

/-!
# Removing the updates at a single site

Oscillations at i commute with every uncoupled seed off i. At i itself,
the exact exponential shift cancels the uncoupled generator.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
namespace Sample
variable {d : ℕ} (S : Sample d) (i : S.sites)

def rest (i : Site d) : Generator S.Space :=
  ∑ x ∈ (univ : Finset S.sites).filter (fun x => x.val ≠ i), ∑ a : Axis, S.atSeed x a

lemma rest_bound (i : Site d) (t : ℝ) (ht : 0 ≤ t) (A : Op S.Space) :
    ‖flow (S.rest i) t A‖ ≤ 2 * ‖A‖ := by
  let F := (univ : Finset S.sites).filter (fun x => x.val ≠ i)
  let P := fun k : F × Axis => onsite S.sites (k.1.val,k.2)
  have e : S.rest i = CKG.generator S.energy P := by
    rw [CKG.generator, Fintype.sum_prod_type]
    exact (sum_coe_sort F (fun x => ∑ a : Axis, S.atSeed x a)).symm
  rw [e]
  exact CKG.flow_bound _ _ ht _

lemma rest_eq :
    S.rest i.val = ∑ x ∈ (univ : Finset S.sites).erase i, ∑ a : Axis, S.atSeed x a := by
  have u : (univ : Finset S.sites).filter (fun x => x.val ≠ i.val) = univ.erase i := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    exact not_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [rest,u]

lemma rest_plus :
    S.sampler = S.rest i.val + ∑ a : Axis, S.atSeed i a := by
  rw [S.sampler_sum, S.rest_eq, sum_erase_add _ _ (mem_univ i)]

lemma rest_defect (A : Op S.Space) :
    defect (S.rest i.val) (S.rest i.val) (osc S.sites i.val) A =
      ∑ x ∈ (univ : Finset S.sites).erase i, ∑ a : Axis,
        defect (S.deviation x a) (S.deviation x a) (osc S.sites i.val) A := by
  rw [S.rest_eq, defect_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [defect_sum]
  refine sum_congr rfl fun a _ => ?_
  have h : i.val ∉ ({x.val} : Region d) := fun e =>
    (mem_erase.mp hx).1 (Subtype.ext (mem_singleton.mp e).symm)
  have k := (S.idle_support x a).away i.val i.property h A
  simp only [defect, deviation, ContinuousLinearMap.sub_apply, map_sub,k]
  abel

lemma at_defect (A : Op S.Space) :
    (∑ a : Axis, S.atSeed i a A) + (CKG.rate:ℂ) • A =
      (∑ a : Axis, S.deviation i a A) + (CKG.rate:ℂ) • twirl i A := by
  simp only [deviation, ContinuousLinearMap.sub_apply, idleSeed, sum_sub_distrib, flat_sum,
    osc_apply, neg_smul, smul_sub]
  abel

theorem defect_decomposition (A : Op S.Space) :
    defect (shift S.sampler CKG.rate) (S.rest i.val) (osc S.sites i.val) A =
      (∑ x ∈ (univ : Finset S.sites).erase i, ∑ a : Axis,
        defect (S.deviation x a) (S.deviation x a) (osc S.sites i.val) A) +
      osc S.sites i.val (∑ a : Axis, S.deviation i a A) := by
  rw [← S.rest_defect, defect, shift, S.rest_plus i, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.sum_apply, add_assoc, S.at_defect, map_add, map_add, map_smul,
    osc_twirl, smul_zero, defect]
  abel

end Sample
end Gibbs
