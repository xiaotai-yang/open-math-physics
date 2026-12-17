import Gibbs.Open3.Witness

/-! # Skew-adjoint changes and single-qubit commutators -/
noncomputable section
open Matrix Finset
open scoped ComplexConjugate Classical
namespace Gibbs.Open3
variable {d : ℕ} {S : Sample d} {P : Region d} {w : ℂ} {x : Site d}

namespace Witness
variable (h : Witness S P w)
include h

theorem skew (i : w.re = 0) :
    (total S.sites (field P 2 (fun _ => w)))ᴴ = - total S.sites (field P 2 (fun _ => w)) := by
  have t : conj w = -w := by apply Complex.ext <;> simp [i]
  rw [field_total h.sites,conjTranspose_sum,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [conjTranspose_smul,Complex.star_def,t,(onsite_hermitian _ _).eq,neg_smul]

/-- Each actual nonzero summand of the witness fails separately to commute
with the sample Hamiltonian. -/
theorem term_noncommuting (i : x ∈ P) :
    ¬ Commute S.energy.mat (term S.sites (field P 2 (fun _ => w)) {x}) := by
  rw [term_eq (singleton_subset_iff.mpr (h.sites i)),field_single i,map_smul]
  intro q
  apply h.each x i (h.sites i)
  have e := q.eq
  rw [Matrix.smul_mul,Matrix.mul_smul] at e
  exact smul_right_injective (Op S.Space) h.nonzero e

end Witness
end Gibbs.Open3
