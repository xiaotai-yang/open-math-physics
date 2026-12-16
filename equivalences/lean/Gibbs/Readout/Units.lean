import Gibbs.Readout.Witness

/-! # A common list of matrix units for all states on a patch -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Readout
open CkgGap Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {D : Energy μ} {X A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t : ℝ} {x y z : Site d}

def unit (k : μ × μ) : Op μ := single k.1 k.2 1

lemma contract (k : μ × μ) : ‖unit k‖ ≤ 1 := by
  have p : Purity.Projection (single k.2 k.2 (1:ℂ)) :=
    ⟨by rw [IsHermitian,conjTranspose_single,star_one],by rw [single_mul_single_same,one_mul]⟩
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq,←CStarRing.norm_star_mul_self,star_eq_conjTranspose,unit,conjTranspose_single,star_one,
    single_mul_single_same,one_mul,one_pow]
  exact p.bound

lemma units (A : Op μ) : A = ∑ k : μ × μ, A k.1 k.2 • unit k := by
  rw [Fintype.sum_prod_type]
  simp only [unit,smul_single,smul_eq_mul,mul_one]
  exact Matrix.matrix_eq_sum_single _

lemma distance (ρ σ : State μ) :
    trNorm (ρ.mat-σ.mat) ≤ ∑ k : μ × μ, ‖ρ.mean (unit k) - σ.mean (unit k)‖ := by
  apply Recovery.distance_tests
  intro A _ h
  rw [units A,←State.meanMap_apply,←State.meanMap_apply,map_sum,map_sum,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [map_smul,map_smul,←smul_sub,norm_smul,State.meanMap_apply,State.meanMap_apply]
  exact mul_le_of_le_one_left (norm_nonneg _) ((entry_le_norm A _ _).trans h)

end Gibbs.Readout
