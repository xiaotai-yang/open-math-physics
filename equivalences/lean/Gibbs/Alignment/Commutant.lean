import Gibbs.Alignment.Maximize

/-! # Restricting any linear objective to the commutant -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
namespace Alignment
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable (f : Op ι →⋆ₐ[ℂ] Op μ) (A : Op μ)

def average := ∑ i, entry f A i i

lemma average_fixed : Fixed f (average f A) :=
  fun X => Commute.sum_left _ _ _ fun _ _ => entry_commutes _ _ _ _ X

variable {f} {W : Op μ}

lemma fixed_trace (p : Fixed f W) (i : ι) :
    trace (W * entry f A i i) =
      (Fintype.card ι:ℂ) * trace (W * A * f (Matrix.single i i 1)) := by
  rw [entry,Finset.mul_sum,trace_sum]
  have h (k : ι) : trace (W * (f (Matrix.single k i 1) * A * f (Matrix.single i k 1))) =
      trace (W * A * f (Matrix.single i i 1)) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(p _).eq,Matrix.mul_assoc,Matrix.mul_assoc,
      trace_mul_comm (f _),Matrix.mul_assoc,Matrix.mul_assoc,← map_mul,
      single_mul_single_same,one_mul,Matrix.mul_assoc]
  simp only [h,sum_const,card_univ,nsmul_eq_mul]

lemma average_trace (p : Fixed f W) :
    trace (W * average f A) = (Fintype.card ι:ℂ) * trace (W * A) := by
  simp only [average,Finset.mul_sum,trace_sum,fixed_trace A p]
  rw [← Finset.mul_sum,← trace_sum,← Finset.mul_sum,← map_sum,Matrix.sum_single_one,map_one,mul_one]

lemma unitary_improves [Nonempty ι] [Nonempty μ] (p : Fixed f W) (k : ‖W‖ ≤ 1) :
    ∃ U ∈ Matrix.unitaryGroup μ ℂ, Fixed f U ∧ (trace (W*A)).re ≤ (trace (U*A)).re := by
  obtain ⟨U,u,z,h⟩ := (average_fixed f A).maximize k
  refine ⟨U,u,z,?_⟩
  rw [average_trace A p,average_trace A z] at h
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
  exact le_of_mul_le_mul_left h (by positivity)

end Alignment
end Gibbs
