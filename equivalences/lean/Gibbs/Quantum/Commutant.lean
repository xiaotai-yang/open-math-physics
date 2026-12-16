import Gibbs.Quantum.Average
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-!
# An operator norm estimate for localization with arbitrary spectators
-/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance averagingCStar : CStarAlgebra (Op ι) where

lemma unitary_norm [Nonempty ι] {U : Op ι} (u : U ∈ unitary (Op ι)) : ‖U‖ = 1 := by
  simpa using CStarRing.norm_mul_mem_unitary 1 u

theorem to_commutant (f : Op ι →⋆ₐ[ℂ] Op κ) {A : Op κ} (a : A.IsHermitian) {δ : ℝ}
    (p : ∀ U ∈ unitary (Op ι), ‖A * f U - f U * A‖ ≤ δ) :
    ∃ B : Op κ, B.IsHermitian ∧ ‖A-B‖ ≤ δ ∧ ∀ V, Commute B (f V) := by
  obtain ⟨B,h,k,b⟩ := Average.unitary_center f A δ a fun U u => by
    rw [norm_sub_rev]; exact p U u
  refine ⟨B,h,(norm_sub_rev _ _).le.trans k,?_⟩
  intro V
  obtain ⟨u,c,e,_⟩ := CStarAlgebra.exists_sum_four_unitary V
  rw [e,map_sum]
  change B * _ = _ * B
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,(b (u i) (u i).2).eq]

end Gibbs
