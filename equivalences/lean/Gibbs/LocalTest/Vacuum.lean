import Gibbs.LocalTest.Remove

/-! # Dropping a single site never increases the norm of a test -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalTest
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {d R n m s k : ℕ} {Λ X Y S T I W : Region d} {z : Site d}
  {a b c u v x y t r J K L δ ε : ℝ}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {D G : Layout d} {w : Vacuum D} {A B P Q U V : Op μ}
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {l : T ⊆ Λ}

lemma remove [Nonempty μ] (w : Vacuum D) (p : Placed D f i A) (h : z ∈ I) :
    ∃ B, Placed D f ((erase_subset z I).trans i) B ∧ ‖B‖ ≤ ‖A‖ ∧
      f (pass w Λ {z}) * (A-B) * f (pass w Λ {z}) = 0 := by
  obtain ⟨B,b,k⟩ := reduce w p ((erase_subset z I).trans i)
  have s : I \ I.erase z = {z} := by
    ext y
    simp only [mem_sdiff,mem_erase,mem_singleton]
    by_cases q : y = z
    · subst y
      simp [h]
    simp [q]
  rw [s] at k
  have d : Disjoint (I.erase z) {z} := by simp
  have j := singleton_subset_iff.mpr (i h)
  have r := (pass_proj w Λ {z}).embed f
  refine ⟨B,b,(faithful w b j d).trans ?_,?_⟩
  · rw [←k]
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) r.bound).trans
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) r.bound)
  have c := b.idle (pass_local w j) d
  rw [Matrix.mul_sub,Matrix.sub_mul,k,c.eq,Matrix.mul_assoc B,r.sq,sub_self]

end Gibbs.LocalTest
