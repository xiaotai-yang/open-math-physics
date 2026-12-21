import JointAreaLaws.Algebra

/-! Combine multiple terms on equal regions, preserving the true bound
on the sum of the incident norms. -/
noncomputable section
namespace JointAreaLaws.Box
open Finset Matrix Gibbs
open scoped Matrix.Norms.L2Operator

variable {D d : ℕ} {Λ : Box D d} {R : ℕ} {b a : ℝ} {ι : Type} [Fintype ι]

theorem assemble (S : ι → Λ.Region) (T : ι → Op Λ.Config) (k : ℕ)
    (ht : ∀ i, (T i)ᴴ = T i)
    (hs : ∀ i, Λ.Supported (S i) (T i)) (hr : ∀ i, Λ.InRange (S i) R)
    (hc : ∀ p : Λ.Point, (univ.filter fun i => p ∈ S i).card ≤ k)
    (hn : ∀ i, ‖T i‖ ≤ a) (ha : 0 ≤ a) (hb : k*a ≤ b) :
    ∃ H : Λ.Local R b, H.E.mat = ∑ i, T i := by
  classical
  let G (Z : Λ.Region) := ∑ i with S i = Z, T i
  have gt : ∑ Z, G Z = ∑ i, T i := sum_fiberwise univ S T
  have hg : (∑ i, T i).IsHermitian := by
    rw [IsHermitian,conjTranspose_sum]
    exact sum_congr rfl fun i _ => ht i
  let E := Energy.ofHermitian _ hg
  have he : E.mat = ∑ i,T i := Energy.ofHermitian_mat _ _
  refine ⟨⟨E,G,he.trans gt.symm,?_,?_,?_,?_⟩,he⟩
  · intro Z
    unfold G
    rw [IsHermitian,conjTranspose_sum]
    exact sum_congr rfl fun i _ => ht i
  · intro Z
    exact Supported.sum _ _ fun i hi => (mem_filter.mp hi).2 ▸ hs i
  · intro Z hZ
    by_contra h
    apply hZ
    apply sum_eq_zero
    intro i hi
    exact (h ((mem_filter.mp hi).2 ▸ hr i)).elim
  · intro p
    let f (i : ι) := if p ∈ S i then a else 0
    calc
      _ ≤ ∑ Z : Λ.Region, ∑ i with S i = Z, f i := by
        rw [sum_filter]
        apply sum_le_sum
        intro Z _
        split
        · rename_i h
          refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
          rw [show f i = a from if_pos (by rw [(mem_filter.mp hi).2];exact h)]
          exact hn i
        exact sum_nonneg fun i _ => by unfold f;split <;> simp [ha]
      _ = (↑(univ.filter fun i => p ∈ S i).card : ℝ) * a := by
        rw [sum_fiberwise]
        unfold f
        rw [← sum_filter,sum_const,nsmul_eq_mul]
      _ ≤ k*a := mul_le_mul_of_nonneg_right (by exact_mod_cast hc p) ha
      _ ≤ b := hb

end JointAreaLaws.Box
