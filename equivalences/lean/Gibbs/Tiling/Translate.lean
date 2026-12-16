import Gibbs.Tiling.Fraction

/-! # A favorable translate exists at one common scale for all inputs -/
noncomputable section
open Finset
namespace Gibbs.Tiling
variable {r s n t l h N R q a b m L w : ℕ} {Λ I W S D U V Z : Region 2}
  {x y z o : Site 2} {p c ε δ : ℝ}
theorem choose_offset (W : Region 2) (b : ℕ) (u : 0 < p) (z : 0 < n)
    (k : m ≤ n) (v : 16*m ≤ p*n) :
    ∃ o, residual W n m (period b n) p o ≤ p*ratio b*W.card := by
  have h := gap b z k
  have a : (offsets (period b n)).Nonempty := ⟨_,offset_mem (by omega) (fun _ => 0)⟩
  have s : ∑ o ∈ offsets (period b n), residual W n m (period b n) p o ≤
      ∑ _o ∈ offsets (period b n), p*ratio b*W.card := by
    rw [residual_sum W p h,sum_const,nsmul_eq_mul,offsets_card (by omega),Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left (improve b u z k v) (Nat.cast_nonneg W.card)).trans_eq
      (by ring)
  obtain ⟨o,-,l⟩ := exists_le_of_sum_le a s
  exact ⟨o,l⟩

theorem scale (b N m : ℕ) (u : 0 < p) :
    ∃ n : ℕ, N ≤ n ∧ m ≤ n ∧ 0 < n ∧
    ∀ W : Region 2, ∃ o, residual W n m (period b n) p o ≤ p*ratio b*W.card := by
  obtain ⟨z,t⟩ := exists_nat_gt ((16*m:ℝ)/p)
  let n := z + m + N + 1
  have v : 16*m ≤ p*n := by
    rw [mul_comm p]
    exact (div_le_iff₀ u).mp (t.le.trans (Nat.cast_le.mpr (by omega)))
  exact ⟨n,by omega,by omega,by omega,fun W => choose_offset W b u (by omega) (by omega) v⟩

end Gibbs.Tiling
