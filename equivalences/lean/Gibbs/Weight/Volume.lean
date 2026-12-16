import Gibbs.Weight.Series

/-! # Uniform summability on every finite subset of the lattice -/
noncomputable section
open Real Finset
namespace Gibbs.Weight
open Direct
variable {d n m r p q k s : ℕ} {x y z : Site d} {Λ I : Region d}
  {a b c C δ ε : ℝ}


lemma level (Λ : Region d) (x : Site d) (n : ℕ) :
    (∑ y ∈ Λ with sep x y = n, w (step d) x y) ≤ vol d n * (((n:ℝ)+3)^step d)⁻¹ := by
  let I := Λ.filter (fun y => sep x y = n)
  have h : I ⊆ each Λ n x := by
    intro y g
    obtain ⟨k,e⟩ := mem_filter.mp g
    exact in_each.mpr ⟨k,e ▸ near x y⟩
  have k : (I.card:ℝ) ≤ vol d n := (Nat.cast_le.mpr (card_le_card h)).trans (each_vol _ _ _)
  calc
    _ = ∑ _y ∈ I, (((n:ℝ)+3)^step d)⁻¹ := by
      refine sum_congr rfl fun y h => ?_
      rw [w,width,(mem_filter.mp h).2,Nat.cast_add,Nat.cast_ofNat]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right k (by positivity)

lemma all (Λ : Region d) (x : Site d) :
    ∑ y ∈ Λ, w (step d) x y ≤ budget d := by
  let N := Λ.sup (sep x) + 1
  have k : ∀ y ∈ Λ, sep x y ∈ range N :=
    fun y h => mem_range.mpr (Nat.lt_succ_of_le (le_sup h))
  rw [←sum_fiberwise_of_maps_to k]
  exact (sum_le_sum fun n _ => level Λ x n).trans (series d N)

theorem row (Λ : Region d) (x : Site d) :
    ∑ y : Λ, w (step d) x y.val ≤ budget d := by
  simpa only [attach_eq_univ] using (sum_attach Λ (w (step d) x)).le.trans (all Λ x)

theorem column (Λ : Region d) (x : Site d) :
    ∑ y : Λ, w (step d) y.val x ≤ budget d := by
  simpa only [fun y => flip (step d) x y] using row Λ x

end Gibbs.Weight
