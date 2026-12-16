import Gibbs.Interior.Windows

/-! # Truncate the signed error before leaving the buffer -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Interior
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ}
variable {d M m n r s k R : ℕ} {Λ I S T : Region d}
  {D : Layout d} {v : Vacuum D} {ω : State (D.V Λ)}
  {e : ℕ → ℝ} {Z : Site d → Op (D.V Λ)} {z : Site d}

def partialSum (v : Vacuum D) {Λ : Region d} (ω : State (D.V Λ))
    (Z : Site d → Op (D.V Λ)) (I : Region d) (r : ℕ) :=
  ∑ x ∈ I, wt ω (cut v (Z x) (each Λ r x))

lemma layers (g : ∀ z ∈ I, Around v (Z z) z M a e) (p : Admissible d M a e)
    (i : I ⊆ S) (j : hood Λ I (M+n) ⊆ S) (ω : State (D.V Λ)) :
    partialSum v ω Z I (M+n) ≤ 1/2 * mass v ω S := by
  have first : partialSum v ω Z I M ≤ a*vol d M*mass v ω S := by
    refine (sum_le_sum fun x u => (g x u).small.corner (miss_proj _ _ _) ω).trans ?_
    rw [←mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left (misses i ((hood_mono (by omega)).trans j) v ω) p.1
  have h (r : ℕ) (hr : r ∈ range n) :
      partialSum v ω Z I (M+(r+1))-partialSum v ω Z I (M+r) ≤
        8*e (M+r)*vol d (M+r+1)*mass v ω S := by
    have z := mem_range.mp hr
    obtain ⟨q,t⟩ := p.2.1 _ (Nat.le_add_right M r)
    rw [←Nat.add_assoc,partialSum,partialSum,←sum_sub_distrib]
    refine (sum_le_sum fun x u => (g x u).step ω (Nat.le_add_right M r) t).trans ?_
    rw [←mul_sum,mul_assoc (8*e (M+r))]
    exact mul_le_mul_of_nonneg_left (misses i ((hood_mono (by omega)).trans j) v ω)
      (by positivity)
  have k := sum_le_sum h
  rw [sum_range_sub (fun r => partialSum v ω Z I (M+r)),Nat.add_zero,←sum_mul] at k
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (p.2.2 n) (mass_nonneg v ω S))
  rw [add_mul]
  linarith

end Gibbs.Interior
