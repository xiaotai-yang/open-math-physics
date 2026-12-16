import Gibbs.Nonvanishing.Conclusion

/-! # Counting failed tests in a window with a buffer -/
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

def mass (v : Vacuum D) {Λ : Region d} (ω : State (D.V Λ)) (I : Region d) :=
  ∑ x ∈ I, wt ω (miss v Λ {x})

lemma mass_nonneg (v : Vacuum D) (ω : State (D.V Λ)) (I : Region d) :
    0 ≤ mass v ω I := sum_nonneg fun _ _ => wt_nonneg ω (miss_proj _ _ _)

lemma overlap (i : I ⊆ S) (j : hood Λ I r ⊆ S) (f : Site d → ℝ) (p : ∀ x, 0 ≤ f x) :
    ∑ x ∈ I, ∑ y ∈ each Λ r x, f y ≤ vol d r * ∑ x ∈ S, f x := by
  refine le_trans ?_ (sum_each S r f p)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg i
    (fun _ _ _ => sum_nonneg fun _ _ => p _))
  refine sum_le_sum fun x h => sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => p _)
  intro y k
  obtain ⟨u,v⟩ := in_each.mp k
  exact in_each.mpr ⟨j (mem_hood.mpr ⟨u,x,h,v⟩),v⟩

lemma misses (i : I ⊆ S) (j : hood Λ I r ⊆ S)
    (v : Vacuum D) (ω : State (D.V Λ)) :
    ∑ x ∈ I, wt ω (miss v Λ (each Λ r x)) ≤ vol d r * mass v ω S :=
  (sum_le_sum (fun x _ => Direct.union v ω (each Λ r x))).trans
    (overlap i j _ (fun _ => wt_nonneg _ (miss_proj _ _ _)))

end Gibbs.Interior
