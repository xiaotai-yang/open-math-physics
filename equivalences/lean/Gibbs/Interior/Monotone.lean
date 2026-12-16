import Gibbs.Interior.Counts

/-! # Increasing the set of parent terms can only increase the cost -/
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

lemma pos (ρ : State μ) (h : A.PosSemidef) : 0 ≤ wt ρ A :=
  (Complex.nonneg_iff.mp (ρ.mean_nonneg h)).1

lemma energy_mono (K : Energy (Bits Λ)) (ξ : State (Patch.Rep Λ))
    (i : I ⊆ S) (j : S ⊆ Λ) :
    wt ξ (Parent.region K I) ≤ wt ξ (Parent.region K S) := by
  rw [measured K ξ (i.trans j),measured K ξ j]
  exact sum_le_sum_of_subset_of_nonneg i fun _ _ _ => charge_nonneg _ _ _

lemma error_sum (i : I ⊆ S) (j : S ⊆ Λ) (k : 0 ≤ b) (u : 0 ≤ x)
    (K : Energy (Bits Λ)) (ξ : State (Patch.Rep Λ)) :
    I.card * x + b * wt ξ (Parent.region K I) ≤
      S.card * x + b * wt ξ (Parent.region K S) :=
  add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card i)) u)
    (mul_le_mul_of_nonneg_left (energy_mono K ξ i j) k)

end Gibbs.Interior
