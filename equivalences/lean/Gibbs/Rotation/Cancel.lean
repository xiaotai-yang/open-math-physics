import Gibbs.Rotation.Mismatch

/-! # The local rotation cancels all single-cluster matrix elements -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

lemma source_error (h : Off v Λ I A) (w : W ⊆ Λ) (T X : Region d)
    {Z : Op (D.V W)} (n : ‖Z‖ ≤ ‖A‖)
    (k : pass v Λ (I \ W) * A * pass v Λ (I \ W) = D.incl w Z * pass v Λ (I \ W))
    (b : wt ρ (miss v Λ (I \ W)) ≤ δ) :
    ‖ρ.mean (pass v Λ W * D.incl w Z * pick v Λ W T X) -
      ρ.mean (pass v Λ (W \ I) * A * pick v Λ (I ∪ W) T X * pass v Λ (I \ W))‖ ≤
      δ * ‖A‖ := by
  have j := ((pass_local v w).mul (Local.at D w Z)).mul (pick_local v w T X)
  have l := trim_local v ρ j (sdiff_subset.trans h.inside : I \ W ⊆ Λ) sdiff_disjoint
  rw [right_trim h w T X k] at l
  refine l.trans (mul_le_mul b ?_ (norm_nonneg _) ((wt_nonneg _ (miss_proj _ _ _)).trans b))
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (pick_proj _ _ _ _ _).bound).trans
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (pass_proj _ _ _).bound).trans ((embed_norm _ _).trans n))

lemma cancel (h : Off v Λ I A) (w : W ⊆ Λ) (T : Region d)
    (a : wt ρ (miss v Λ (W \ I)) ≤ δ) (b : wt ρ (miss v Λ (I \ W)) ≤ δ)
    (e : wt ρ (miss v Λ X * miss v Λ (I \ W)) ≤ η) :
    ‖ρ.mean (A * pick v Λ I T X) +
      (v.state Λ).mean (first (D.incl w (source v ρ w T X)) A)‖ ≤
      (2*δ + sqrt η)*‖A‖ := by
  obtain ⟨Z,n,k⟩ := compress_to v h.loc w
  rw [signal h w T X ρ k,← sub_eq_add_neg]
  have u := adjacent_error v ρ h.loc w T X a
  have f := two_failed v ρ I W T X A e
  have g := source_error h w T X n k b
  rw [norm_sub_rev] at g
  have r := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add f g)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add u r).trans (le_of_eq (by ring)))

end Rotation
end Gibbs
