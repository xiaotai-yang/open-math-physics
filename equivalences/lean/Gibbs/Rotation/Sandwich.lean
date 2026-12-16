import Gibbs.Rotation.Trimming

/-! # Two reductions of the same matrix element -/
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

lemma restrict_left (v : Vacuum D) (Λ I W T X : Region d) :
    pick v Λ (I ∪ W) T X * pass v Λ (W \ I) =
      pick v Λ I T X * pass v Λ (W \ I) := by
  have h := pick_restrict v Λ I (I ∪ W) T X subset_union_left
  rwa [union_left] at h

lemma restrict_right (v : Vacuum D) (Λ I W T X : Region d) :
    pick v Λ (I ∪ W) T X * pass v Λ (I \ W) =
      pick v Λ W T X * pass v Λ (I \ W) := by
  have h := pick_restrict v Λ W (I ∪ W) T X subset_union_right
  rwa [union_right] at h

lemma left_trim (v : Vacuum D) (j : Local D i A) (w : W ⊆ Λ) (T X : Region d) :
    pass v Λ (W \ I) * (A * pick v Λ I T X) * pass v Λ (W \ I) =
      pass v Λ (W \ I) * A * pick v Λ (I ∪ W) T X := by
  have k := j.commutes (pass_local v (sdiff_subset.trans w : W \ I ⊆ Λ)) sdiff_disjoint.symm
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (pick _ _ _ _ _),← restrict_left,
    (pick_pass _ _ _ _ _ _).eq,← Matrix.mul_assoc,Matrix.mul_assoc _ A,k.eq,
    ← Matrix.mul_assoc,(pass_proj _ _ _).sq]

lemma right_trim (h : Off v Λ I A) (w : W ⊆ Λ) (T X : Region d)
    {Z : Op (D.V W)}
    (k : pass v Λ (I \ W) * A * pass v Λ (I \ W) = D.incl w Z * pass v Λ (I \ W)) :
    pass v Λ (I \ W) * (pass v Λ W * D.incl w Z * pick v Λ W T X) * pass v Λ (I \ W) =
      pass v Λ (W \ I) * A * pick v Λ (I ∪ W) T X * pass v Λ (I \ W) := by
  have t := (pass_local v (sdiff_subset.trans h.inside : I \ W ⊆ Λ)).commutes
    (Local.at D w Z) sdiff_disjoint
  have e := (pass_commute v Λ W (I \ W)).eq
  have a : pass v Λ (I \ W) * pick v Λ (I ∪ W) T X * pass v Λ (I \ W) =
      pick v Λ (I ∪ W) T X * pass v Λ (I \ W) := by
    rw [← (pick_pass _ _ _ _ _ _).eq,Matrix.mul_assoc,(pass_proj _ _ _).sq]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← e,Matrix.mul_assoc _ (pass _ _ _) (D.incl _ _),
    t.eq,← k,Matrix.mul_assoc _ (pick _ _ _ _ _),← restrict_right]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,e,outside_pass,
    Matrix.mul_assoc _ (pass _ _ I) A,h.keep]
  rw [Matrix.mul_assoc _ (pass _ _ _) (pick _ _ _ _ _),Matrix.mul_assoc,a]
  simp only [Matrix.mul_assoc]

end Rotation
end Gibbs
