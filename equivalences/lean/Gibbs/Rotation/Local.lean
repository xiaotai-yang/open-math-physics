import Gibbs.Rotation.Partition

/-! # The local corner of a test and its norm -/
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

variable {w : W ⊆ Λ} {Z : Op (D.V W)}

lemma compress_to (v : Vacuum D) (j : Local D i A) (w : W ⊆ Λ) :
    ∃ Z : Op (D.V W), ‖Z‖ ≤ ‖A‖ ∧
    pass v Λ (I \ W) * A * pass v Λ (I \ W) = D.incl w Z * pass v Λ (I \ W) := by
  let S := I ∪ W
  have t : S ⊆ Λ := union_subset i w
  have u : W ⊆ S := subset_union_right
  have l : S \ W ⊆ S := sdiff_subset
  have a : S \ W = I \ W := by
    ext x
    simp only [S,mem_sdiff,mem_union]
    tauto
  obtain ⟨X,rfl⟩ := j.up subset_union_left t
  obtain ⟨Z,p,e⟩ := corner (D.apart u l sdiff_disjoint.symm) (D.factor u) (v.pure _) X
  refine ⟨Z,p.trans (local_norm _ _),?_⟩
  have k := congrArg (D.incl t) e
  simp only [map_mul,D.nest] at k
  rw [← a,pass_at v (l.trans t)]
  exact k

lemma insert_local (v : Vacuum D) (_j : Local D i A) (w : W ⊆ Λ)
    (e : pass v Λ (I \ W) * A * pass v Λ (I \ W) = D.incl w Z * pass v Λ (I \ W))
    (B : Op (D.V W)) :
    (v.state Λ).mean (A * D.incl w B) = (v.state W).mean (Z*B) := by
  let R := pass v Λ (I \ W)
  have a : Commute (D.incl w B) R := (Local.at _ _ _).commutes
    (pass_local v (sdiff_subset.trans i)) sdiff_disjoint.symm
  have f := pass_hit v Λ (I \ W)
  have p := pass_proj v Λ (I \ W)
  have g : R * A * R = D.incl w Z * R := e
  have z : R * (A * D.incl w B) * R = R * (D.incl w (Z*B)) * R := by
    have b : Commute (D.incl w Z) R := (Local.at _ _ _).commutes
      (pass_local v (sdiff_subset.trans i)) sdiff_disjoint.symm
    rw [map_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (D.incl w B),a.eq,
      ← Matrix.mul_assoc,g,← Matrix.mul_assoc R,← b.eq]
    rw [Matrix.mul_assoc _ (D.incl w B),a.eq,← Matrix.mul_assoc,Matrix.mul_assoc _ R R]
    rw [show R*R = R from p.sq]
  rw [← insert_projection p f,← same_tests (v.read w),State.onAlgebra_mean,
    ← insert_projection p f (D.incl w _)]
  exact congrArg (v.state Λ).mean z

end Rotation
end Gibbs
