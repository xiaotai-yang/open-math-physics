import Gibbs.Rotation.Source

/-! # The vacuum expectation of the linear term is an exact local pairing -/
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

lemma pass_whole (v : Vacuum D) (Λ : Region d) : pass v Λ Λ = (v.state Λ).mat := by
  rw [pass_at v (Subset.refl Λ)]
  exact identified (Equiv.refl _) (v.pure _) (v.pure _) (v.read _)

lemma pick_orthogonal (v : Vacuum D) (Λ T X : Region d) :
    pick v Λ Λ T X * (v.state Λ).mat = 0 := by
  rw [← pass_whole,pick,Matrix.mul_assoc,pass_miss _ _ inter_subset_left,mul_zero]

structure Off (v : Vacuum D) (Λ I : Region d) (A : Op (D.V Λ)) : Prop where
  inside : I ⊆ Λ
  loc : Local D inside A
  keep : pass v Λ I * A = A
  kill : A * pass v Λ I = 0

lemma Off.miss (h : Off v Λ I A) : A * Rotation.miss v Λ I = A := by
  rw [Rotation.miss,Matrix.mul_sub,mul_one,h.kill,sub_zero]

lemma Off.blank (h : Off v Λ I A) (B : Op (D.V Λ)) : (v.state Λ).mean (B*A) = 0 := by
  rw [← insert_projection (pass_proj _ _ _) (pass_hit v Λ I),Matrix.mul_assoc,Matrix.mul_assoc,
    h.kill,mul_zero,mul_zero,State.mean_zero]

lemma signal (h : Off v Λ I A) (w : W ⊆ Λ) (T X : Region d) (ρ : State (D.V Λ))
    {Z : Op (D.V W)}
    (k : pass v Λ (I \ W) * A * pass v Λ (I \ W) = D.incl w Z * pass v Λ (I \ W)) :
    (v.state Λ).mean (first (D.incl w (source v ρ w T X)) A) =
    -ρ.mean (pass v Λ W * D.incl w Z * pick v Λ W T X) := by
  rw [first,State.mean_diff,h.blank,zero_sub,insert_local v h.loc w k,
    source,gen_mean _ (v.pure _) (pick_proj _ _ _ _ _) (pick_orthogonal _ _ _ _),
    State.onAlgebra_mean,map_mul,map_mul,pick_embed,pass_at v w]
  rfl

end Rotation
end Gibbs
