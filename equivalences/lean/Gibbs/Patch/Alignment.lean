import Gibbs.Patch.Movement

/-! # Rotate the two available pieces of the layer, then exchange the patch -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Patch
variable {d R r s a k : ℕ} {Λ I S Q T U A B C W X Y : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

abbrev start (H : Sample d) := (reference H).prod (reference H)

lemma start_pure (H : Sample d) : Pure (start H) :=
  product_pure (pure_purification _) (pure_purification _)

def gateLoss (δ : ℝ) := 2*sqrt δ + δ

lemma align {D : Energy (Rep H.sites)} {o : I ⊆ H.sites} {l : Q ⊆ H.sites}
    (p : Joint H (vector H D) o δ)
    (q : Joint H (vector H (D.relabel (exchange _ W))) l δ) :
    ∃ (V : Op (Two H)) (v : V ∈ unitary (Op (Two H))), Fixed (region l) V ∧
      let u := (unitary _).mul_mem (perm_unitary (switch H.sites W)) v
      Joint H ((start H).conjBy u) o (gateLoss δ) := by
  obtain ⟨V,v,h,z⟩ := local_unitary (region l) (start_pure H)
    (vector_pure H (D.relabel (exchange _ W))) (Joint.iff.mp q).symm
  have k := perm_unitary (switch H.sites W)
  have m := ((together_rotate k v (start H)).symm.trans (rotate_close k z)).trans
    (switch_returns (W := W) D)
  refine ⟨V,v,h,?_⟩
  apply Joint.iff.mpr
  exact ((m.restrict (region o)).trans (Joint.iff.mp p)).relax (by unfold gateLoss;linarith)

theorem align_patch (b : Bounds F R J) (w : Ready F a k s δ)
    (p : 0 ≤ δ) (e : 6 ≤ k) (m : R ≤ s) (v : H ∈ F)
    (o : A ∪ B ∪ C ⊆ H.sites) (l : A ∪ T ∪ C ⊆ H.sites)
    (y : Small (H.sites \ A) (a*s)) (g : Apart (40*s) A C) (f : Apart (40*s) B T) :
    ∃ (V : Op (Two H)) (v : V ∈ unitary (Op (Two H))), Fixed (region l) V ∧
      let W := hood H.sites C (20*s)
      let u := (unitary _).mul_mem (perm_unitary (switch H.sites W)) v
      Joint H ((start H).conjBy u) o (gateLoss (pairError δ)) := by
  obtain ⟨D,j,q⟩ := pair_targets b w p e m v o l y g f
  exact align j q

end Patch
end Gibbs
