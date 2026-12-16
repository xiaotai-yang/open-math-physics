import Gibbs.Patch.Local

/-! # Convert agreement on a thickening into accuracy on its core -/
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
variable {D : Energy (Rep H.sites)}

lemma remote (u : T ⊆ Λ) (r : ℕ) : T ⊆ Λ \ hood Λ (Λ \ hood Λ T r) r := by
  intro x a
  refine mem_sdiff.mpr ⟨u a,fun z => ?_⟩
  obtain ⟨_,y,k,l⟩ := mem_hood.mp z
  exact (mem_sdiff.mp k).2 (mem_hood.mpr ⟨(mem_sdiff.mp k).1,x,a,l.symm⟩)

lemma target (w : Ready F a k s δ) (p : 0 ≤ δ) (e : 6 ≤ k) (v : H ∈ F)
    (t : T ⊆ H.sites) (y : Small (H.sites \ T) (a*s))
    (h : Same H (hood_sub : hood H.sites T (9*s) ⊆ H.sites) D.mat) :
    Joint H (joined D left_right) t (pairError δ) := by
  let Q := hood H.sites T (9*s)
  have q : Q ⊆ H.sites := hood_sub
  have z : H.sites \ Q ⊆ H.sites \ T := complement (sub_hood t)
  have n : Same H (sdiff_subset : H.sites \ (H.sites \ Q) ⊆ H.sites) D.mat := by
    have j : H.sites \ (H.sites \ Q) ⊆ Q := (sdiff_sdiff_eq_self q).subset
    intro X
    have r := h (sites j X)
    rwa [← StarAlgHom.comp_apply,sites_trans] at r
  exact (both_copies w p e v sdiff_subset (fun _ g _ l => y _ (z g) _ (z l)) n).subset
    (remote t (9*s))

lemma output_size (y : Small (Λ \ A) r) (B C : Region d) :
    Small (Λ \ (A ∪ B ∪ C)) r := by
  have a : A ⊆ A ∪ B ∪ C := Subset.trans subset_union_left subset_union_left
  exact fun _ u _ v => y _ (complement a u) _ (complement a v)

theorem pair_targets (b : Bounds F R J) (w : Ready F a k s δ)
    (p : 0 ≤ δ) (e : 6 ≤ k) (m : R ≤ s) (v : H ∈ F)
    (o : A ∪ B ∪ C ⊆ H.sites) (l : A ∪ T ∪ C ⊆ H.sites)
    (y : Small (H.sites \ A) (a*s)) (g : Apart (40*s) A C) (f : Apart (40*s) B T) :
    ∃ D : Energy (Rep H.sites), Joint H (joined D left_right) o (pairError δ) ∧
      Joint H (joined (D.relabel (exchange _ (hood H.sites C (20*s)))) left_right)
        l (pairError δ) := by
  obtain ⟨D,q,t⟩ := mixed_inputs hood_sub hood_sub (b.range H v) (buffers m g f)
  exact ⟨D,target w p e v o (output_size y B C) q,target w p e v l (output_size y T C) t⟩

end Patch
end Gibbs
