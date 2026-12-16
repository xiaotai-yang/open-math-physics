import Gibbs.CompactChange.Transfer

/-! # Inside and outside neighborhoods on arbitrary finite samples -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace CompactChange
open Contraction
variable {d R r s a k : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

lemma far (I : Region d) (s : ℕ) : hood Λ (Λ \ hood Λ I s) s ⊆ Λ \ I := by
  intro x a
  obtain ⟨u,y,h,k⟩ := mem_hood.mp a
  exact mem_sdiff.mpr ⟨u,fun t => (mem_sdiff.mp h).2
    (mem_hood.mpr ⟨(mem_sdiff.mp h).1,x,t,k.symm⟩)⟩

lemma complement (m : S ⊆ Q) : Λ \ Q ⊆ Λ \ S := by
  intro x h
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun k => (mem_sdiff.mp h).2 (m k)⟩

lemma far_buffer (g : r+s ≤ k) :
    hood Λ (Λ \ hood Λ I k) s ⊆ Λ \ hood Λ I r := by
  intro x a
  obtain ⟨u,y,h,p⟩ := mem_hood.mp a
  refine mem_sdiff.mpr ⟨u,fun t => (mem_sdiff.mp h).2 ?_⟩
  obtain ⟨_,z,w,v⟩ := mem_hood.mp t
  exact mem_hood.mpr ⟨(mem_sdiff.mp h).1,z,w,(v.trans p.symm).mono g⟩

lemma empty_value {U : Region d} (t : T ⊆ H.sites) (h : T = ∅) (p : 0 ≤ δ) :
    Diameter H t U δ := by
  subst T
  intro B C X _ _
  obtain ⟨z,r⟩ := (Supported.of_local t X).scalar
  rw [Difference,r]
  have a (E : Exterior H.sites U) :
      E.value H.energy (z • (1 : Op H.Space)) = z := by
    change (E.energy H.energy).gibbs.mean (leftOp _ _ _) = _
    rw [map_smul,map_one,State.mean_smul,State.mean_one,mul_one]
  rw [a,a,sub_self,zero_div,norm_zero]
  exact p

lemma layer_small (b : BoundaryAt F a s δ) (v : H ∈ F) (p : 0 ≤ δ) (t : T ⊆ H.sites)
    (y : Small T (a*s)) (u : T ⊆ H.sites \ hood H.sites I s) :
    Diameter H t (H.sites \ I) δ := by
  rcases T.eq_empty_or_nonempty with h|h
  · exact empty_value t h p
  have z : hood H.sites T s ⊆ H.sites \ I := by
    intro x m
    obtain ⟨a,j,l,k⟩ := mem_hood.mp m
    exact mem_sdiff.mpr ⟨a,fun t => (mem_sdiff.mp (u l)).2
      (mem_hood.mpr ⟨(mem_sdiff.mp (u l)).1,x,t,k.symm⟩)⟩
  exact (Diameter.of_boundary (b H v T t h y) p).use z sdiff_subset

end CompactChange
end Gibbs
