import Gibbs.Patch.Buffers

/-! # Only terms near the edge of a swap matter

In units of the window width, the estimates need 9 for the affected
exterior, 20 for the swap neighborhood and 40 for separation.
-/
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

lemma hits (p : R ≤ s) (x : X ⊆ Λ) (m : Small X R) (a : Apart (40*s) A C)
    (h : ¬Disjoint X (hood Λ (A ∪ B ∪ C) (9*s)))
    (n : ¬ X ⊆ hood Λ C (20*s)) (w : ¬ Disjoint X (hood Λ C (20*s))) :
    ∃ y ∈ X, ∃ b ∈ B, Near (9*s) b y := by
  obtain ⟨y,u,v⟩ := not_disjoint_iff.mp h
  obtain ⟨_,b,l,g⟩ := mem_hood.mp v
  rcases mem_union.mp l with j | j
  · rcases mem_union.mp j with c | c
    · obtain ⟨z,k,d⟩ := not_disjoint_iff.mp w
      obtain ⟨_,e,f,t⟩ := mem_hood.mp d
      exact (a b c e f (((g.trans (m _ u _ k)).trans t.symm).mono (by omega))).elim
    exact ⟨y,u,b,c,g⟩
  · exact (n fun z k => mem_hood.mpr ⟨x k,b,j,(g.trans (m _ u _ k)).mono (by omega)⟩).elim

lemma buffers (p : R ≤ s) (a : Apart (40*s) A C) (b : Apart (40*s) B T) :
    Compatible Λ (hood Λ C (20*s)) (hood Λ (A ∪ B ∪ C) (9*s))
      (hood Λ (A ∪ T ∪ C) (9*s)) R := by
  intro X x m h k
  by_contra! q
  obtain ⟨y,u,z,l,g⟩ := hits p x m a h q.1 q.2
  obtain ⟨w,v,t,j,e⟩ := hits p x m a k q.1 q.2
  exact b z l t j (((g.trans (m _ u _ v)).trans e.symm).mono (by omega))

end Patch
end Gibbs
