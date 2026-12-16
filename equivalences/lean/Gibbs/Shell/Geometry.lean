import Gibbs.Shell.Expansion

/-! # Separated shells commute for arbitrary noncommuting interactions -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shell
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Averaging
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {d R N n r s k : ℕ} {Λ I W S : Region d} {x y : Site d} {h : I.Nonempty}
  {a b c u v C D L J M T : ℝ}
  {A B K H : Op μ}
  {D₀ : Layout d} {U V X : Op (D₀.V Λ)} {i : I ⊆ Λ} {j : W ⊆ Λ}
  {G : Energy (Bits Λ)} {F : Family d} {Z : Sample d} {ε : ℝ}
open Front
open scoped Classical

variable {P : Site d → Op (D₀.V Λ)} {Y : Index d → Op (D₀.V Λ)}

lemma Expansion.series (e : Expansion D₀ P Y C a N) : Series Y a (items Λ N) := by
  refine ⟨fun p u => (e.placed p.1 (mem_product.mp u).1 p.2).1,e.bound,?_⟩
  intro p u q v b
  apply ((e.placed p.1 (mem_product.mp u).1 p.2).2).commutes
    (e.placed q.1 (mem_product.mp v).1 q.2).2
  refine disjoint_left.mpr fun x hx hy => b ?_
  exact (in_each.mp hx).2.trans (in_each.mp hy).2.symm

lemma Expansion.start (e : Expansion D₀ P Y C a N) (h : I.Nonempty)
    (w : Local D₀ i X) (s : ‖X‖ ≤ 2) : LocalStart Y (items Λ N) h X := by
  refine ⟨s,fun p u b => w.commutes (e.placed p.1 (mem_product.mp u).1 p.2).2 ?_⟩
  exact disjoint_left.mpr fun x k l => b.not_ge (radius_le h k (in_each.mp l).2.symm)

lemma Expansion.chop (e : Expansion D₀ P Y C a N) (w : S ⊆ Λ) :
    (∑ x ∈ Λ, P x) = Front.total Y C (items (Λ \ S) N) + ∑ x ∈ S, P x := by
  rw [e.sum sdiff_subset, sum_sdiff w]

end Gibbs.Shell
