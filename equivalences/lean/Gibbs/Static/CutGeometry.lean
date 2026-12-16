import Gibbs.Static.Cut

/-!
# Why every removed term is far from both tests
-/
open Finset Matrix
namespace Gibbs
variable {d : ℕ} {Λ X Y T : Region d} {r s R : ℕ}

lemma right_outside (hy : Y ⊆ Λ) (h : Apart r X Y) (u : s ≤ r) :
    Y ⊆ Λ \ hood Λ X s := by
  intro y b
  refine mem_sdiff.mpr ⟨hy b, ?_⟩
  intro k
  obtain ⟨_,x,a,n⟩ := mem_hood.mp k
  exact h x a y b (n.mono u)

/-- Use a buffer of width s and cut at distance s+R from X. -/
lemma crossing_disjoint (h : Apart r X Y) (u : 2*(s+R) ≤ r)
    (v : T ∈ crossing Λ (hood Λ X (s+R))) (w : Small T R) :
    Disjoint T (hood Λ (X ∪ Y) s) := by
  obtain ⟨z,k⟩ := mem_sdiff.mp v
  obtain ⟨nonempty,sub⟩ := mem_supports.mp z
  rw [Finset.disjoint_left]
  intro p hp hn
  obtain ⟨_,a,ha,n⟩ := mem_hood.mp hn
  apply k
  rcases mem_union.mp ha with hx | hy
  · apply mem_union_left
    refine mem_supports.mpr ⟨nonempty, ?_⟩
    intro q hq
    exact mem_hood.mpr ⟨sub hq,a,hx,n.trans (w p hp q hq)⟩
  · apply mem_union_right
    refine mem_supports.mpr ⟨nonempty, ?_⟩
    intro q hq
    refine mem_sdiff.mpr ⟨sub hq,?_⟩
    intro t
    obtain ⟨_,x,hx,nx⟩ := mem_hood.mp t
    exact h x hx a hy ((nx.trans (n.trans (w p hp q hq)).symm).mono (by omega))

theorem cut_away (S : Sample d) (b : RangeOn S.sites S.D R) (h : Apart r X Y)
    (u : 2*(s+R) ≤ r) :
    Away (hood S.sites (X ∪ Y) s)
      ((S.sever (hood_sub (Λ := S.sites) (X := X) (r := s+R))).mat - S.energy.mat) := by
  rw [Sample.sever_change]
  apply Away.neg
  apply Away.sum
  intro T v
  have k := (mem_sdiff.mp v).1
  by_cases z : S.D T = 0
  · intro hT A
    rw [term_eq (mem_supports.mp k).2, z, map_zero]
    exact Commute.zero_left _
  exact term_away (mem_supports.mp k).2 (crossing_disjoint h u v (b _ k z))

end Gibbs
