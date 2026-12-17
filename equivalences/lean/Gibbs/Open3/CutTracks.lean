import Gibbs.Open3.Survival

/-! # Induced marked paths with the new pins removed -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d n T r : ℕ} {S : Slab d} {Λ A B E F P C X Y : Region d}
  {x y z : Site d} {Q : Bath.Index d}
namespace Slab

variable {U : Slab d}

def remaining (U : Slab d) (E P : Region d) :=
  (P ∩ U.sites) \ (U.checks E).cells

def retainedCenters (U : Slab d) (C : Region d) :=
  C.filter fun x => Both U ∧ U.vertical x

lemma remaining_sub : U.remaining E P ⊆ U.sites := sdiff_subset.trans inter_subset_right

lemma remaining_disjoint : Disjoint (U.checks E).cells (U.remaining E P) :=
  disjoint_left.mpr fun _ k j => (mem_sdiff.mp j).2 k

lemma Within.complete (u : Within U S) : Complete (U.checks S.edges) 50 120 :=
  fun _ _ i => u.representatives i

lemma Within.regular (u : Within U S) {H : Bath U.sites} (z : H.code = U.checks S.edges)
    (h : S.m = Slab.height H.n) : H.Regular := by
  constructor
  · rw [z]
    exact u.ground
  rw [z]
  exact u.copies (by rw [u.height,h,Slab.height];omega)

namespace Layout
variable (l : Layout S T n C)
include l

lemma pinned_fields (u : Within U S) :
    FieldPins (U.checks S.edges) (S.family C ∩ U.sites) :=
  FieldPins.of_degree u.pins fun _ i => u.axes_eq.symm ▸
    (S.mem_edge.mp (l.subset (mem_inter.mp i).1)).2

lemma full_remaining : S.remaining S.edges (S.family C) = S.family C := by
  have j : S.family C ⊆ S.sites := l.subset.trans (filter_subset _ _)
  rw [remaining,inter_eq_left.mpr j,sdiff_eq_self_of_disjoint l.separate]

lemma cut (u : Within U S) : Tracks U S.edges T n
    (U.remaining S.edges (S.family C)) (U.retainedCenters C) := by
  refine ⟨u.pins,u.edges_sub,u.height.trans l.height_eq,fun _ i => (mem_filter.mp i).2.1,
    fun _ i => (mem_filter.mp i).2.2,?_,?_,?_,?_⟩
  · intro x i
    rw [u.frame]
    exact l.layer _ (mem_filter.mp i).1
  · intro x i y j
    obtain ⟨k,b,h⟩ := mem_filter.mp i
    have f : FullLine U.rel U.dirs U.F.k x 0 (2*U.m) := h
    have v := live_edge u.pins (f.valid j)
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨family_has k ?_,(mem_filter.mp v.1).1⟩,v.2⟩
    rwa [← u.path_eq b l.both]
  · intro b y i
    obtain ⟨j,k⟩ := mem_sdiff.mp i
    obtain ⟨j,r⟩ := mem_inter.mp j
    obtain ⟨x,f,p⟩ := family_iff.mp j
    refine ⟨x,mem_filter.mpr ⟨f,b,u.column b (S.mem_edge.mp (l.subset j)) p r k⟩,?_⟩
    rwa [u.path_eq b l.both]
  exact fun _ i _ j => l.apart _ (mem_filter.mp i).1 _ (mem_filter.mp j).1

end Layout
end Slab
end Gibbs.Open3
