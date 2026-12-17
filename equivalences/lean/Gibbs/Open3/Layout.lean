import Gibbs.Open3.FlipCost
import Gibbs.Open3.Restriction
import Gibbs.Open3.PinFields

/-! # Marking separated columns on an original slab -/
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

def family (S : Slab d) (C : Region d) := C.biUnion S.path

structure Layout (S : Slab d) (T n : ℕ) (C : Region d) : Prop where
  height_eq : S.m = height n
  both : Both S
  center : ∀ x ∈ C, isEdge S.grid S.dirs x
  layer : ∀ x ∈ C, x S.F.k = 1
  far : ∀ x ∈ C, S.first + (buffer T n : ℤ) + 4 < x S.F.i
  apart : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ Near (2*reach T n) x y

lemma full (S : Slab d) : Within S S := ⟨rfl,rfl,Subset.refl _⟩

lemma live_edge (p : Pins S.grid S.rel S.dirs (S.pins E) S.sites)
    (e : isEdge S.rel S.dirs x) :
    x ∈ S.edges ∧ x ∉ (S.checks E).cells := by
  obtain ⟨h,k⟩ := (p.relative _).mp e
  refine ⟨S.mem_edge.mpr h,?_⟩
  intro i
  rcases mem_union.mp i with j|j
  · exact  (by decide : (1:ℕ) ≠ 2) (h.2.symm.trans (mem_filter.mp j).2.2)
  exact k (mem_inter.mp j).2

lemma family_iff : y ∈ S.family C ↔ ∃ x ∈ C, y ∈ S.path x := mem_biUnion

lemma family_has (i : x ∈ C) : S.path x ⊆ S.family C :=
  fun _ j => family_iff.mpr ⟨x,i,j⟩

namespace Layout
variable (l : Layout S T n C)
include l

lemma path (i : x ∈ C) : S.vertical x :=
  l.both.column (l.center _ i) (by rw [l.layer x i];decide) (by have := l.far x i;omega)

lemma tracks : Tracks S S.edges T n (S.family C) C :=
  ⟨(full S).pins,Subset.refl _,l.height_eq,fun _ _ => l.both,fun _ => l.path,l.layer,
    fun _ => family_has,fun _ _ => family_iff.mp,l.apart⟩

lemma edge (i : x ∈ S.family C) :
    x ∈ S.edges ∧ x ∉ (S.checks S.edges).cells := by
  obtain ⟨y,j,u⟩ := family_iff.mp i
  have v : FullLine S.rel S.dirs S.F.k y 0 (2*S.m) := l.path j
  exact live_edge l.tracks.pins (v.valid u)

lemma subset : S.family C ⊆ S.edges := fun _ i => (l.edge i).1

lemma separate : Disjoint (S.family C) (S.checks S.edges).cells :=
  disjoint_left.mpr fun _ i => (l.edge i).2

lemma boundary : S.side S.edges ⊆ S.edges := by
  intro x i
  have w := (S.sheet_read l.tracks.pins (Subset.refl _) (by decide : (1:ℤ)%2=1)).mp i
  exact S.mem_edge.mpr w.1

lemma disjoint : Disjoint (S.side S.edges) (S.family C) :=
  Disjoint.mono_left ((S.checks S.edges).sub _) l.separate.symm

lemma inside : S.Inside S.edges T n C := by
  intro x i
  have b := l.far _ i
  constructor
  · intro y j k
    have e := ((S.sheet_read l.tracks.pins (Subset.refl _) (by decide : (1:ℤ)%2=1)).mp j).2.1
    have := k S.F.i
    omega
  intro y e k
  have := k S.F.i
  omega

end Layout
end Slab
end Gibbs.Open3
