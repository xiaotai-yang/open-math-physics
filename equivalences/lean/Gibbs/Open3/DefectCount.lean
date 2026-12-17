import Gibbs.Open3.Hardware
import Gibbs.Open3.Assets

/-! # Counting each pinned face on a cut, including intersections -/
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

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {K J : ℝ}

lemma kept_point (Λ E : Region d) : kept E point Λ = Λ ∩ E := by
  ext x
  simp [kept,point,and_comm]

lemma seen_union (A B : Region d) (s : Bits Λ) :
    seen (A ∪ B) live s = seen A live s ∪ seen B live s := filter_union _ _ _

lemma seen_inter (A B : Region d) (s : Bits Λ) :
    seen (A ∩ B) live s = seen A live s ∩ seen B live s := by
  ext x; simp only [seen,mem_filter,mem_inter]; tauto

lemma seen_sdiff (A B : Region d) (s : Bits Λ) :
    seen (A \ B) live s = seen A live s \ seen B live s := by
  ext x; simp only [seen,mem_filter,mem_sdiff]; tauto

namespace Within
variable (u : Within U S)
include u

lemma faces : kept (S.across S.edges) point U.sites =
    U.face S.edges ∪ kept S.credits S.rear U.sites := by
  have j : S.across S.edges = U.across S.edges := by rw [across,across,u.frame]
  rw [kept_point,credits,j]
  ext x
  simp only [face,kept,mem_filter,mem_union,mem_inter,rear,u.frame]
  have m : x ∈ U.across S.edges → cell (back S.F.i x) ⊆ U.sites → x ∈ U.sites :=
    fun i k => k (in_back (by rw [← u.frame];exact (mem_filter.mp i).2))
  have l : cell (back S.F.i x) ⊆ U.sites → cell (back S.F.i x) ⊆ S.sites :=
    fun h => h.trans u.sub
  tauto

lemma faces_disjoint : Disjoint (U.face S.edges) (kept S.credits S.rear U.sites) := by
  apply disjoint_left.mpr
  intro x i j
  apply (mem_filter.mp i).2
  rw [u.frame]
  exact (mem_filter.mp j).2

lemma caps_eq : kept (S.caps S.edges) point U.sites = U.sites ∩ U.caps S.edges := by
  rw [kept_point,caps,caps,u.frame,u.height]

lemma retained_flux (s : Bits U.sites) :
    seen (kept S.tiles cell U.sites) S.fault s = (code U.grid U.dirs U.sites).read s := by
  ext x
  rw [seen,mem_filter,kept,mem_filter]
  constructor
  · intro j
    exact (u.flux_cut (mem_filter.mp j.1.1).2 s).mpr ⟨j.1.2,j.2⟩
  intro j
  have h := (read_flux U.holds).mp j
  have a := u.subbox.active (flux_typed _ _ _ _ h).1
  have t := (u.flux_cut a s).mp j
  exact ⟨⟨mem_filter.mpr ⟨S.holds _ a,a⟩,t.1⟩,t.2⟩

lemma all_read (s : Bits U.sites) :
    (U.checks S.edges).read s =
      (code U.grid U.dirs U.sites).read s ∪ seen (U.pins S.edges) live s := by
  ext x
  rw [checks,u.pins.read,mem_union,read_flux U.holds,seen,mem_filter]
  rfl

lemma free_of_pins (s : Bits U.sites) :
    Disjoint ((code U.grid U.dirs U.sites).read s) (seen (U.pins S.edges) live s) :=
  disjoint_left.mpr fun _ i j => u.pins.no_pin ((read_flux U.holds).mp i) (mem_filter.mp j).1

lemma two_faces (s : Bits U.sites) :
    (U.checks S.edges).read s ∩ U.corners S.edges =
      seen (U.face S.edges) live s ∩ seen (U.sites ∩ U.caps S.edges) live s := by
  rw [← seen_inter]
  ext x
  have i : x ∈ U.face S.edges → x ∈ U.sites := fun k => (mem_inter.mp (mem_filter.mp k).1).1
  have l : x ∈ U.face S.edges → x ∈ U.pins S.edges := fun k => mem_union_left _ k
  simp only [mem_inter,corners,seen,mem_filter,checks,live]
  exact ⟨fun h => ⟨⟨h.2.1,i h.2.1,h.2.2⟩,(u.pins.read_pin (l h.2.1)).mp h.1⟩,
    fun h => ⟨(u.pins.read_pin (l h.1.1)).mpr h.2,h.1.1,h.1.2.2⟩⟩

end Within
end Slab
end Gibbs.Open3
