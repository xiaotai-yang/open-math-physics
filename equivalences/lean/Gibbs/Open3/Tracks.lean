import Gibbs.Open3.LocalClass
import Gibbs.Open3.Accounting

/-! # Path centers and their disjoint neighborhoods -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d n T r : ℕ} {S : Slab d} {Λ A B E F P C X Y : Region d}
  {x y z : Site d} {Q : Bath.Index d}
namespace Slab

def height (n : ℕ) := 1000*(n+1)
def size (T : ℕ) := 2000+530*T
def reach (T n : ℕ) := size T * (n+1)
def buffer (T n : ℕ) := reach T n + 120*(n+1) + 2
def charge (T : ℕ) := 5000+530*T
def tube (S : Slab d) (T n : ℕ) (x : Site d) := hood S.sites {x} (reach T n)
def clear (T n : ℕ) (F : Region d) (x : Site d) :=
  ∀ y ∈ F, ¬Near (buffer T n+4) x y
def interior (S : Slab d) (T n : ℕ) (x : Site d) :=
  ∀ y, y S.F.i = S.first → ¬Near (buffer T n+2) x y

def chosen (S : Slab d) (T n : ℕ) (F C : Region d) :=
  C.filter (fun x => clear T n F x ∧ S.interior T n x)

structure Tracks (S : Slab d) (E : Region d) (T n : ℕ) (P C : Region d) : Prop where
  pins : Pins S.grid S.rel S.dirs (S.pins E) S.sites
  sub : S.edges ⊆ E
  height_eq : S.m = height n
  both : ∀ x ∈ C, Both S
  path : ∀ x ∈ C, S.vertical x
  layer : ∀ x ∈ C, x S.F.k = 1
  fields : ∀ x ∈ C, S.path x ⊆ P
  cover : Both S → ∀ y ∈ P, ∃ x ∈ C, y ∈ S.path x
  apart : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ Near (2*reach T n) x y

lemma first_layer (b : Both S) : (S.rel S.F.k).edge 1 :=
  b.edges.mpr ⟨by decide,by decide,by have := b.height;omega⟩

lemma reach_eq (T n : ℕ) : reach T n = 2*height n + Bath.band T n := by
  unfold reach size height Bath.band
  ring

lemma mem_tube : y ∈ S.tube T n x ↔ y ∈ S.sites ∧ Near (reach T n) x y := by
  simp [tube,mem_hood]

lemma buffer_covers (i : y ∈ S.tube T n x) (p : Near r y z) (h : r ≤ 120*(n+1)+2) :
    Near (buffer T n) x z :=
  ((mem_tube.mp i).2.trans p).mono (Nat.add_le_add_left h _)

lemma tube_small (S : Slab d) (T n : ℕ) (x : Site d) :
    Small (S.tube T n x) ((2 * size T)*(n+1)) := by
  intro y i z j
  rw [Nat.mul_assoc,two_mul]
  exact (mem_tube.mp i).2.symm.trans (mem_tube.mp j).2

lemma tube_in (v : y ∈ S.tube T n x) (q : z ∈ S.sites) (h : Near r y z)
    (e : r ≤ 120*(n+1)+2) : z ∈ hood S.sites {x} (buffer T n) :=
  mem_hood.mpr ⟨q,x,mem_singleton_self _,buffer_covers v h e⟩

namespace Tracks
variable (a : Tracks S E T n P C)
include a

lemma room : 50*n+3 < S.m := by rw [a.height_eq,height];omega

lemma center (i : x ∈ C) : x ∈ S.path x := by
  have b := a.both _ i
  have e := first_layer b
  have j := b.edges.mp e
  refine mem_image.mpr ⟨1,mem_segment.mpr ⟨e,j.2.2⟩,?_⟩
  exact (congrArg (update x S.F.k) (a.layer _ i).symm).trans (update_eq_self _ _)

lemma active (i : x ∈ C) : Active S.grid x :=
  S.active ((show FullLine S.rel S.dirs S.F.k x 0 (2*S.m) from a.path x i).valid (a.center i)).1

lemma path_near (i : x ∈ C) (j : y ∈ S.path x) : Near (2*height n) x y := by
  rw [← a.height_eq]
  exact (a.both _ i).line_near _ (by rw [a.layer _ i];decide)
    (by rw [a.layer _ i];have := (a.both _ i).height; omega) j

lemma path_tube (i : x ∈ C) : S.path x ⊆ S.tube T n x := by
  intro y j
  have u : FullLine S.rel S.dirs S.F.k x 0 (2*S.m) := a.path _ i
  exact mem_tube.mpr ⟨S.holds _ (S.active (u.valid j).1),
    (a.path_near i j).mono (by rw [reach_eq];omega)⟩

lemma apart_tubes : (C : Set (Site d)).PairwiseDisjoint (S.tube T n) := by
  intro x i y j h
  apply disjoint_left.mpr
  intro z u v
  exact a.apart _ i _ j h (by rw [two_mul]; exact (mem_tube.mp u).2.trans (mem_tube.mp v).2.symm)

lemma fields_tube (i : x ∈ C) : S.tube T n x ∩ P = S.path x := by
  refine Subset.antisymm ?_ (subset_inter (a.path_tube i) (a.fields _ i))
  intro y j
  obtain ⟨k,l⟩ := mem_inter.mp j
  obtain ⟨z,t,w⟩ := a.cover (a.both _ i) _ l
  by_cases e : x = z
  · rwa [e]
  exact (disjoint_left.mp (a.apart_tubes i t e) k (a.path_tube t w)).elim

lemma short_in (i : x ∈ C) (y' : y ∈ S.path x)
    (p : Q ∈ Bath.short S.sites (T*(n+1))) (q : y ∈ Bath.area Q) :
    Bath.area Q ⊆ S.tube T n x := by
  intro z u
  apply mem_tube.mpr
  rw [reach_eq]
  exact ⟨Bath.area_sub (Bath.short_sub p) u,(a.path_near i y').trans (Bath.short_width p _ q _ u)⟩

end Tracks
end Slab
end Gibbs.Open3
