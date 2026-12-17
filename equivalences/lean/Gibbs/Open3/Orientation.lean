import Gibbs.Open3.InTube

/-!
# Translations inside an isolated path tube

The line used for clearing a syndrome is on the side wall. On the tube
every other sheet flip agrees with a lift of the same orientation change.
-/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing Gibbs.Gauge
open Gibbs.Loop (Frame axes axis_count)
open scoped Classical symmDiff
namespace Gibbs.Open3
variable {d w m n L r : ℕ} {x y z : Site d} {i : Fin d} {t : ℤ} {Λ A C : Region d}
  {F : Frame d}
local infixl:64 " ⊻ " => combine
variable {E Y P : Region d} {s v : Bits Λ} {Z : Code Λ}

lemma zero_or_one (z : LineValue) : z = 0 ∨ z = 1 := by revert z;decide

lemma off_both (h : ∀ y ∈ Z.read s, ¬Near r z y)
    (e : ∀ y ∈ Z.read v, ¬Near r z y) :
    ∀ y ∈ Z.read (s ⊻ v), ¬Near r z y := by
  rw [Z.plus]
  exact fun _ i => (mem_symmDiff.mp i).elim (fun a => h _ a.1) (fun a => e _ a.1)

lemma match_right {u : Bits Λ} (h : Match Y v (s ⊻ u)) : Match Y (v ⊻ u) s := by
  intro x i
  rw [at_add,h _ i,← at_add,invol]

lemma add_live (l : Z.read s = ∅) (v : Bits Λ) : Z.read (s ⊻ v) = Z.read v := by
  rw [Z.plus,l,add_parts (disjoint_empty_left _),empty_union]

namespace Slab
variable {S : Slab d} {s : Bits S.sites}

/-- Local assumptions on the extended observation window Y. -/
structure Tube (S : Slab d) (E : Region d) (x z : Site d) (r : ℕ) (Y : Region d) : Prop where
  pins : Pins S.grid S.rel S.dirs (S.pins E) S.sites
  sub : S.edges ⊆ E
  path : S.vertical x
  covered : ∀ y ∈ S.path x, Near r z y
  window : ∀ y ∈ Y, Near r z y
  remote : ∀ y, y S.F.i = S.first → ¬Near (r+2) z y

namespace Tube
variable (u : Tube S E x z r Y)
include u

lemma sheet_away (j : t % 2 = 1) :
    ∀ y ∈ (S.checks E).read (S.sheet t), ¬Near (r+2) z y :=
  fun _ i => u.remote _ ((S.sheet_read u.pins u.sub j).mp i).2.1

lemma copy (e : ∀ y ∈ (S.checks E).read s, ¬ Near (r+2) z y) (j : S.parity x s = 0) :
    ∃ g, (S.checks E).read g = ∅ ∧ Match Y g s :=
  S.copy_zero u.pins u.path u.covered u.window e j

lemma translate (h : (S.rel S.F.k).edge t)
    (e : ∀ y ∈ (S.checks E).read s, ¬ Near (r+2) z y) (j : S.parity x s = 1) :
    ∃ g, (S.checks E).read g = (S.checks E).read (S.sheet t) ∧ Match Y g s := by
  obtain ⟨g,a,b⟩ := u.copy (off_both e (u.sheet_away h.1))
    (by rw [S.parity_add,j,S.parity_sheet u.path h,cancel])
  exact ⟨_,add_live a _,match_right b⟩

lemma classification (h : (S.rel S.F.k).edge t)
    (e : ∀ y ∈ (S.checks E).read s, ¬ Near (r+2) z y) :
    ∃ g, (S.checks E).read g = ∅ ∧
      (Match Y g s ∨ Match Y (g ⊻ S.sheet t) s) := by
  rcases zero_or_one (S.parity x s) with l|l
  · obtain ⟨g,a,b⟩ := u.copy e l
    exact ⟨g,a,Or.inl b⟩
  obtain ⟨g,a,b⟩ := u.translate h e l
  exact ⟨g ⊻ S.sheet t,by rw [(S.checks E).plus,a,symmDiff_self];rfl,Or.inr (by rwa [invol])⟩

lemma all_sheets (h : (S.rel S.F.k).edge t)
    (p : y ∈ (S.checks E).read (S.sheet t)) (a : ℤ) (l : (S.rel S.F.k).edge a) :
    ∃ g, (relax (S.checks E) y (S.sheet t)).read g = ∅ ∧ Match Y g (S.sheet a) := by
  obtain ⟨g,v,w⟩ := u.translate h (u.sheet_away l.1) (S.parity_sheet u.path l)
  exact ⟨g,relax_zero p v,w⟩

end Tube

lemma path_height (S : Slab d) (h : y ∈ S.path x) :
    (S.rel S.F.k).edge (y S.F.k) ∧ update x S.F.k (y S.F.k) = y := by
  obtain ⟨t,i,rfl⟩ := mem_image.mp h
  rw [update_self]
  exact ⟨(mem_segment.mp i).1,rfl⟩

lemma path_unique (S : Slab d) (h : y ∈ S.path x) (i : z ∈ S.path x)
    (e : y S.F.k = z S.F.k) : y = z :=
  (S.path_height h).2.symm.trans (by rw [e,(S.path_height i).2])

end Slab
end Gibbs.Open3
