import Gibbs.Open3.Fill
import Gibbs.Loop.Frame

/-! # The physical slab and the relative box on every open cut -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing Gibbs.Gauge
open Gibbs.Loop (Frame axes axis_count)
open scoped Classical symmDiff
namespace Gibbs.Open3
variable {d w m n L r : ℕ} {x y z : Site d} {i : Fin d} {t : ℤ} {Λ A C : Region d}
  {F : Frame d}

structure Slab (d : ℕ) where
  F : Frame d
  m : ℕ
  y : Site d
  w : ℕ

def upEven (t : ℤ) := t + t%2
lemma upEven_even (t : ℤ) : upEven t % 2 = 0 := by unfold upEven; omega
lemma upEven_min (p : t % 2 = 0) {u : ℤ} (h : u ≤ t) : upEven u ≤ t := by unfold upEven; omega

namespace Slab
variable (S : Slab d)

def sites := cube S.y S.w
def dirs := axes S.F
def first := upEven (S.y S.F.i)
def lip (i : Fin d) := if i = S.F.k ∨ i ∉ S.dirs then max (S.y i) 0 else S.y i
def top (i : Fin d) :=
  if i = S.F.k then min (S.y i + S.w) (2*S.m)
  else if i ∈ S.dirs then S.y i + S.w else min (S.y i + S.w) 0
def bans : Bans d := fun i t =>
  (i = S.F.i ∧ t = S.first) ∨ (i = S.F.k ∧ (t ≤ 0 ∨ 2*S.m ≤ t))
def grid : Box d := fun i => ⟨S.lip i,S.top i,fun _ => False⟩
def rel : Box d := fun i => ⟨S.lip i,S.top i,S.bans i⟩

@[simp] lemma dirs_card : S.dirs.card = 3 := axis_count _
@[simp] lemma mem_i : S.F.i ∈ S.dirs := by simp [dirs,axes]
@[simp] lemma mem_j : S.F.j ∈ S.dirs := by simp [dirs,axes]
@[simp] lemma mem_k : S.F.k ∈ S.dirs := by simp [dirs,axes]
@[simp] lemma low_i : S.lip S.F.i = S.y S.F.i := by simp [lip,S.F.ik]
@[simp] lemma low_j : S.lip S.F.j = S.y S.F.j := by simp [lip,S.F.jk]
@[simp] lemma low_k : S.lip S.F.k = max (S.y S.F.k) 0 := by simp [lip]
@[simp] lemma high_i : S.top S.F.i = S.y S.F.i + S.w := by simp [top,S.F.ik]
@[simp] lemma high_j : S.top S.F.j = S.y S.F.j + S.w := by simp [top,S.F.jk]
@[simp] lemma high_k : S.top S.F.k = min (S.y S.F.k + S.w) (2*S.m) := by simp [top]

lemma low (i : Fin d) : S.y i ≤ S.lip i := by unfold lip;split <;> omega
lemma high (i : Fin d) : S.top i ≤ S.y i + S.w := by unfold top;split_ifs <;> omega

lemma holds : Holds S.grid S.sites := by
  intro x h
  exact mem_cube.mpr fun i => ⟨(S.low i).trans (h i).allows.1,
    (h i).allows.2.trans (S.high i)⟩

lemma active (h : Active S.rel x) : Active S.grid x := by
  intro i
  rcases h i with h|h
  · exact Or.inl ⟨h.1,not_false⟩
  exact Or.inr h

lemma held : Holds S.rel S.sites := fun _ i => S.holds _ (S.active i)

lemma sealed : Sealed S.rel (box S.bans S.y S.w) S.dirs := by
  refine ⟨⟨S.low,S.high,fun _ => rfl⟩,?_⟩
  intro i h t e u q v
  obtain ⟨a,b,c⟩ := e
  dsimp [box] at b c
  refine ⟨a,?_⟩
  by_cases k : i = S.F.k
  · subst i
    have l : 0 < u ∧ u < 2*S.m := by
      have g : ¬ S.bans S.F.k u := q.2
      unfold bans at g
      omega
    change S.lip S.F.k < t ∧ t < S.top S.F.k
    rw [S.low_k,S.high_k]
    have := q.1.1
    omega
  change S.lip i < t ∧ t < S.top i
  simp [lip,top,k,h,b,c]

lemma retracts : Retracts S.rel S.dirs := by
  refine ⟨S.F.i,S.mem_i,S.first,?_,Or.inl ⟨rfl,rfl⟩,?_⟩
  · intro t _ p
    exact p.elim And.right (fun h => (S.F.ik h.1).elim)
  intro t h
  change (S.grid S.F.i).vertex S.first
  refine ⟨upEven_even _,?_⟩
  change S.lip S.F.i ≤ S.first ∧ S.first ≤ S.top S.F.i
  rw [S.low_i]
  have w : ∃ b, (S.rel S.F.i).vertex b := h.elim (fun a => ⟨_,a.1⟩) (fun a => ⟨_,a.low⟩)
  obtain ⟨b,a,l,u⟩ := w
  change S.lip S.F.i ≤ b at l
  rw [S.low_i] at l
  exact ⟨by unfold first upEven;omega,(upEven_min a l).trans u⟩

lemma ban_ranges (u : (S.rel i).vertex t) (v : S.bans i t) :
    (i = S.F.i ∧ t = S.first) ∨ (i = S.F.k ∧ (t = 0 ∨ t = 2*S.m)) := by
  rcases v with h|⟨rfl,h⟩
  · exact Or.inl h
  have l : S.lip S.F.k ≤ t := u.2.1
  have b : t ≤ S.top S.F.k := u.2.2
  rw [S.low_k] at l
  rw [S.high_k] at b
  exact Or.inr ⟨rfl,by omega⟩

lemma single (h : r < S.m) (z : Site d) : Single (cap S.rel z r) S.dirs := by
  intro i _
  let U := cap S.rel z r
  by_cases l : ∃ a, (U i).vertex a ∧ (U i).ban a
  · obtain ⟨a,q,v⟩ := l
    refine ⟨a,?_⟩
    intro t p w
    have b (x) (u : (U i).vertex x) : (S.rel i).vertex x ∧
        z i - r ≤ x ∧ x ≤ z i + r :=
      ⟨⟨u.1,(le_max_left _ _).trans u.2.1,u.2.2.trans (min_le_left _ _)⟩,
       (le_max_right _ _).trans u.2.1,u.2.2.trans (min_le_right _ _)⟩
    obtain ⟨j,j'⟩ := b a q
    obtain ⟨k,k'⟩ := b t p
    rcases S.ban_ranges j v with ⟨m,e⟩|⟨m,e⟩ <;>
      rcases S.ban_ranges k w with ⟨g,f⟩|⟨g,f⟩
    · exact f.trans e.symm
    · exact (S.F.ik (m.symm.trans g)).elim
    · exact (S.F.ik (g.symm.trans m)).elim
    · omega
  exact ⟨0,fun _ a b => (l ⟨_,a,b⟩).elim⟩

lemma solvable : Solvable S.rel S.dirs S.sites :=
  S.sealed.solvable S.retracts S.dirs_card S.held

end Slab
end Gibbs.Open3
