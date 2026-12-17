import Gibbs.Open3.Layout

/-! # Edge checks and complete paths after restricting to a subcube -/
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

lemma extra_zero (h : Active S.grid x) {i : Fin d} (j : i ∉ S.dirs) : x i = 0 := by
  have e : i ≠ S.F.k := fun l => j (l.symm ▸ S.mem_k)
  have z : S.lip i ≤ x i ∧ x i ≤ S.top i := by
    rcases h i with u|u
    · exact u.1.2
    exact ⟨u.2.1.le,u.2.2.le⟩
  simp only [lip,top,e,j,not_false_eq_true,or_true,ite_true,ite_false] at z
  omega

lemma even_off {i : Fin d} (a : isEdge S.grid S.dirs x) (o : x S.F.k % 2 = 1)
    (e : i ≠ S.F.k) : x i % 2 = 0 := by
  by_cases j : i ∈ S.dirs
  · exact unique_dir a.2 S.mem_k o j e
  rw [extra_zero a.1 j];decide

namespace Within
variable (u : Within U S)
include u

lemma path_eq (b : Both U) (f : Both S) (x : Site d) : U.path x = S.path x := by
  rw [path,line,path,line,b.segment_eq,f.segment_eq,u.frame,u.height]

lemma stays (b : Both U) (a : isEdge S.grid S.dirs x) (o : x S.F.k % 2 = 1)
    (i : x ∈ U.sites) : isEdge U.grid U.dirs x := by
  refine ⟨(u.active_iff a.1).mpr ?_,by rw [u.axes_eq];exact a.2⟩
  intro y j
  apply mem_cube.mpr
  intro m
  by_cases k : m = S.F.k
  · have h : S.lip S.F.k < x S.F.k ∧ x S.F.k < S.top S.F.k := by
      rcases a.1 S.F.k with v|v
      · have := v.1.1;omega
      exact v.2
    rw [low_k,high_k] at h
    have l := b.low
    have r := b.high
    rw [low_k,u.frame] at l
    rw [high_k,u.frame,u.height] at r
    subst m
    have q := neighbor j S.F.k
    omega
  rw [(mem_filter.mp j).2 m (even_off a o k)]
  exact mem_cube.mp i m

lemma column (b : Both U) (a : isEdge S.grid S.dirs y) (p : y ∈ S.path x)
    (i : y ∈ U.sites) (k : y ∉ (U.checks S.edges).cells) : U.vertical x := by
  have h := S.path_height p
  have o := h.1.1
  have e := u.stays b a o i
  have f : y U.F.i ≠ U.first := fun j => k (mem_union_right _
    (mem_inter.mpr ⟨i,mem_union_left _ ((U.on_face u.edges_sub e).mpr j)⟩))
  have d : FullLine U.rel U.dirs U.F.k y 0 (2*U.m) := b.column e (by rwa [u.frame]) f
  refine ⟨d.toEnds,d.dir,d.min,d.max,d.ends,?_⟩
  intro t l
  have g : update x U.F.k t = update y U.F.k t := by
    rw [u.frame,← h.2,update_idem]
  rw [g]
  exact d.active t l

end Within
end Slab
end Gibbs.Open3
