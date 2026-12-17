import Gibbs.Open3.PinnedCut

/-! # Restricting the checks to an arbitrary subcube -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing Gibbs.Gauge
open Gibbs.Loop (Frame axes axis_count)
open scoped Classical symmDiff
namespace Gibbs.Open3
variable {d w m n L r : ℕ} {x y z : Site d} {i : Fin d} {t : ℤ} {Λ A C : Region d}
  {F : Frame d}
namespace Slab
variable {S T : Slab d}

structure Within (T S : Slab d) : Prop where
  frame : T.F = S.F
  height : T.m = S.m
  sub : T.sites ⊆ S.sites

namespace Within
variable (u : Within T S)
include u
lemma axes_eq : T.dirs = S.dirs := by rw [dirs,dirs,u.frame]

lemma bounds (i : Fin d) : S.y i ≤ T.y i ∧ T.y i + T.w ≤ S.y i + S.w := by
  have h := box_sub u.sub (fun _ _ => False)
  exact ⟨h.low i,h.high i⟩

lemma subbox : Forms.Sub T.grid S.grid := by
  refine ⟨?_,?_,fun _ => rfl⟩
  · intro i
    have := u.bounds i
    simp only [grid,lip,u.axes_eq,u.frame]
    split <;> omega
  intro i
  have := u.bounds i
  simp only [grid,top,u.axes_eq,u.frame,u.height]
  split_ifs <;> omega

lemma edges_sub : T.edges ⊆ S.edges := by
  intro x i
  obtain ⟨h,e⟩ := T.mem_edge.mp i
  rw [u.axes_eq] at e
  exact S.mem_edge.mpr ⟨u.subbox.active h,e⟩

lemma active_iff (a : Active S.grid x) : Active T.grid x ↔ cell x ⊆ T.sites := by
  refine ⟨T.cell_inside,?_⟩
  intro h i
  rcases a i with v|v
  · have p := mem_cube.mp (h (center x)) i
    have q : S.lip i ≤ x i ∧ x i ≤ S.top i := v.1.2
    refine Or.inl ⟨⟨v.1.1,?_⟩,not_false⟩
    change T.lip i ≤ x i ∧ x i ≤ T.top i
    simp only [lip,top,u.axes_eq,u.frame,u.height] at q ⊢
    split_ifs at * <;> omega
  · have p := mem_cube.mp (h (Gauge.next v.1 le_rfl (by omega))) i
    have r := mem_cube.mp (h (Gauge.next v.1 (by omega) le_rfl)) i
    rw [update_self] at p r
    have q : S.lip i < x i ∧ x i < S.top i := v.2
    refine Or.inr ⟨v.1,?_⟩
    change T.lip i < x i ∧ x i < T.top i
    simp only [lip,top,u.axes_eq,u.frame,u.height] at q ⊢
    split_ifs at * <;> omega

lemma flux_cut (a : Active S.grid x) (s : Bits T.sites) :
    x ∈ (code T.grid T.dirs T.sites).read s ↔
      cell x ⊆ T.sites ∧ flux S.grid S.dirs s x ≠ 0 := by
  rw [read_flux T.holds,u.axes_eq,flux_sub u.subbox]
  constructor
  · intro h
    exact ⟨(u.active_iff a).mp (lim_use h).1,(lim_use h).2⟩
  rintro ⟨l,e⟩
  rwa [lim_at ((u.active_iff a).mpr l)]

lemma pins : Pins T.grid T.rel T.dirs (T.pins S.edges) T.sites :=
  T.pinned u.edges_sub (fun _ i => u.axes_eq.symm ▸ (S.mem_edge.mp i).2)

lemma ground : Ground (T.checks S.edges) 6 := u.pins.ground T.retracts

lemma copies (h : 50*n + 3 < T.m) : Copies (T.checks S.edges) T.sites 2 6 50 120 n :=
  u.pins.copies fun z _ l => T.single (l.trans_lt h) z

lemma representatives {s : Bits T.sites} (i : C ∈ Dilute.parts (Polymer.grid id 50)
    ((T.checks S.edges).read s)) : Realized (T.checks S.edges) 120 C :=
  u.pins.realized T.solvable i

end Within
end Slab
end Gibbs.Open3
