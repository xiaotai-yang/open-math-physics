import Gibbs.Open3.FullColumn

/-! # Exact patches on cuts without two caps and near the side face -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing Gibbs.Gauge
open Gibbs.Loop (Frame axes axis_count)
open scoped Classical symmDiff
namespace Gibbs.Open3
variable {d w m n L r : ℕ} {x y z : Site d} {i : Fin d} {t : ℤ} {Λ A C : Region d}
  {F : Frame d}
variable {V U : Box d} {I : Finset (Fin d)} {f : Forms.Field d}

lemma solve_in (p : Typed V I 1 f) (s : Forms.Sub U V)
    (j : Single U I ∨ Retracts U I) (e : ∀ x, Active U x → Forms.diff V I f x = 0) :
    ∃ g, Typed V I 0 g ∧ ∀ x, Active U x → Forms.diff V I g x = f x := by
  rcases j with j|j
  · exact local_potential p s j e
  have k : Forms.diff U I (limit (Active U) f) = 0 := by
    rw [restriction p s]
    funext x
    by_cases h : Active U x
    · exact (lim_at h _).trans (e _ h)
    exact lim_off h _
  obtain ⟨g,b,l⟩ := j.exactness (p.restrict U) k
  refine ⟨g,b.enlarge s,fun x a => ?_⟩
  rw [← b.consistent s a,l,lim_at a]

namespace Slab
variable {S : Slab d} {E Y : Region d} {s : Bits S.sites}

lemma missing_cap (v : ¬ Both S) (h : Forms.Sub U S.rel) :
    Single U S.dirs := by
  intro i _
  by_cases l : ∃ a, (U i).vertex a ∧ (U i).ban a
  · obtain ⟨a,q,u⟩ := l
    refine ⟨a,?_⟩
    intro t p w
    have b (x) (r : (U i).vertex x) : (S.rel i).vertex x :=
      ⟨r.1,(h.low _).trans r.2.1,r.2.2.trans (h.high _)⟩
    rw [h.ban] at w u
    rcases S.ban_ranges (b a q) u with ⟨m,e⟩|⟨m,e⟩ <;>
      rcases S.ban_ranges (b t p) w with ⟨g,f⟩|⟨g,f⟩
    · exact f.trans e.symm
    · exact (S.F.ik (m.symm.trans g)).elim
    · exact (S.F.ik (g.symm.trans m)).elim
    · subst i
      have l : S.lip S.F.k ≤ a ∧ a ≤ S.top S.F.k := (b a q).2
      have n : S.lip S.F.k ≤ t ∧ t ≤ S.top S.F.k := (b t p).2
      have l' : 0 ≤ S.lip S.F.k := by rw [low_k]; omega
      have n' : S.top S.F.k ≤ 2*(S.m : ℤ) := by rw [high_k]; omega
      by_contra i
      exact v ⟨by omega,by omega,by omega⟩
  exact ⟨0,fun _ a b => (l ⟨_,a,b⟩).elim⟩

lemma side_patch (l : (U S.F.i).vertex S.first) (h : Forms.Sub U S.rel) :
    Retracts U S.dirs := by
  refine ⟨S.F.i,S.mem_i,S.first,?_,?_,fun _ _ => l⟩
  · intro y _ b
    rw [h.ban] at b
    exact b.elim And.right (fun j => (S.F.ik j.1).elim)
  rw [h.ban]
  exact Or.inl ⟨rfl,rfl⟩

lemma copy_patch (p : Pins S.grid S.rel S.dirs (S.pins E) S.sites)
    (w : Single (cap S.rel z (r+1)) S.dirs ∨ Retracts (cap S.rel z (r+1)) S.dirs)
    (m : ∀ y ∈ Y, Near r z y)
    (e : ∀ y ∈ (S.checks E).read s, ¬ Near (r+2) z y) :
    ∃ g, (S.checks E).read g = ∅ ∧ Match Y g s := by
  let U := cap S.rel z (r+1)
  have u : Forms.Sub U S.rel := sub_cap _ _ _
  have t (y) (a : Active U y) : flux S.rel S.dirs s y = 0 := by
    apply S.local_flux p (S.held _ (u.active a))
    apply disjoint_left.mpr
    intro v k b
    obtain ⟨_,x,f,q⟩ := mem_hood.mp b
    rw [mem_singleton.mp f] at q
    exact e _ k ((cap_inside a).trans q)
  obtain ⟨g,q,k⟩ := solve_in (input_typed S.rel S.dirs s) u w t
  obtain ⟨v,v',b,_⟩ := p.copy_flat (s := s) (X := Y) q
    (fun _ a h => p.pin_zero h (fun n => e _ n ((m _ a).mono (by omega))))
    (fun _ a h => k _ (cap_active h.1 (m _ a)))
  exact ⟨v,v',b⟩

lemma ordinary (p : Pins S.grid S.rel S.dirs (S.pins E) S.sites)
    (l : r+1 < S.m ∨ ¬ Both S) (m : ∀ y ∈ Y, Near r z y)
    (e : ∀ y ∈ (S.checks E).read s, ¬ Near (r+2) z y) :
    ∃ g, (S.checks E).read g = ∅ ∧ Match Y g s :=
  copy_patch p (Or.inl (l.elim (fun h => S.single h z) (fun h =>
    missing_cap h (sub_cap _ _ _)))) m e

lemma side_near (p : Pins S.grid S.rel S.dirs (S.pins E) S.sites)
    (o : Active S.grid x)
    (h : z S.F.i - (r:ℤ) ≤ S.first ∧ S.first ≤ z S.F.i + (r:ℤ))
    (m : ∀ y ∈ Y, Near r z y)
    (e : ∀ y ∈ (S.checks E).read s, ¬ Near (r+2) z y) :
    ∃ g, (S.checks E).read g = ∅ ∧ Match Y g s := by
  have v := first_vertex o
  apply copy_patch p _ m e
  exact Or.inr (side_patch ⟨v.1,max_le v.2.1 (by omega),le_min v.2.2 (by omega)⟩
    (sub_cap _ _ _))

end Slab
end Gibbs.Open3
