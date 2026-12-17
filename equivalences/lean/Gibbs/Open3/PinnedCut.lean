import Gibbs.Open3.Slab
import Gibbs.Gauge.Retention

/-! # The support subtraction selects the new left face of any cut -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing Gibbs.Gauge
open Gibbs.Loop (Frame axes axis_count)
open scoped Classical symmDiff
namespace Gibbs.Open3
variable {d w m n L r : ℕ} {x y z : Site d} {i : Fin d} {t : ℤ} {Λ A C : Region d}
  {F : Frame d}

def back (i : Fin d) (x : Site d) := update x i (x i-1)

lemma in_back (e : x i % 2 = 0) : x ∈ cell (back i x) := by
  have j : back i x i = x i - 1 := update_self _ _ _
  have u := Gauge.next (show back i x i % 2 = 1 from by omega)
    (t := x i) (by omega) (by omega)
  simpa [back] using u

lemma back_inj (i : Fin d) : Function.Injective (back i) := by
  intro x y e
  funext j
  have t := congrFun e j
  by_cases h : j = i
  · subst j
    simp [back] at t
    exact t
  simpa [back,update_of_ne h] using t

namespace Slab
variable (S : Slab d) {E : Region d}

def edges := S.sites.filter (isEdge S.grid S.dirs)
def across (E : Region d) := E.filter fun x => x S.F.i % 2 = 0
def caps (E : Region d) := E.filter fun x => x S.F.k = 0 ∨ x S.F.k = 2*(S.m : ℤ)
def face (E : Region d) :=
  (S.sites ∩ S.across E).filter fun x => ¬ cell (back S.F.i x) ⊆ S.sites
def pins (E : Region d) := S.face E ∪ (S.sites ∩ S.caps E)
def checks (E : Region d) := soft S.grid S.dirs (S.pins E) S.sites

lemma mem_edge : x ∈ S.edges ↔ isEdge S.grid S.dirs x :=
  ⟨fun j => (mem_filter.mp j).2,fun h => mem_filter.mpr ⟨S.holds _ h.1,h⟩⟩

lemma cell_inside (a : Active S.grid x) : cell x ⊆ S.sites := by
  have u : Active (box (fun _ _ => False) S.y S.w) x := by
    intro i
    rcases a i with v|v
    · exact Or.inl ⟨⟨v.1.1,(S.low i).trans v.1.2.1,v.1.2.2.trans (S.high i)⟩,not_false⟩
    · exact Or.inr ⟨v.1,(S.low i).trans_lt v.2.1,v.2.2.trans_le (S.high i)⟩
  exact inside u

lemma retained (a : Active S.grid x) (e : x S.F.i % 2 = 0) :
    cell (back S.F.i x) ⊆ S.sites ↔ x S.F.i ≠ S.first := by
  have u := mem_cube.mp (S.holds _ a) S.F.i
  have j : back S.F.i x S.F.i = x S.F.i - 1 := update_self _ _ _
  have v : back S.F.i x S.F.i % 2 = 1 := by omega
  have l := upEven_min e u.1
  unfold first upEven
  unfold upEven at l
  constructor
  · intro p
    have h := (mem_cube.mp (p (Gauge.next v (t := x S.F.i-2) (by omega) (by omega))) S.F.i).1
    rw [update_self] at h
    omega
  intro h y b
  apply mem_cube.mpr
  intro i
  have g := neighbor b i
  by_cases k : i = S.F.i
  · subst i
    omega
  have f : back S.F.i x i = x i := update_of_ne k _ _
  rw [f] at g
  rcases a i with t|t
  · rw [(mem_filter.mp b).2 i (by rw [f]; exact t.1.1),f]
    exact mem_cube.mp (S.holds _ a) i
  · have p : S.y i < x i := (S.low i).trans_lt t.2.1
    have q : x i < S.y i + S.w := t.2.2.trans_le (S.high i)
    omega

lemma first_even : S.first % 2 = 0 := upEven_even _

lemma on_face (l : S.edges ⊆ E) (e : isEdge S.grid S.dirs x) :
    x ∈ S.face E ↔ x S.F.i = S.first := by
  have u := l (S.mem_edge.mpr e)
  rw [face,mem_filter,mem_inter,across,mem_filter]
  refine ⟨fun p => Classical.byContradiction fun i =>
    p.2 ((S.retained e.1 p.1.2.2).mpr i),fun h => ?_⟩
  have k : x S.F.i % 2 = 0 := by rw [h,S.first_even]
  exact ⟨⟨S.holds _ e.1,u,k⟩,fun j => (S.retained e.1 k).mp j h⟩

lemma on_pins (l : S.edges ⊆ E) (e : isEdge S.grid S.dirs x) :
    x ∈ S.pins E ↔ x S.F.i = S.first ∨ x S.F.k = 0 ∨ x S.F.k = 2*(S.m : ℤ) := by
  simp only [pins,mem_union,S.on_face l e,mem_inter,caps,mem_filter,S.holds _ e.1,
    l (S.mem_edge.mpr e),true_and]

lemma rel_active (a : Active S.grid x) :
    Active S.rel x ↔ ¬ (x S.F.i = S.first ∨ x S.F.k = 0 ∨ x S.F.k = 2*(S.m : ℤ)) := by
  constructor
  · intro h
    rintro (v|v|v)
    · exact ((h _).even (by rw [v,S.first_even])).2 (Or.inl ⟨rfl,v⟩)
    · exact ((h _).even (by rw [v];decide)).2 (Or.inr ⟨rfl,Or.inl v.le⟩)
    · exact ((h _).even (by rw [v];omega)).2 (Or.inr ⟨rfl,Or.inr v.ge⟩)
  intro e i
  rcases a i with v|v
  · have u : (S.rel i).vertex (x i) := v.1
    refine Or.inl ⟨u,?_⟩
    intro w
    rcases S.ban_ranges u w with ⟨h,g⟩|⟨h,g⟩ <;> subst i
    · exact e (Or.inl g)
    exact e (Or.inr g)
  exact Or.inr v

lemma pinned (l : S.edges ⊆ E) (h : ∀ x ∈ E, degree S.dirs x = 1) :
    Pins S.grid S.rel S.dirs (S.pins E) S.sites := by
  refine ⟨S.holds,union_subset ((filter_subset _ _).trans inter_subset_left)
    inter_subset_left,?_,fun _ _ _ => Iff.rfl,?_,fun _ => S.active⟩
  · intro x i
    apply h
    rcases mem_union.mp i with k|k
    · exact (mem_filter.mp (mem_inter.mp (mem_filter.mp k).1).2).1
    exact (mem_filter.mp (mem_inter.mp k).2).1
  intro x
  constructor
  · intro e
    have u : isEdge S.grid S.dirs x := ⟨S.active e.1,e.2⟩
    exact ⟨u,fun k => (S.rel_active u.1).mp e.1 ((S.on_pins l u).mp k)⟩
  rintro ⟨u,v⟩
  exact ⟨(S.rel_active u.1).mpr (fun k => v ((S.on_pins l u).mpr k)),u.2⟩

end Slab
end Gibbs.Open3
