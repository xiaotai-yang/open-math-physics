import Gibbs.Open3.Orientation

/-! # Columns surviving an arbitrary open cut -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing Gibbs.Gauge
open Gibbs.Loop (Frame axes axis_count)
open scoped Classical symmDiff
namespace Gibbs.Open3
variable {d w m n L r : ℕ} {x y z : Site d} {i : Fin d} {t : ℤ} {Λ A C : Region d}
  {F : Frame d}

lemma same_degree {I : Finset (Fin d)} (l : i ∈ I)
    (e : t % 2 = x i % 2) : degree I (update x i t) = degree I x := by
  rw [degree_update l,degree_at l x,e]

namespace Slab
variable {S : Slab d} {E : Region d} {p : Site d}

structure Both (S : Slab d) : Prop where
  low : S.lip S.F.k = 0
  high : S.top S.F.k = 2*(S.m:ℤ)
  height : 0 < S.m

lemma first_vertex (h : Active S.grid x) : (S.grid S.F.i).vertex S.first := by
  have w : ∃ b, (S.grid S.F.i).vertex b :=
    (h S.F.i).elim (fun a => ⟨_,a.1⟩) (fun a => ⟨_,a.low⟩)
  obtain ⟨b,e,l,u⟩ := w
  change S.lip S.F.i ≤ b at l
  rw [S.low_i] at l
  refine ⟨S.first_even,?_,(upEven_min e l).trans u⟩
  change S.lip S.F.i ≤ S.first
  rw [S.low_i]
  unfold first upEven
  omega

lemma Both.ends (h : Both S) : Ends (S.rel S.F.k) 0 (2*S.m) := by
  refine ⟨⟨by decide,?_,?_⟩,⟨by omega,?_,?_⟩,Or.inr ⟨rfl,Or.inl le_rfl⟩,
    Or.inr ⟨rfl,Or.inr le_rfl⟩,?_⟩
  · exact h.low.le
  · exact le_trans (by omega : (0:ℤ) ≤ 2*S.m) h.high.ge
  · exact h.low.le.trans (by omega : (0:ℤ) ≤ 2*S.m)
  · exact h.high.ge
  intro t j q
  exact ((S.ban_ranges j q).resolve_left (fun i => S.F.ik i.1.symm)).2

lemma Both.edges (h : Both S) :
    (S.rel S.F.k).edge t ↔ t%2 = 1 ∧ 0 < t ∧ t < 2*(S.m:ℤ) := by
  change t%2 = 1 ∧ S.lip S.F.k < t ∧ t < S.top S.F.k ↔ _
  rw [h.low,h.high]

lemma Both.column (h : Both S) (a : isEdge S.grid S.dirs x) (o : x S.F.k % 2 = 1)
    (w : x S.F.i ≠ S.first) : S.vertical x := by
  refine ⟨h.ends,S.mem_k,fun t i => h.low.ge.trans i.2.1,
    fun t i => i.2.2.trans h.high.le,by have := h.height;omega,?_⟩
  intro t j
  have g : Active S.grid (update x S.F.k t) := a.1.update (Or.inr j)
  have l := h.edges.mp j
  refine ⟨(S.rel_active g).mpr ?_,(same_degree S.mem_k (j.1.trans o.symm)).trans a.2⟩
  rw [update_self,update_of_ne S.F.ik]
  exact not_or.mpr ⟨w,not_or.mpr ⟨l.2.1.ne',l.2.2.ne⟩⟩

lemma Both.wall (h : Both S) (l : S.edges ⊆ E)
    (p : Pins S.grid S.rel S.dirs (S.pins E) S.sites)
    (v : S.vertical x) (e : (S.rel S.F.k).edge t) :
    update (update x S.F.k t) S.F.i S.first ∈ (S.checks E).read (S.sheet t) := by
  unfold vertical at v
  have j := v.active t e
  have q := S.active j.1
  have o : update x S.F.k t S.F.k % 2 = 1 := by rw [update_self];exact e.1
  have u := unique_dir j.2 S.mem_k o S.mem_i S.F.ik
  rw [S.sheet_read p l (h.edges.mp e).1]
  refine ⟨⟨q.update (Or.inl ⟨first_vertex q,not_false⟩),
    (same_degree S.mem_i (S.first_even.trans u.symm)).trans j.2⟩,update_self _ _ _,?_⟩
  rw [update_of_ne S.F.ik.symm,update_self]

lemma Both.segment_eq (h : Both S) :
    segment (S.rel S.F.k) (2*S.m) =
      (range S.m).image (fun i : ℕ => 2*(i:ℤ)+1) := by
  ext u
  rw [mem_segment,h.edges,mem_image]
  constructor
  · intro g
    exact ⟨(u/2).toNat,mem_range.mpr (by omega),by omega⟩
  rintro ⟨v,j,rfl⟩
  rw [mem_range] at j
  omega

lemma Both.path_card (h : Both S) (x : Site d) : (S.path x).card = S.m := by
  rw [path,line,h.segment_eq,card_image_of_injective,card_image_of_injective,card_range]
  · exact fun i j e => by omega
  exact fun i j e => by simpa using congrFun e S.F.k

lemma Both.line_near (h : Both S) (x : Site d) (a : 0 ≤ x S.F.k)
    (b : x S.F.k ≤ 2*(S.m:ℤ)) (j : y ∈ S.path x) : Near (2*S.m) x y := by
  obtain ⟨t,i,rfl⟩ := mem_image.mp j
  have p := h.edges.mp (mem_segment.mp i).1
  intro l
  by_cases w : l = S.F.k
  · subst l;rw [update_self];omega
  rw [update_of_ne w];omega

end Slab
end Gibbs.Open3
