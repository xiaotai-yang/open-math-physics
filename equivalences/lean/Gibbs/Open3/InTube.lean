import Gibbs.Open3.Sheet

/-! # A flat shift in a path tube is detected by the parity on the path -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing Gibbs.Gauge
open Gibbs.Loop (Frame axes axis_count)
open scoped Classical symmDiff
namespace Gibbs.Open3
variable {d w m n L r : ℕ} {x y z : Site d} {i : Fin d} {t : ℤ} {Λ A C : Region d}
  {F : Frame d}
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {U V : Box d} {I : Finset (Fin d)} {a b : ℤ}

lemma FullLine.mem (p : FullLine V I i x a b) (h : (V i).edge t) :
    update x i t ∈ line V i x b :=
  mem_image_of_mem _ (mem_segment.mpr ⟨h,by have := p.max _ h.high;omega⟩)

lemma FullLine.clipped (p : FullLine V I i x a b) (s : Forms.Sub U V)
    (h : ∀ y ∈ line V i x b, Active U y) :
    FullLine U I i x a b ∧ line U i x b = line V i x b := by
  have e (t) (j : (V i).edge t) : (U i).edge t := by
    have y := h _ (p.mem j) i
    rw [update_self] at y
    exact y.odd j.1
  have g (t) (j : (U i).vertex t) : (V i).vertex t :=
    ⟨j.1,(s.low i).trans j.2.1,j.2.2.trans (s.high i)⟩
  have u (t) (j : (U i).edge t) : (V i).edge t :=
    ⟨j.1,(s.low i).trans_lt j.2.1,j.2.2.trans_le (s.high i)⟩
  have q : (V i).edge (a+1) := by
    have := p.low.1
    have := p.high.1
    have := p.low.2.1
    have := p.high.2.2
    have := p.ends
    exact ⟨by omega,by omega,by omega⟩
  constructor
  · refine ⟨⟨by simpa using (e _ q).low,by simpa using (e _ p.top).high,
      by rw [s.ban];exact p.left,by rw [s.ban];exact p.right,
      fun t j l => p.both _ (g _ j) (by rwa [← s.ban])⟩,
      p.dir,fun t j => p.min _ (g _ j),fun t j => p.max _ (g _ j),p.ends,?_⟩
    exact fun t j => ⟨h _ (p.mem (u _ j)),(p.active _ (u _ j)).2⟩
  have f : segment (U i) b = segment (V i) b := by
    ext t
    simp only [mem_segment]
    exact and_congr ⟨u t,e t⟩ Iff.rfl
  rw [line,line,f]

namespace Slab
variable (S : Slab d) {E Y : Region d} {s v : Bits S.sites}

lemma extra (h : Active S.rel y) (l : i ∉ S.dirs) : y i = 0 := by
  have w : i ≠ S.F.k := fun j => l (j.symm ▸ S.mem_k)
  have u : S.lip i ≤ y i ∧ y i ≤ S.top i := (h i).allows
  simp [lip,top,w,l] at u
  omega

lemma aligned (h : S.vertical x) (u : Forms.Sub U S.rel) (a : Active U y)
    (j : i ∉ S.dirs) : y i = x i := by
  unfold vertical at h
  have t : i ≠ S.F.k := fun v => j (v.symm ▸ S.mem_k)
  have v := S.extra (h.active _ h.top).1 j
  rw [update_of_ne t] at v
  exact (S.extra (u.active a) j).trans v.symm

lemma local_flux (p : Pins S.grid S.rel S.dirs (S.pins E) S.sites)
    (h : x ∈ S.sites) (e : Disjoint ((S.checks E).read s) (hood S.sites {x} 1)) :
    flux S.rel S.dirs s x = 0 := by
  rw [← p.same_flux (fun y j l => p.pin_zero l fun v => disjoint_left.mp e v
    (mem_hood.mpr ⟨p.pins l,x,mem_singleton_self _,j⟩))]
  exact Classical.byContradiction fun i => disjoint_left.mp e (p.read.mpr (Or.inl i))
    (mem_hood.mpr ⟨h,x,mem_singleton_self _,near_self _ _⟩)

lemma zero_local
    (h : S.vertical x) (u : Forms.Sub U S.rel)
    (i : ∀ y ∈ S.path x, Active U y)
    (e : ∀ y, Active U y → flux S.rel S.dirs s y = 0) (j : S.parity x s = 0) :
    ∃ g, Typed S.rel S.dirs 0 g ∧
      ∀ y, Active U y → Forms.diff S.rel S.dirs g y = input S.rel S.dirs s y := by
  unfold vertical at h
  obtain ⟨m,r⟩ := h.clipped u i
  let f := limit (Active U) (input S.rel S.dirs s)
  have t : Typed U S.dirs 1 f := (input_typed _ _ _).restrict U
  have w : Forms.diff U S.dirs f = 0 := by
    unfold f
    rw [restriction (input_typed _ _ _) u]
    funext y
    by_cases a : Active U y
    · exact (lim_at a _).trans (e _ a)
    exact lim_off a _
  have z : period U S.F.k x (2*S.m) f = 0 := by
    rw [parity,period_sum] at j
    rw [period_sum,r,← j]
    exact sum_congr rfl fun y l => (lim_at (i _ l) _).trans (lim_at (h.valid l) _)
  obtain ⟨g,q,k⟩ := m.solve t w z (fun _ a _ j => S.aligned h u a j)
  refine ⟨g,q.enlarge u,fun y a => ?_⟩
  rw [← q.consistent u a,k]
  exact lim_at a _

/-- A zero-parity change whose defects avoid the enlarged tube is
indistinguishable on the tube from a genuine ground translation. -/
lemma copy_zero (p : Pins S.grid S.rel S.dirs (S.pins E) S.sites)
    (h : S.vertical x) (l : ∀ y ∈ S.path x, Near r z y) (m : ∀ y ∈ Y, Near r z y)
    (e : ∀ y ∈ (S.checks E).read s, ¬ Near (r+2) z y) (j : S.parity x s = 0) :
    ∃ g, (S.checks E).read g = ∅ ∧ Match Y g s := by
  let U := cap S.rel z (r+1)
  have u : Forms.Sub U S.rel := sub_cap _ _ _
  have i : ∀ y ∈ S.path x, Active U y := by
    unfold vertical at h
    exact fun _ a => cap_active (h.valid a).1 (l _ a)
  have t (y) (a : Active U y) : flux S.rel S.dirs s y = 0 := by
    apply S.local_flux p (S.held _ (u.active a))
    apply disjoint_left.mpr
    intro w k b
    obtain ⟨_,v,f,q⟩ := mem_hood.mp b
    rw [mem_singleton.mp f] at q
    exact e _ k ((cap_inside a).trans q)
  obtain ⟨g,q,k⟩ := S.zero_local h u i t j
  obtain ⟨v,v',b,_⟩ := p.copy_flat (s := s) (X := Y) q
    (fun _ a w => p.pin_zero w (fun n => e _ n ((m _ a).mono (by omega))))
    (fun _ a w => k _ (cap_active w.1 (m _ a)))
  exact ⟨v,v',b⟩

end Slab
end Gibbs.Open3
