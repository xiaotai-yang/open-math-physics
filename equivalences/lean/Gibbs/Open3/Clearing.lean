import Gibbs.Open3.Tracks

/-!
# Completing the exceptional terms to whole tubes

A term missed by all the clear interiors is charged to a nearby
syndrome point, unless it belongs to the faster field-free tail.
-/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d n T r : ℕ} {S : Slab d} {Λ A B E F P C X Y : Region d}
  {x y z : Site d} {Q : Bath.Index d}
namespace Slab

variable {s : Bits S.sites} {δ : Bath.Index d → ℝ} {τ : Site d → ℝ}

structure Motion (S : Slab d) (E F : Region d) (s : Bits S.sites)
    (δ : Bath.Index d → ℝ) : Prop where
  read : (S.checks E).read s = F
  zero : ∀ Q ∈ Bath.book S.sites,
    (∀ x ∈ Bath.area Q, ∀ y ∈ F, ¬Near 50 x y) →
    ∀ u, (S.checks E).read u = ∅ → Match (hood S.sites (Bath.area Q) 2) u s → δ Q = 0

lemma clear_room (h : clear T n F x) (j : y ∈ S.tube T n x) :
    ∀ z ∈ F, ¬Near 50 y z := by
  intro z k v
  exact h z k ((buffer_covers j v (by omega)).mono (by omega))

lemma tube_far (i : S.interior T n x) (p : Pins S.grid S.rel S.dirs (S.pins E) S.sites)
    (v : S.edges ⊆ E) :
    Apart (120*n) (S.tube T n x) ((S.checks E).read (S.sheet 1)) := by
  intro y j z k u
  exact i z ((S.sheet_read p v (by decide : (1:ℤ)%2=1)).mp k).2.1
    ((buffer_covers j u (by omega)).mono (by omega))

lemma inside_clear (i : S.interior T n x)
    (p : Pins S.grid S.rel S.dirs (S.pins E) S.sites) (v : S.edges ⊆ E) :
    Disjoint (S.tube T n x) ((S.checks E).read (S.sheet 1)) :=
  disjoint_left.mpr (fun _ u k => tube_far i p v _ u _ k (near_self _ _))

lemma charge_radius (h : n+1 ≤ Gas.count Q) (T : ℕ) :
    2*height n+(buffer T n+4) ≤ charge T * Gas.count Q := by
  have e := Nat.mul_le_mul_left (charge T) h
  apply le_trans _ e
  unfold charge buffer reach size height
  rw [Nat.add_mul,Nat.add_mul]
  omega

lemma charge_at (T m : ℕ) (p : 0 < m) : 530*m+50 ≤ charge T * m := by
  rw [charge,Nat.add_mul]
  omega

lemma halo_near (i : Bath.area Q ⊆ S.tube T n x) (j : y ∈ hood S.sites (Bath.area Q) 2) :
    Near (buffer T n) x y := by
  obtain ⟨_,z,l,p⟩ := mem_hood.mp j
  exact buffer_covers (i l) p (by omega)

namespace Tracks
variable (a : Tracks S E T n P C)
include a

lemma geometry (i : x ∈ C) (v : S.interior T n x) :
    Tube S E x x (buffer T n) (hood S.sites {x} (buffer T n)) := by
  refine ⟨a.pins,a.sub,a.path _ i,fun y j => (a.path_near i j).mono ?_,?_,v⟩
  · rw [buffer,reach_eq]
    omega
  intro y j
  simpa [mem_hood] using (mem_hood.mp j).2

lemma ordinary_zero (h : Motion S E F s δ) (j : Q ∈ Bath.book S.sites)
    (e : ¬ReachesSet Bath.area Gas.count (charge T) F Q)
    (m : Gas.count Q < n+1 ∨ ¬Both S) : δ Q = 0 := by
  have y (z) (i : z ∈ Bath.area Q) (x) (u : x ∈ F) :
      ¬Near (530*Gas.count Q+50) z x :=
    fun l => e ⟨x,u,z,i,l.symm.mono (charge_at _ _ (Gas.count_pos j))⟩
  obtain ⟨z,i⟩ := Gas.populated j
  have z' : z ∈ Bath.area Q := i
  have cover (x) (k : x ∈ hood S.sites (Bath.area Q) 2) : Near (530*Gas.count Q+2) z x := by
    obtain ⟨_,t,l,v⟩ := mem_hood.mp k
    exact (Bath.book_small j _ z' _ l).trans v
  have r : 530*Gas.count Q + 2 + 1 < S.m ∨ ¬Both S := by
    rw [a.height_eq,height]
    exact m.imp_left (fun _ => by omega)
  have d (x) (l : x ∈ (S.checks E).read s) : ¬Near (530*Gas.count Q + 2 + 2) z x :=
    fun v => y _ z' _ (h.read ▸ l) (v.mono (by omega))
  obtain ⟨u,w,g⟩ := ordinary a.pins r cover d
  exact h.zero Q j (fun _ k _ m v => y _ k _ m (v.mono (by omega))) u w g

lemma boundary_zero (h : Motion S E F s δ) (j : Q ∈ Bath.book S.sites)
    (i : x ∈ C) (f : Bath.area Q ⊆ S.tube T n x) (l : clear T n F x)
    (b : ¬ S.interior T n x) : δ Q = 0 := by
  unfold interior at b
  push Not at b
  obtain ⟨y,e,g⟩ := b
  have p := g S.F.i
  rw [e] at p
  have w (z) (t : z ∈ hood S.sites (Bath.area Q) 2) : Near (buffer T n+2) x z :=
    (halo_near f t).mono (by omega)
  have v (z) (t : z ∈ (S.checks E).read s) : ¬Near (buffer T n+2+2) x z :=
    l z (h.read ▸ t)
  obtain ⟨u,o,k⟩ := side_near a.pins (a.active i) p w v
  exact h.zero Q j (fun _ r => clear_room l (f r)) u o k

lemma locate (h : Motion S E F s δ) (j : Q ∈ Bath.short S.sites (T*(n+1))) (p : δ Q ≠ 0)
    (e : ¬ReachesSet Bath.area Gas.count (charge T) F Q)
    (r : ¬Bath.Far P (n+1) Q) :
    ∃ x ∈ S.chosen T n F C, Bath.area Q ⊆ S.tube T n x := by
  have k : ¬(Gas.count Q < n+1 ∨ ¬Both S) :=
    fun v => p (a.ordinary_zero h (Bath.short_sub j) e v)
  have b := not_not.mp (not_or.mp k).2
  have t := not_lt.mp (not_or.mp k).1
  obtain ⟨y,v,u⟩ := not_disjoint_iff.mp (fun d => r ⟨d,t⟩)
  obtain ⟨x,i,o⟩ := a.cover b _ u
  have f := a.short_in i o j v
  have l : clear T n F x := fun z w g => e ⟨z,w,y,v,
    ((a.path_near i o).symm.trans g).symm.mono (charge_radius t T)⟩
  have z : S.interior T n x := by
    by_contra q
    exact p (a.boundary_zero h (Bath.short_sub j) i f l q)
  exact ⟨x,mem_filter.mpr ⟨i,l,z⟩,f⟩

lemma account (h : Motion S E F s δ)
    (g : ∀ x ∈ S.chosen T n F C, ∑ Q ∈ Bath.book (S.tube T n x), δ Q ≤ τ x) :
    Bath.Account S.sites P F (n+1) (T*(n+1)) (charge T) δ
      (S.chosen T n F C) (S.tube T n) τ := by
  refine ⟨fun _ _ => hood_sub,fun _ i _ j => a.apart_tubes (mem_filter.mp i).1
    (mem_filter.mp j).1,g,?_⟩
  intro Q j p v
  by_contra! k
  obtain ⟨x,i,t⟩ := a.locate h j p k.1 k.2
  exact v _ i t

end Tracks
end Slab
end Gibbs.Open3
