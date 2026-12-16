import Gibbs.Loop.Volume

/-! # Summing a column of flat plaquettes -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Decode
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Loop
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n : ℕ} {x y z : Site d} {a t : ℤ}
variable {F : Frame d} {c : Bool} {s u v : Bits (volume d n)} {f g : Forms.Field d}

def vertical (F : Frame d) (c : Bool) (n : ℕ) (f : Forms.Field d) (a : ℤ) :=
  primitive (W F c n F.k) (fun z => f (plane F a z)) (side n)

def insulated (F : Frame d) (n : ℕ) (f : Forms.Field d) :=
  ∀ x, f (plane F x 0) = 0 ∧ f (plane F x (side n)) = 0

lemma curl (e : Forms.diff (W F c n) (axes F) f = 0)
    (u : (W F c n F.i).edge a) (v : (W F c n F.k).edge t) :
    f (plane F (a-1) t) + f (plane F (a+1) t) =
      (W F c n F.k).diff (fun y => f (plane F a y)) t := by
  have h := congrFun e (plane F a t)
  have i : (W F c n F.i).edge (plane F a t F.i) := by rwa [first]
  have k : (W F c n F.k).edge (plane F a t F.k) := by rwa [third]
  have y : dir (W F c n) F.j f (plane F a t) = 0 := by
    rw [dir,second,diff_even (by decide)]
  rw [Forms.diff,sum_apply,axes,sum_insert (by simp [F.ij,F.ik]),sum_pair F.jk,
    y,zero_add,dir_val i,dir_val k,first,third,hor,hor,vert,vert,Pi.zero_apply] at h
  rw [diff_at v]
  exact add_right_cancel (h.trans (cancel _).symm)

lemma bottom_zero (F : Frame d) (c : Bool) (n : ℕ) (q : ℤ → 𝔹) :
    primitive (W F c n F.k) q 0 = 0 := by
  have l : segment (W F c n F.k) 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t j
    obtain ⟨u,v⟩ := mem_segment.mp j
    exact (edge_iff.mp u).2.1.asymm v
  rw [primitive,l,sum_empty]

lemma same_row (e : Forms.diff (W F c n) (axes F) f = 0)
    (h : insulated F n f) (u : (W F c n F.i).edge a) :
    vertical F c n f (a+1) = vertical F c n f (a-1) := by
  let q := fun t => f (plane F a t)
  have o := ends (F := F) (c := c) (n := n) (i := F.k)
  have b := telescope o.2 o.1 q
  rw [bottom_zero,add_zero,show q _ = 0 from (h _).2,show q _ = 0 from (h _).1,add_zero] at b
  have z : vertical F c n f (a-1) + vertical F c n f (a+1) = 0 := by
    rw [vertical,vertical,primitive,primitive,← sum_add_distrib,← b,primitive]
    exact sum_congr rfl fun t i => curl e u (mem_segment.mp i).1
  exact add_left_cancel (z.trans (cancel _).symm)

theorem stokes (e : Forms.diff (W F c n) (axes F) f = 0)
    (h : insulated F n f) : vertical F c n f (side n) = vertical F c n f 0 :=
  let a := ends (F := F) (c := c) (n := n) (i := F.i)
  constant a.1 a.2 (Int.natCast_nonneg _) (vertical F c n f) (fun _ => same_row e h)


end Gibbs.Loop
