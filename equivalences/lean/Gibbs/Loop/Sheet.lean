import Gibbs.Loop.Stokes

/-! # A spin flip on a half sheet or a full sheet -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Decode
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Loop
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n : ℕ} {x y z : Site d} {a t : ℤ}
variable {F : Frame d} {c : Bool} {s u v : Bits (volume d n)} {f g : Forms.Field d}

def raised (F : Frame d) (c : Bool) (n : ℕ) (x : Site d) :=
  x F.k = level n ∧ (c = true ∨ level n < x F.i)
def sheet (F : Frame d) (c : Bool) (n : ℕ) : Bits (volume d n) :=
  fun x => decide (raised F c n x)
def field (F : Frame d) (c : Bool) (s : Bits (volume d n)) :=
  input (W F c n) (axes F) s
def wave (F : Frame d) (c : Bool) (n : ℕ) := field F c (sheet F c n)

lemma axis_degree (F : Frame d) (x : Site d) :
    degree (axes F) x = (if x F.i % 2 = 1 then 1 else 0) +
      (if x F.j % 2 = 1 then 1 else 0) + (if x F.k % 2 = 1 then 1 else 0) := by
  rw [degree,axes,filter_insert,filter_insert,filter_singleton]
  split_ifs <;> simp [F.ij,F.ik,F.jk]

lemma wave_value (u : x ∈ volume d n) (v : degree (axes F) x = 1) :
    wave F c n x = if raised F c n x then 1 else 0 := by
  rw [wave,field,input,limit,spin_at _ u,sheet,Gauge.val]
  by_cases h : raised F c n x
  · have p := active_level (F := F) (c := c) u (by rw [h.1,level_odd])
    simp [isEdge,p,v,h]
  · simp [h]

lemma plane_one (u : a%2 = 0) (v : t%2 = 1) :
    degree (axes F) (plane F a t) = 1 := by simp [axis_degree,u,v]

lemma wave_plane (u : (W F c n F.i).vertex a) (v : (W F c n F.k).edge t) :
    wave F c n (plane F a t) = if t = level n ∧ (c = true ∨ level n < a) then 1 else 0 := by
  obtain ⟨i,j,k⟩ := point_iff.mp u
  obtain ⟨l,p,q⟩ := edge_iff.mp v
  rw [wave_value (inside j k p.le q.le) (plane_one i l)]
  simp only [raised,first,third]

lemma line_flip (l : 0 < n) (u : (W F c n F.i).vertex a) :
    vertical F c n (wave F c n) a = if c = true ∨ level n < a then 1 else 0 := by
  have j : level n ∈ segment (W F c n F.k) (side n) :=
    mem_segment.mpr ⟨edge_iff.mpr ⟨level_odd n,level_between l⟩,(level_between l).2⟩
  rw [vertical,primitive,sum_eq_single_of_mem _ j,wave_plane u (mem_segment.mp j).1]
  · simp
  · intro t i h
    rw [wave_plane u (mem_segment.mp i).1,if_neg (fun g => h g.1)]


end Gibbs.Loop
