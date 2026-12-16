import Gibbs.Loop.Frame

/-! # The box has room for the repairs and a vertical test -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Decode
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Loop
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n : ℕ} {x y z : Site d} {a t : ℤ}
variable {F : Frame d} {c : Bool} {s u v : Bits (volume d n)} {f g : Forms.Field d}

lemma contains (F : Frame d) (c : Bool) (n : ℕ) : Holds (W F c n) (volume d n) :=
  holds _ _ _

lemma inside (h : 0 ≤ a) (l : a ≤ side n) (u : 0 ≤ t) (v : t ≤ side n) :
    plane F a t ∈ volume d n := by
  refine mem_cube.mpr fun i => ?_
  simp only [plane,Pi.zero_apply]
  split_ifs <;> omega

lemma wide (F : Frame d) (h : 0 < n) : Wide (volume d n) n := by
  have u : (0:ℤ) ≤ side n := by omega
  refine ⟨plane F 0 0,inside le_rfl u le_rfl u,
    plane F (side n) 0,inside u le_rfl le_rfl u,?_⟩
  intro v
  have g := v F.i
  rw [first,first] at g
  unfold side at g
  omega

lemma fixes (F : Frame d) (c : Bool) (n : ℕ) : Repairs (model F c n) := by
  cases c
  · exact repair (axis_count F) (plain_sparse (side n) (side n))
  · exact repair (axis_count F) (plates_sparse F.k (Subset.refl (volume d n)))

lemma edge_iff {i : Fin d} : (W F c n i).edge t ↔ t % 2 = 1 ∧ 0 < t ∧ t < side n := by
  simp [W,box,Line.edge]

lemma point_iff {i : Fin d} : (W F c n i).vertex t ↔ t % 2 = 0 ∧ 0 ≤ t ∧ t ≤ side n := by
  simp [W,box,Line.vertex,Line.allows]

lemma ends {i : Fin d} : (W F c n i).vertex 0 ∧ (W F c n i).vertex (side n) := by
  simp [point_iff,side_even]

lemma unbanned {i : Fin d} (o : i ≠ F.k) (t : ℤ) : ¬(W F c n i).ban t := by
  cases c <;> simp [W,box,bans,plates,plain,o]

lemma active_level (u : x ∈ volume d n) (v : x F.k % 2 = 1) : Active (W F c n) x := by
  intro i
  have w := mem_cube.mp u i
  rw [Pi.zero_apply,zero_add] at w
  rcases Int.emod_two_eq_zero_or_one (x i) with e|e
  · have o : i ≠ F.k := by intro h;subst i;omega
    exact Or.inl ⟨point_iff.mpr ⟨e,w⟩,unbanned o _⟩
  · exact Or.inr (edge_iff.mpr ⟨e,by have := side_even n;omega⟩)


end Gibbs.Loop
