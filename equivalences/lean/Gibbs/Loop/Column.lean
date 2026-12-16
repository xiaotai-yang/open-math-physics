import Gibbs.Loop.Sheet

/-! # The half sheet changes only a distant column of plaquette terms -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Decode
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Loop
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n : ℕ} {x y z : Site d} {a t : ℤ}
variable {F : Frame d} {c : Bool} {s u v : Bits (volume d n)} {f g : Forms.Field d}

lemma previous {j : Fin d} (h : Active (W F c n) x) (a : degree (axes F) x = 2)
    (u : j ∈ axes F) (v : (W F c n j).edge (x j)) (b : (W F c n j).vertex t) :
    wave F c n (update x j t) = if raised F c n (update x j t) then 1 else 0 := by
  apply wave_value
  · refine mem_cube.mpr fun i => ?_
    by_cases q : i = j
    · subst i;rw [update_self];exact b.2
    · rw [update_of_ne q];exact (h _).allows
  rw [degree_at u,if_pos v.1] at a
  rw [degree_update u,if_neg (by have := b.1;omega)]
  omega

lemma same_flag {j : Fin d} (v : x j % 2 = 1)
    (h : ¬(x F.i = level n ∧ x F.k = level n ∧ c = false)) :
    raised F c n (update x j (x j-1)) ↔ raised F c n (update x j (x j+1)) := by
  unfold raised
  have l := level_odd n
  by_cases b : j = F.k
  · subst j
    simp only [update_self]
    exact iff_of_false (fun q => by have := q.1;omega) (fun q => by have := q.1;omega)
  simp only [update_of_ne (Ne.symm b)]
  by_cases z : j = F.i
  · subst j
    simp only [update_self]
    cases c <;> simp_all only [Bool.false_eq_true,false_or,true_or,and_true]
    omega
  rw [update_of_ne (Ne.symm z),update_of_ne (Ne.symm z)]

theorem column (h : x ∈ (model F c n).read (sheet F c n)) :
    x F.i = level n ∧ x F.k = level n ∧ c = false := by
  have g := (read_flux (W := W F c n) (I := axes F) (contains F c n)).mp h
  obtain ⟨p,r⟩ := flux_typed _ _ _ _ g
  obtain ⟨j,u,t⟩ := diff_use g
  have v := (dir_use t).1
  by_contra w
  apply t
  change dir (W F c n) j (wave F c n) x = 0
  rw [dir_val v,previous p r u v v.low,previous p r u v v.high]
  simp only [same_flag (c := c) v.1 w,cancel]

lemma flat_sheet (F : Frame d) (n : ℕ) :
    (model F true n).read (sheet F true n) = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ j => absurd (column j).2.2 (by decide)


end Gibbs.Loop
