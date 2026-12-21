import JointAreaLaws.Geometry
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
The metric is computed in the entire rectangular box. A crossing of a long
interaction is charged to an ordinary grid edge, even for disconnected cuts.
-/
namespace JointAreaLaws.Box
open Finset

variable {D d : ℕ} (Λ : Box D d)

theorem distance_symm (x y : Λ.Point) : Λ.distance x y = Λ.distance y x :=
  sum_congr rfl fun _ _ => Nat.dist_comm _ _

@[simp] theorem distance_self (x : Λ.Point) : Λ.distance x x = 0 := by simp [distance]

theorem coord_le (x y : Λ.Point) (i : Fin D) :
    Nat.dist (x i).val (y i).val ≤ Λ.distance x y :=
  single_le_sum (f := fun j => Nat.dist (x j).val (y j).val)
    (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem distance_triangle (x y z : Λ.Point) :
    Λ.distance x z ≤ Λ.distance x y + Λ.distance y z := by
  rw [distance, distance, distance, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold Nat.dist
  omega

theorem distance_zero {x y : Λ.Point} (h : Λ.distance x y = 0) : x = y := by
  funext i
  exact Fin.ext (Nat.eq_of_dist_eq_zero (Nat.eq_zero_of_le_zero ((Λ.coord_le x y i).trans_eq h)))

private theorem step_coordinate {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    ∃ c : Fin n, Nat.dist a.val c.val = 1 ∧
      Nat.dist c.val b.val + 1 = Nat.dist a.val b.val := by
  by_cases e : a.val < b.val
  · refine ⟨⟨a.val+1,by omega⟩,?_,?_⟩ <;> simp only [Nat.dist] <;> omega
  · refine ⟨⟨a.val-1,by omega⟩,?_,?_⟩ <;> simp only [Nat.dist] <;> omega

theorem step_towards {x y : Λ.Point} (h : x ≠ y) :
    ∃ z : Λ.Point, Λ.distance x z = 1 ∧ Λ.distance z y + 1 = Λ.distance x y := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! he
    exact h (funext he)
  obtain ⟨c,hc,he⟩ := step_coordinate _ _ hi
  let z := Function.update x i c
  have hz : z i = c := Function.update_self _ _ _
  have hz' : ∀ j, j ≠ i → z j = x j := fun j hj => Function.update_of_ne hj _ _
  refine ⟨z,?_,?_⟩
  · rw [distance, sum_eq_single i, hz, hc]
    · intro j _ hj
      rw [hz' j hj, Nat.dist_self]
    · simp
  · rw [distance, distance, ← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ (fun j => Nat.dist (x j).val (y j).val) (mem_univ i), hz,
      add_right_comm, he]
    congr 1
    exact sum_congr rfl fun j hj => by rw [hz' j (mem_erase.mp hj).1]

def edges (A : Λ.Region) : Finset (Λ.Point × Λ.Point) :=
  univ.filter fun e => e.1 ∈ A ∧ e.2 ∉ A ∧ Λ.distance e.1 e.2 = 1

def ball (x : Λ.Point) (R : ℕ) : Λ.Region := univ.filter fun y => Λ.distance x y ≤ R

theorem first_exit (A : Λ.Region) (x y : Λ.Point) (hx : x ∈ A) (hy : y ∉ A) :
    ∃ e ∈ Λ.edges A, Λ.distance e.1 x < Λ.distance x y := by
  induction h : Λ.distance x y using Nat.strong_induction_on generalizing x with
  | h k ih =>
    obtain ⟨z,hz,he⟩ := Λ.step_towards (show x ≠ y from fun q => hy (q ▸ hx))
    by_cases ha : z ∈ A
    · obtain ⟨e,hed,hlt⟩ := ih (Λ.distance z y) (by omega) z ha rfl
      refine ⟨e,hed,?_⟩
      have ht := Λ.distance_triangle e.1 z x
      rw [Λ.distance_symm z x] at ht
      omega
    · refine ⟨(x,z),mem_filter.mpr ⟨mem_univ _,hx,ha,hz⟩,?_⟩
      simp only [distance_self]
      omega

theorem ball_card (x : Λ.Point) (R : ℕ) : (Λ.ball x R).card ≤ (2*R+1)^D := by
  let S := Λ.ball x R
  have h (y : ↥S) (i : Fin D) : Nat.dist (x i).val (y.val i).val ≤ R :=
    (Λ.coord_le x y.val i).trans (mem_filter.mp y.property).2
  let code (y : ↥S) (i : Fin D) : Fin (2*R+1) :=
    ⟨(y.val i).val + R - (x i).val,by have hu := h y i; unfold Nat.dist at hu; omega⟩
  have inj : Function.Injective code := by
    intro y z hyz
    apply Subtype.ext
    funext i
    apply Fin.ext
    have he := congrArg Fin.val (congrFun hyz i)
    have h₁ := h y i
    have h₂ := h z i
    simp only [code, Nat.dist] at he h₁ h₂
    omega
  simpa [S, Fintype.card_fun] using Fintype.card_le_of_injective code inj

def collar (A : Λ.Region) (R : ℕ) := (Λ.edges A).biUnion fun e => Λ.ball e.1 R

theorem collar_card (A : Λ.Region) (R : ℕ) :
    (Λ.collar A R).card ≤ Λ.boundary A * (2*R+1)^D := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _e ∈ Λ.edges A, (2*R+1)^D := sum_le_sum fun e _ => Λ.ball_card e.1 R
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]; rfl

theorem crossing_hits_collar {A Z : Λ.Region} {R : ℕ} (h : Λ.InRange Z R)
    (hl : ¬ Z ⊆ A) (hr : ¬ Z ⊆ Aᶜ) :
    ∃ x ∈ Λ.collar A R, x ∈ Z := by
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hl
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hr
  obtain ⟨e,he,hd⟩ := Λ.first_exit A x y (by simpa using hx') hy'
  exact ⟨x,mem_biUnion.mpr ⟨e,he,mem_filter.mpr
    ⟨mem_univ _,hd.le.trans (h x hx y hy)⟩⟩,hx⟩

end JointAreaLaws.Box
