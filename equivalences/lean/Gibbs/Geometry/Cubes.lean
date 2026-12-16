import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

/-!
# Open cubes for the maximum metric
The integer parameter of a cube is its width. A width w cube has w+1 sites
on each side. All neighborhoods are clipped to their ambient volume.
-/
noncomputable section
open Finset
namespace Gibbs
abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Region (d : ℕ) := Finset (Site d)

variable {d : ℕ} {Λ X Y : Region d} {x y z : Site d} {r s : ℕ}

def Near (r : ℕ) (x y : Site d) : Prop :=
  ∀ i, x i - (r : ℤ) ≤ y i ∧ y i ≤ x i + (r : ℤ)

def Small (X : Region d) (r : ℕ) : Prop := ∀ x ∈ X, ∀ y ∈ X, Near r x y
def Apart (r : ℕ) (X Y : Region d) : Prop := ∀ x ∈ X, ∀ y ∈ Y, ¬Near r x y

lemma near_self (x : Site d) (r : ℕ) : Near r x x := by intro i; omega

lemma Near.symm (h : Near r x y) : Near r y x := by
  intro i
  have := h i
  omega

lemma Near.mono (h : Near r x y) (k : r ≤ s) : Near s x y := by
  intro i
  have := h i
  omega

lemma Near.trans (h : Near r x y) (k : Near s y z) : Near (r+s) x z := by
  intro i
  have a := h i
  have b := k i
  omega

def cube (a : Site d) (w : ℕ) : Region d :=
  Fintype.piFinset (fun i => Icc (a i) (a i + w))

def IsCube (Λ : Region d) : Prop := ∃ a w, Λ = cube a w

lemma mem_cube {a : Site d} : x ∈ cube a r ↔ ∀ i, a i ≤ x i ∧ x i ≤ a i + r := by
  simp only [cube, Fintype.mem_piFinset, mem_Icc]

lemma cube_card (a : Site d) (w : ℕ) : (cube a w).card = (w+1)^d := by
  rw [cube, Fintype.card_piFinset]
  have h (i : Fin d) : (Icc (a i) (a i + w)).card = w + 1 := by
    rw [Int.card_Icc]; omega
  simp [h]

lemma cube_small (a : Site d) (w : ℕ) : Small (cube a w) w := by
  intro x hx y hy i
  have u := mem_cube.mp hx i
  have v := mem_cube.mp hy i
  omega

lemma IsCube.nonempty (h : IsCube Λ) : Λ.Nonempty := by
  obtain ⟨a,w,rfl⟩ := h
  exact ⟨a, mem_cube.mpr (by intro i; omega)⟩

def ball (x : Site d) (r : ℕ) : Region d := cube (fun i => x i - r) (2*r)

lemma mem_ball : y ∈ ball x r ↔ Near r x y := by
  unfold ball Near
  rw [mem_cube]
  exact forall_congr' fun i => by omega

lemma ball_card (x : Site d) (r : ℕ) : (ball x r).card = (2*r+1)^d := cube_card _ _

def hood (Λ X : Region d) (r : ℕ) : Region d := Λ ∩ X.biUnion (fun x => ball x r)

lemma mem_hood : y ∈ hood Λ X r ↔ y ∈ Λ ∧ ∃ x ∈ X, Near r x y := by
  simp only [hood, mem_inter, mem_biUnion, mem_ball]

lemma hood_sub : hood Λ X r ⊆ Λ := inter_subset_left

lemma sub_hood (h : X ⊆ Λ) : X ⊆ hood Λ X r :=
  fun x hx => mem_hood.mpr ⟨h hx, x, hx, near_self x r⟩

lemma hood_mono (h : r ≤ s) : hood Λ X r ⊆ hood Λ X s := by
  intro y hy
  obtain ⟨a,x,b,n⟩ := mem_hood.mp hy
  exact mem_hood.mpr ⟨a,x,b,n.mono h⟩

theorem hood_card (Λ X : Region d) (r : ℕ) :
    (hood Λ X r).card ≤ X.card * (2*r+1)^d := by
  apply (card_le_card (inter_subset_right (s₁ := Λ) (s₂ := X.biUnion (fun x => ball x r)))).trans
  exact card_biUnion_le.trans (by simp [ball_card])

lemma small_card (h : Small X r) (hx : X.Nonempty) : X.card ≤ (2*r+1)^d := by
  obtain ⟨x,hx⟩ := hx
  exact (card_le_card (show X ⊆ ball x r from fun _ hy => mem_ball.mpr (h x hx _ hy))).trans_eq
    (ball_card x r)

lemma small_hood (h : Small X r) (Λ : Region d) (s : ℕ) :
    Small (hood Λ X s) (s+r+s) := by
  intro y hy z hz
  obtain ⟨_,a,ha,h₁⟩ := mem_hood.mp hy
  obtain ⟨_,b,hb,h₂⟩ := mem_hood.mp hz
  exact (h₁.symm.trans (h _ ha _ hb)).trans h₂

/-- A common grid window exists even when the neighborhood touches a face. -/
theorem IsCube.cover (h : IsCube Λ) (hx : X.Nonempty) (hs : Small X r) (s : ℕ) :
    ∃ Q : Region d, IsCube Q ∧ Q ⊆ Λ ∧ hood Λ X s ⊆ Q ∧ Q.card ≤ (2*(r+s)+1)^d := by
  obtain ⟨a,w,rfl⟩ := h
  obtain ⟨x,hx⟩ := hx
  let m := min w (2*(r+s))
  let b : Site d := fun i => max (a i) (min (x i - (r+s : ℕ)) (a i + w - m))
  refine ⟨cube b m, ⟨b,m,rfl⟩, ?_, ?_, ?_⟩
  · intro y hy
    apply mem_cube.mpr
    intro i
    have := mem_cube.mp hy i
    unfold b m at *
    omega
  · intro y hy
    obtain ⟨a',z,hz,n⟩ := mem_hood.mp hy
    apply mem_cube.mpr
    intro i
    have p := mem_cube.mp a' i
    have q := ((hs x hx z hz).trans n) i
    unfold b m
    omega
  · rw [cube_card]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right (min_le_right _ _) 1) _

end Gibbs
