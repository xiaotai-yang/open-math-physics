import Gibbs.Open3.CutTracks

/-! # A square array of well-separated column centers in a cube -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d n T r : ℕ} {S : Slab d} {Λ A B E F P C X Y : Region d}
  {x y z : Site d} {Q : Bath.Index d}
namespace Slab

variable {U : Slab d}

open Gibbs.Loop (Frame axes)
variable {ξ : Frame d} {q : ℕ} {p p' : ℕ × ℕ}

/-- Coarse-grid spacing D*m. Physical coordinates are doubled. -/
def meshFactor (T : ℕ) := size T+140
def meshStep (T n : ℕ) := meshFactor T * height n
def stride (T n : ℕ) := 2*meshStep T n
def pitch (T : ℕ) := 6*meshFactor T

/-- Keep one full mesh step free on both ends of each horizontal axis. -/
def slots (T n L : ℕ) := L / meshStep T n - 1

def physical (ξ : Frame d) (n L : ℕ) : Slab d := ⟨ξ,height n,0,2*L⟩

lemma stride_eq (T n : ℕ) : stride T n = 2000*(reach T n+140*(n+1)) := by
  unfold stride meshStep meshFactor height reach
  ring

lemma stride_pos (T n : ℕ) : 0 < stride T n := by rw [stride_eq];omega

lemma step_ge (T n : ℕ) : 2 ≤ meshStep T n := by
  have h := stride_eq T n
  rw [stride] at h
  omega

lemma complete_box (ξ : Frame d) {n L : ℕ} (i : height n ≤ L) :
    Both (physical ξ n L) := by
  refine ⟨by rw [low_k];simp [physical],?_,by simp [physical,height]⟩
  rw [high_k]
  change min (0+(↑(2*L):ℤ)) (2*height n) = 2*height n
  rw [zero_add,min_eq_right (by omega)]

def placement (T n a : ℕ) : ℤ := stride T n * (a+1)
def post (ξ : Frame d) (T n : ℕ) (p : ℕ × ℕ) : Site d :=
  fun i => if i = ξ.i then placement T n p.1 else
    if i = ξ.j then placement T n p.2 else if i = ξ.k then 1 else 0

@[simp] lemma post_i (ξ : Frame d) (T n : ℕ) (p : ℕ × ℕ) :
    post ξ T n p ξ.i = placement T n p.1 := by simp [post]
@[simp] lemma post_j (ξ : Frame d) (T n : ℕ) (p : ℕ × ℕ) :
    post ξ T n p ξ.j = placement T n p.2 := by simp [post,ξ.ij.symm]
@[simp] lemma post_k (ξ : Frame d) (T n : ℕ) (p : ℕ × ℕ) :
    post ξ T n p ξ.k = 1 := by simp [post,ξ.ik.symm,ξ.jk.symm]

lemma placement_range {a L : ℕ} (i : a < slots T n L) :
    (stride T n : ℤ) ≤ placement T n a ∧ placement T n a + stride T n ≤ (↑(2*L) : ℤ) := by
  unfold slots at i
  have h : a+1+1 ≤ L / meshStep T n := by omega
  have k := (Nat.le_div_iff_mul_le (by have := step_ge T n; omega : 0 < meshStep T n)).mp h
  unfold placement
  constructor
  · exact le_mul_of_one_le_right (by positivity) (by omega)
  push_cast
  have t : ((a:ℤ)+1+1) * meshStep T n ≤ L := by exact_mod_cast k
  rw [stride]
  push_cast
  linarith

lemma placement_even (T n a : ℕ) : placement T n a % 2 = 0 := by
  simp [placement,stride_eq,Int.mul_emod]

lemma placement_unique {a b : ℕ} (i : placement T n a - (↑(2*reach T n):ℤ) ≤ placement T n b)
    (j : placement T n b ≤ placement T n a + (↑(2*reach T n):ℤ)) : a = b := by
  have v : 0 < (stride T n : ℤ) := by exact_mod_cast stride_pos T n
  have w : (↑(2*reach T n):ℤ) < stride T n := by exact_mod_cast
    (show 2*reach T n < stride T n by rw [stride_eq];omega)
  unfold placement at i j
  rcases lt_trichotomy a b with k|k|k
  · have g := mul_le_mul_of_nonneg_left (by omega : (a:ℤ)+1+1 ≤ b+1) v.le
    rw [mul_add _ _ (1:ℤ),mul_one] at g
    omega
  · exact k
  have g := mul_le_mul_of_nonneg_left (by omega : (b:ℤ)+1+1 ≤ a+1) v.le
  rw [mul_add _ _ (1:ℤ),mul_one] at g
  omega

lemma post_unique (i : Near (2*reach T n) (post ξ T n p) (post ξ T n p')) : p = p' := by
  have l := i ξ.i
  have r := i ξ.j
  rw [post_i,post_i] at l
  rw [post_j,post_j] at r
  exact Prod.ext (placement_unique l.1 l.2) (placement_unique r.1 r.2)

def posts (ξ : Frame d) (T n q : ℕ) :=
  ((range q) ×ˢ (range q)).image (post ξ T n)

lemma posts_card (ξ : Frame d) (T n q : ℕ) : (posts ξ T n q).card = q*q := by
  have j : Injective (post ξ T n) := fun _ _ e => post_unique (by rw [e];exact near_self _ _)
  rw [posts,card_image_of_injective _ j,card_product,card_range]

end Slab
end Gibbs.Open3
