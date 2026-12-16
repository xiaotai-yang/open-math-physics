import Gibbs.Geometry.Assembly
import Gibbs.Peierls.Grid

/-!
# One specified plane and one open-cube restriction

The plane lies on the upper third-coordinate face of the smaller cube.
A spectator one step above each bond lies outside that cube.
-/
namespace Gibbs.Sheet
open Finset Peierls
variable {d n : ℕ}

def innerCube (d n : ℕ) : Region d := cube 0 n
def outerCube (d n : ℕ) : Region d := cube 0 (n+1)

def location (d : ℕ) (v : Vertex n) (z : ℕ) : Site d := fun i =>
  if i.val = 0 then v.1.val else if i.val = 1 then v.2.val else if i.val = 2 then z else 0

def face (d : ℕ) (v : Vertex n) := location d v n
def above (d : ℕ) (v : Vertex n) := location d v (n+1)

lemma inside (d n : ℕ) : innerCube d n ⊆ outerCube d n := by
  intro x h
  apply mem_cube.mpr
  intro i
  have := mem_cube.mp h i
  omega

lemma face_mem (d : ℕ) (v : Vertex n) : face d v ∈ innerCube d n := by
  apply mem_cube.mpr
  intro i
  simp only [face,location,Pi.zero_apply]
  split_ifs <;> omega

lemma above_mem (d : ℕ) (v : Vertex n) : above d v ∈ outerCube d n := by
  apply mem_cube.mpr
  intro i
  simp only [above,location,Pi.zero_apply]
  split_ifs <;> omega

lemma above_out (hd : 3 ≤ d) (v : Vertex n) : above d v ∉ innerCube d n := by
  intro h
  have := mem_cube.mp h ⟨2,by omega⟩
  norm_num [above,location] at this

lemma face_injective (hd : 3 ≤ d) : Function.Injective (face (n := n) d) := by
  intro v w g
  have x := congrFun g ⟨0,by omega⟩
  have y := congrFun g ⟨1,by omega⟩
  norm_num [face,location] at x y
  exact Prod.ext (Fin.ext x) (Fin.ext y)

def edge (d : ℕ) (e : Bond n) : Region d := {face d e.2,face d (dest e)}
def pad (d : ℕ) (e : Bond n) : Region d := insert (above d e.2) (edge d e)

lemma edge_first (d : ℕ) (e : Bond n) : face d e.2 ∈ edge d e := by simp [edge]
lemma edge_second (d : ℕ) (e : Bond n) : face d (dest e) ∈ edge d e := by simp [edge]

lemma edge_inside (d : ℕ) (e : Bond n) : edge d e ⊆ innerCube d n := by
  exact insert_subset (face_mem d _) (singleton_subset_iff.mpr (face_mem d _))

lemma pad_includes (d : ℕ) (e : Bond n) : edge d e ⊆ pad d e :=
  subset_insert _ _

lemma pad_inside (d : ℕ) (e : Bond n) : pad d e ⊆ outerCube d n :=
  insert_subset (above_mem d _) ((edge_inside d e).trans (inside d n))

lemma pad_outside (hd : 3 ≤ d) (e : Bond n) : ¬pad d e ⊆ innerCube d n :=
  fun h => above_out hd _ (h (mem_insert_self _ _))

lemma edge_near (d : ℕ) (e : Bond n) : Near 1 (face d e.2) (face d (dest e)) := by
  intro i
  have p := step_bounds e.2.1
  have q := step_bounds e.2.2
  unfold face dest
  split <;> simp only [location] <;> split_ifs <;> omega

lemma pad_near (d : ℕ) (e : Bond n) {x : Site d} (u : x ∈ pad d e) :
    Near 1 (face d e.2) x := by
  simp only [pad,edge,mem_insert,mem_singleton] at u
  rcases u with rfl|rfl|rfl
  · intro i
    simp only [face,above,location]
    split_ifs <;> omega
  · exact near_self _ _
  · exact edge_near d e

lemma pad_small (d : ℕ) (e : Bond n) : Small (pad d e) 2 :=
  fun _ h _ g => (pad_near d e h).symm.trans (pad_near d e g)

lemma edge_small (d : ℕ) (e : Bond n) : Small (edge d e) 2 :=
  fun x h y g => pad_small d e x (pad_includes d e h) y (pad_includes d e g)

lemma pad_count (hd : 3 ≤ d) (x : Site d) :
    (univ.filter fun e : Bond n => x ∈ pad d e).card ≤ 2*3^d := by
  let T : Finset (Bool × Site d) := univ ×ˢ ball x 1
  have a : T.card = 2*3^d := by
    unfold T
    rw [card_product,card_univ,Fintype.card_bool,ball_card]
  rw [← a]
  apply card_le_card_of_injOn (fun e => (e.1,face d e.2))
  · intro e h
    exact mem_product.mpr ⟨mem_univ _,mem_ball.mpr (pad_near d e (mem_filter.mp h).2).symm⟩
  intro e _ f _ h
  have a₁ : e.1 = f.1 := congrArg (fun t : Bool × Site d => t.1) h
  have a₂ : face d e.2 = face d f.2 := congrArg (fun t : Bool × Site d => t.2) h
  exact Prod.ext a₁ (face_injective hd a₂)

lemma edge_count (hd : 3 ≤ d) (x : Site d) :
    (univ.filter fun e : Bond n => x ∈ edge d e).card ≤ 2*3^d :=
  (card_le_card (show (univ.filter fun e : Bond n => x ∈ edge d e) ⊆
      univ.filter (fun e : Bond n => x ∈ pad d e) from fun e h =>
        mem_filter.mpr ⟨mem_univ _,pad_includes d e (mem_filter.mp h).2⟩)).trans
          (pad_count hd x)

end Gibbs.Sheet
