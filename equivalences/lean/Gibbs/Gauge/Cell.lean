import Gibbs.Gauge.Repair

/-! # Assigned support of a plaquette and the exact open-cut rule -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing
open scoped Classical symmDiff
namespace Gibbs.Gauge
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n a r : ℕ} {W V : Box d} {I : Finset (Fin d)} {i j : Fin d}
  {f g : Forms.Field d} {x y z : Site d} {Λ A B C X Y : Region d} {s t : Bits Λ}

variable {b : Bans d} {w : ℕ}

def cell (x : Site d) :=
  (ball x 1).filter fun y => ∀ i, x i % 2 = 0 → y i = x i
lemma center (x : Site d) : x ∈ cell x :=
  mem_filter.mpr ⟨mem_ball.mpr (near_self _ _),fun _ _ => rfl⟩
lemma neighbor (u : y ∈ cell x) : Near 1 x y := mem_ball.mp (mem_filter.mp u).1
lemma cell_small (x : Site d) : Small (cell x) 2 :=
  fun _ i _ j => (neighbor i).symm.trans (neighbor j)
lemma next (u : x i % 2 = 1) {t : ℤ} (l : x i - 1 ≤ t) (h : t ≤ x i + 1) :
    update x i t ∈ cell x := by
  refine mem_filter.mpr ⟨mem_ball.mpr ?_,?_⟩
  · intro j
    by_cases p : j = i
    · subst j;rw [update_self];omega
    · rw [update_of_ne p];omega
  · intro j k
    exact update_of_ne (fun p => by subst j;omega) _ _

lemma inside (u : Active (box b z w) x) : cell x ⊆ cube z w := by
  intro y i
  refine mem_cube.mpr fun j => ?_
  have v := neighbor i j
  rcases u j with e|e
  · rw [(mem_filter.mp i).2 j e.1.1]
    exact e.1.2
  · obtain ⟨_,p,q⟩ := e
    dsimp [box] at p q
    omega

lemma active_of_inside (u : Active (box b z w) x) (c : cell x ⊆ cube y a) :
    Active (box b y a) x := by
  intro i
  rcases u i with e|e
  · exact Or.inl ⟨⟨e.1.1,mem_cube.mp (c (center x)) i⟩,e.2⟩
  · have l := mem_cube.mp (c (next e.1 le_rfl (by omega))) i
    have r := mem_cube.mp (c (next e.1 (by omega) le_rfl)) i
    rw [update_self] at l r
    exact Or.inr ⟨e.1,by dsimp [box];omega,by dsimp [box];omega⟩

lemma count (A : Region d) (x : Site d) :
    (univ.filter fun j : A => x ∈ cell j).card ≤ 3^d := by
  have u := card_le_card_of_injOn (fun j : A => j.val)
    (s := univ.filter fun j : A => x ∈ cell j) (t := ball x 1)
    (fun _ i => mem_ball.mpr (neighbor (mem_filter.mp i).2).symm)
    Subtype.val_injective.injOn
  rw [ball_card] at u
  exact u


end Gibbs.Gauge
