import Gibbs.Sweep.Radii

/-! # Choosing the centers without clipping at a physical face -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
def centers (I : Region 2) (R r : ℕ) :=
  I.biUnion (fun x => ball x ((stop R+1)*r))

lemma mem_centers : z ∈ centers I R r ↔ ∃ x ∈ I, Near ((stop R+1)*r) x z := by
  simp only [centers,mem_biUnion,mem_ball]

lemma includes (k : w ≤ r) (v : x ∈ level Λ I R r r) : ball x w ⊆ centers I R r := by
  rw [final_level] at v
  obtain ⟨-,y,p,n⟩ := mem_hood.mp v
  intro z e
  exact mem_centers.mpr ⟨y,p,(n.trans (mem_ball.mp e)).mono (by rw [add_mul,one_mul];omega)⟩

lemma center_inside (k : w ≤ r) (e : z ∈ centers I R r) :
    patch Λ (2*w) z ⊆ hood Λ I (buffer R*r) := by
  obtain ⟨x,u,h⟩ := mem_centers.mp e
  intro y f
  obtain ⟨v,m⟩ := near_patch.mp f
  refine mem_hood.mpr ⟨v,x,u,(h.trans m).mono ?_⟩
  have := Nat.mul_le_mul_right r (stop_ge R)
  rw [buffer,mul_assoc,add_mul,one_mul]
  omega

def area (a R : ℕ) := ((2*(a+buffer R)+1:ℕ):ℝ)^2

lemma area_pos (a R : ℕ) : 0 < area a R := by unfold area; positivity

lemma area_bound (z : 0 < r) (v : I.Nonempty) (s : Small I (a*r)) :
    ((centers I R r).card:ℝ) ≤ area a R*r^2 := by
  obtain ⟨x,h⟩ := v
  have t : centers I R r ⊆ ball x ((a+buffer R)*r) := by
    intro y e
    obtain ⟨i,k,n⟩ := mem_centers.mp e
    apply mem_ball.mpr
    refine ((s x h i k).trans n).mono ?_
    rw [add_mul a (buffer R)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right r
      (by have := stop_ge R;rw [buffer];omega)) _
  have q := card_le_card t
  rw [ball_card] at q
  rw [area,←mul_pow]
  norm_cast
  apply q.trans
  exact Nat.pow_le_pow_left (by rw [add_mul _ 1,mul_assoc,one_mul];omega) 2

end Gibbs.Sweep
