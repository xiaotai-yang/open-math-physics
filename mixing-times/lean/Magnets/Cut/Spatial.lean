import Magnets.Cut.Affine

/-! # Counting crossing bonds and locating their endpoints -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
variable {Λ S T : Region 2} {x y z w : Λ} {A B C : Op (Bits Λ)} {s : Site 2 → ℝ}
  {u v r t : ℝ} {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
  {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
open Ward
open Interpolate
variable {H W : Op (Bits Λ)} {K δ b m : ℝ}
variable {n N c : ℕ} {a : Aligned D R J E j s}

def distanceBound (R : ℕ) (J : ℝ) (n : ℕ) (b : ℝ) :=
  ∀ {Λ : Region 2} {D : Energy (Bits Λ)} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
    {s : Site 2 → ℝ}, Aligned D R J E j s → ∀ (x y : Λ), ¬ Near n x.val y.val →
      Window D s x y b

lemma initial (R : ℕ) (J : ℝ) : distanceBound R J 0 1 :=
  fun p x y _ _ h => p.corr_unit x y h

lemma ring_edge {x : Site 2} (h : cut (ball x (N+R)) e) (k : Near R e.1 e.2) :
    (¬ Near N x e.1) ∧ (¬ Near N x e.2) ∧ Near (N+R+R) x e.1 ∧ Near (N+R+R) x e.2 := by
  rw [cut,mem_ball,mem_ball,← nearby,← nearby] at h
  simp only [← nearby]
  have i := rad_diff x k
  have l := rad_diff x k.symm
  omega

lemma crossing_count (p : Short R E) (x : Site 2) (N : ℕ) :
    (crossing E (ball x (N+R))).card ≤ (2*(N+R+R)+1)^4 := by
  have q : (crossing E (ball x (N+R))).image Subtype.val ⊆
      ball x (N+R+R) ×ˢ ball x (N+R+R) := by
    intro e m
    obtain ⟨i,h,rfl⟩ := mem_image.mp m
    have k := (ring_edge (mem_crossing.mp h) (p i i.property)).2.2
    exact mem_product.mpr ⟨mem_ball.mpr k.1,mem_ball.mpr k.2⟩
  have f := card_le_card q
  rw [card_image_of_injective _ Subtype.val_injective,card_product,ball_card,← pow_add] at f
  exact f

lemma remaining {x y z : Site 2} (e : ¬ Near (n+(N+R+R)) x y)
    (h : Near (N+R+R) x z) : ¬ Near n y z := by
  intro k
  exact e (by rw [Nat.add_comm];exact h.trans k.symm)

end Magnets.Lee
