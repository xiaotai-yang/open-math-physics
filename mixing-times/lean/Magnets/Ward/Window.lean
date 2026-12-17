import Magnets.Ward.Current

/-! # A fine packet only sees a local difference of the profile -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}


def CloseOn (U : Region 2) (u : ℝ) (f : Profile) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ r, Near r x y → ‖f y-f x‖ ≤ u*r

def clip (x : Site 2) (s : ℕ) (y : Site 2) : Site 2 :=
  fun i => max (x i - s) (min (x i + s) (y i))

lemma clip_in (x y : Site 2) (s : ℕ) : clip x s y ∈ ball x s := by
  apply mem_ball.mpr
  intro i
  unfold clip
  omega

lemma clip_id (m : y ∈ ball x s) : clip x s y = y := by
  funext i
  have u := mem_ball.mp m i
  unfold clip
  omega

lemma CloseOn.extend (p : CloseOn (ball x s) u f) : Lipschitz u (f ∘ clip x s) := by
  intro y z r h
  refine p _ (clip_in x y s) _ (clip_in x z s) r ?_
  intro i
  have := h i
  unfold clip
  omega

lemma CloseOn.starred (p : CloseOn U u f) : CloseOn U u (star f) := by
  intro y i z j r h
  rw [Pi.star_apply,Pi.star_apply,← star_sub,norm_star]
  exact p _ i _ j r h

lemma Expansion.outside (E : Expansion X r K) (a : Axis) (p : Supported (ball x s) A)
    (h : ∀ y ∈ ball x (s+r), f y = 0) : A ◃ₘ X a f = 0 := by
  rw [E.formula,turn_sumR]
  refine sum_eq_zero fun i v => ?_
  by_cases m : Disjoint (E.term i).sites (ball x s)
  · exact turn_comm (separate p (((E.term i).support a).cmul _) m.symm)
  have t := hit_ball (E.small _ v) m
  rw [Term.part,Term.df,h _ (t (E.term i).fits.1),h _ (t (E.term i).fits.2),
    sub_self,zero_smul,turn_zeroR]

lemma Expansion.slice (E : Expansion X r K) (q : Packet x s γ g)
    (a b c : Axis) (l : r ≤ s) (f : Profile) :
    L X a b g (X c f) = L X a b g (X c (f ∘ clip x (3*s))) := by
  rw [←sub_eq_zero,←L_sub,←map_sub,L_eq]
  have h : ∀ y ∈ ball x (s+r+r), (f - f ∘ clip x (3*s)) y = 0 := by
    intro y m
    have i := clip_id (mem_ball.mpr ((mem_ball.mp m).mono (show s+r+r ≤ 3*s by omega)))
    simp only [Pi.sub_apply,Function.comp_apply,i,sub_self]
  have v : Supported (ball x (s+r)) (spin Λ a g) :=
    (spin_small q.small).weaken (fun _ k => mem_ball.mpr
      ((mem_ball.mp k).mono (Nat.le_add_right _ _)))
  rw [E.outside c v h,E.outside c (E.focus q.small a) h,turn_zeroR,turn_zeroR,sub_zero]

end Magnets.Ward
