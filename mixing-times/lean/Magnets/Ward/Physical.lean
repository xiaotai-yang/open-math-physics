import Magnets.Ward.Units
import Magnets.Ward.Interior

/-! # Commutators with spin generators -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}


lemma cubic_rate (i : 1 ≤ K) (j : 0 ≤ α) (h : 0 ≤ γ) (q : 0 < s) (x : Site 2) :
    K*(ball x s).card*(3*invs s*γ*α*α*(γ*invs s)) ≤ (rate K α γ)^2 := by
  refine (le_trans ?_ (rate_cube i j h q x))
  have z := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ i (by decide : 1 ≤ 3))
    (show 0 ≤ 3*(ball x s).card*(invs s)^2*α^2*γ^2 by positivity)
  linarith only [z]

lemma Expansion.physical (E : Expansion X r K) (i : 1 ≤ K) (e : Frame a b c z)
    (p : Level (ball x (s+r)) f α (invs s)) (q : Packet x s γ g) :
    Linked (spin Λ a f) (spin Λ b (star f)) (src X a g) (src X b (star g))
      (rate K α γ) := by
  have w := cubic_rate i p.1 q.height.le q.positive x
  have l := rate_pair i p.1 q.height.le q.positive (show (1:ℝ) ≤ 2 by norm_num) x
  refine ⟨?_,?_,?_,(E.same a p q.slope q.pos.le q.small).trans l,
    (E.same b p.starred q.starred.slope q.pos.le q.starred.small).trans l⟩
  · refine (E.triple x s (a:=b) (b:=b) (c:=a) (d:=a) ?_
      (q.starred.level _) p.starred p q.slope q.pos.le q.small).trans w
    intro Y v
    rw [v.same,turn_zeroR,turn_zeroR]
  · refine (E.triple x s (a:=a) (b:=b) (c:=a) (d:=b) ?_
      (q.level _) p.starred p q.starred.slope q.pos.le q.starred.small).trans w
    intro Y v
    rw [v.other e,turn_smulR,v.other e.cycle,turn_smulR,turn_smulR,v.same,smul_zero,smul_zero]
  · refine (E.triple x s (a:=b) (b:=a) (c:=a) (d:=b) ?_
      p.starred p (q.level _) q.starred.slope q.pos.le q.starred.small).trans ?_
    · intro Y v
      rw [v.other e,turn_smulR,v.other e.flip.cycle,turn_smulR,turn_smulR,
        v.same,smul_zero,smul_zero]
    exact le_trans (le_of_eq (by ring)) w

lemma Expansion.opposite (E : Expansion X r K) (i : 1 ≤ K) (e : Frame a b c z)
    (p : Level (ball x (s+r)) f α (invs s)) (q : Packet x s γ g) :
    ‖spin Λ a f ◃ₘ X b (star g) + (spin Λ b (star f) ◃ₘ X a g)ᴴ‖ ≤ rate K α γ := by
  rw [turn_star,spin_star,E.current.real,star_star]
  exact (E.symmetric e p q.starred.slope q.pos.le q.starred.small).trans
    (rate_pair i p.1 q.height.le q.positive le_rfl x)

end Magnets.Ward
