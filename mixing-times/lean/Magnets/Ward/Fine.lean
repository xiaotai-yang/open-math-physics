import Magnets.Ward.Differences

/-! # Collecting cancellations near the smaller packet -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}


variable {d : Axis}

lemma hit_ball (p : Small S r) (m : ¬ Disjoint S (ball x s)) : S ⊆ ball x (s+r) := by
  obtain ⟨y,h,k⟩ := not_disjoint_iff.mp m
  exact fun z i => mem_ball.mpr ((mem_ball.mp k).trans (p _ h _ i))

lemma Expansion.triple (E : Expansion X r K) (x : Site 2) (s : ℕ)
    (l : ∀ Y : Axis → Op (Bits Λ), Polar Y →
      spin Λ a 1 ◃ₘ spin Λ b 1 ◃ₘ spin Λ c 1 ◃ₘ Y d = 0)
    (p : Level (ball x (s+r)) f α ε) (q : Level (ball x (s+r)) g β ε)
    (j : Level (ball x (s+r)) h γ ε)
    (t₀ : Lipschitz u k) (t₁ : 0 ≤ u) (v : Within (ball x s) k) :
    ‖spin Λ a f ◃ₘ spin Λ b g ◃ₘ spin Λ c h ◃ₘ X d k‖ ≤
      K*(ball x s).card*(3*ε*α*β*γ*u) := by
  have i := p.1
  have o := p.2.1
  have a₁ := q.1
  have a₂ := j.1
  rw [E.formula,turn_sumR,turn_sumR,turn_sumR]
  refine E.collect (ball x s) (by positivity)
    (fun e => spin Λ a f ◃ₘ spin Λ b g ◃ₘ spin Λ c h ◃ₘ e.part d k) ?_ ?_
  · intro t _ m
    simp only [Term.silent _ _ v m,turn_zeroR]
  intro t w m
  have h₀ := hit_ball (E.small _ w) m
  exact (E.term t).three_bound d (l _ (E.term t).vector)
    (p.restrict h₀) (q.restrict h₀) (j.restrict h₀) t₀ t₁

lemma Expansion.same (E : Expansion X r K) (a : Axis)
    (p : Level (ball x (s+r)) f α ε) (t₀ : Lipschitz u k)
    (t₁ : 0 ≤ u) (v : Within (ball x s) k) :
    ‖spin Λ a f ◃ₘ X a k‖ ≤ K*(ball x s).card*(1*ε*α*u) := by
  have i := p.1
  have o := p.2.1
  rw [E.formula,turn_sumR]
  refine E.collect (ball x s) (by positivity) (fun e => spin Λ a f ◃ₘ e.part a k) ?_ ?_
  · intro t _ m
    simp only [Term.silent _ _ v m,turn_zeroR]
  exact fun t w m => (E.term t).one_bound a ((E.term t).vector.same a)
    (p.restrict (hit_ball (E.small _ w) m)) t₀ t₁

lemma Expansion.symmetric (E : Expansion X r K) (w : Frame a b c z)
    (p : Level (ball x (s+r)) f α ε) (t₀ : Lipschitz u k)
    (t₁ : 0 ≤ u) (v : Within (ball x s) k) :
    ‖spin Λ a f ◃ₘ X b k + spin Λ b f ◃ₘ X a k‖ ≤ K*(ball x s).card*(2*ε*α*u) := by
  have i := p.1
  have o := p.2.1
  rw [E.formula,E.formula,turn_sumR,turn_sumR,←sum_add_distrib]
  refine E.collect (ball x s) (by positivity)
    (fun e => spin Λ a f ◃ₘ e.part b k + spin Λ b f ◃ₘ e.part a k) ?_ ?_
  · intro t _ m
    simp only [Term.silent _ _ v m,turn_zeroR,add_zero]
  exact fun t j m => (E.term t).joint_bound w
    (p.restrict (hit_ball (E.small _ j) m)) t₀ t₁

end Magnets.Ward
