import Magnets.Ward.Measure

/-!
# Comparing a string of rotations on one piece with a uniform rotation

One spatial difference suffices whenever the uniform term vanishes.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}


def Level (U : Region 2) (f : Profile) (α ε : ℝ) :=
  0 ≤ α ∧ 0 ≤ ε ∧ Lipschitz (α*ε) f ∧ ∀ x ∈ U, ‖f x‖ ≤ α

lemma Level.slope (p : Level U f α ε) : Lipschitz (α*ε) f := p.2.2.1

lemma Level.starred (p : Level U f α ε) : Level U (star f) α ε :=
  ⟨p.1,p.2.1,p.slope.starred,fun x h => by
    rw [Pi.star_apply,norm_star];exact p.2.2.2 _ h⟩

lemma Level.restrict (p : Level U f α ε) (i : S ⊆ U) : Level S f α ε :=
  ⟨p.1,p.2.1,p.slope,fun _ h => p.2.2.2 _ (i h)⟩

lemma local_cost (p : Supported S A) (a : Axis) (q : 0 ≤ u) (k : ∀ x ∈ S, ‖f x‖ ≤ u) :
    ‖spin Λ a f ◃ₘ A‖ ≤ cost S * u * ‖A‖ :=
  (local_turn p a q k).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) q) (norm_nonneg _))

structure Variation (S : Region 2) (ε : ℝ) (n : ℕ) (v : ℝ)
    (A B : Op (Bits Λ)) : Prop where
  actual : Supported S A
  base : Supported S B
  size : ‖B‖ ≤ v
  delta : ‖A-B‖ ≤ (n:ℝ)*ε*cost S*v

lemma Term.begin (e : Term Λ) (a : Axis) (h : Lipschitz u f) (q : 0 ≤ u) (ε : ℝ) :
    Variation e.sites ε 0 (cost e.sites * e.size * u) (e.part a f) (e.part a f) := by
  have c := cost_nonneg e.sites
  have n := e.nonneg
  refine ⟨(e.support a).cmul _,(e.support a).cmul _,?_,by simp⟩
  rw [part,norm_smul]
  exact (mul_le_mul (e.slope h q) (e.norm a) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

lemma Variation.step (p : Variation S ε n v A B) (h : Level S f α ε)
    (k : Small S S.card) (i : x ∈ S) (a : Axis) :
    Variation S ε (n+1) (cost S*α*v) (spin Λ a f ◃ₘ A)
      (f x • (spin Λ a 1 ◃ₘ B)) := by
  have c := cost_nonneg S
  have y := h.1
  have z := h.2.1
  have w := (norm_nonneg _).trans p.size
  have b : ∀ x ∈ S, ‖(1:Profile) x‖ ≤ 1 := fun _ _ => by simp
  refine ⟨p.actual.rotate _ _,(p.base.rotate _ _).cmul _,?_,?_⟩
  · rw [norm_smul]
    refine (mul_le_mul (h.2.2.2 x i) (local_cost p.base a zero_le_one b)
      (norm_nonneg _) y).trans ?_
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p.size c) y).trans_eq
      (by ring)
  have u : ∀ y ∈ S, ‖offset f x y‖ ≤ α*ε*cost S := by
    intro j m
    rw [offset_eval]
    exact (h.slope _ _ _ (k _ i _ m)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  have eq : spin Λ a f ◃ₘ A - f x • (spin Λ a 1 ◃ₘ B) =
      spin Λ a f ◃ₘ (A-B) + spin Λ a (offset f x) ◃ₘ B := by
    rw [offset,map_sub,map_smul,turn_subL,turn_smulL,turn_subR]
    module
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add (local_cost (p.actual.sub p.base) a y h.2.2.2)
    (local_cost p.base a (by positivity) u)).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left p.delta (by positivity))
    (mul_le_mul_of_nonneg_left p.size (by positivity))).trans_eq ?_
  push_cast
  ring

lemma Variation.cancel (p : Variation S ε n v A B) (h : B = 0) :
    ‖A‖ ≤ (n:ℝ)*ε*cost S*v := by simpa only [h,sub_zero] using p.delta

end Magnets.Ward
