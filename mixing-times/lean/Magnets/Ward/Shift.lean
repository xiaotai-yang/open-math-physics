import Magnets.Ward.Stream
import Magnets.Ward.Interior

/-!
# Subtracting a constant on the smaller support

The constant terms are global rotations. Commuting one of them through a
local rotation produces a third axis, with the same coefficient.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}


def offset (f : Profile) (x : Site 2) : Profile := f - f x • (1:Profile)

lemma offset_eval (f : Profile) (x y : Site 2) :
    offset f x y = f y - f x := by simp [offset]

lemma offset_star (f : Profile) (x : Site 2) :
    star (offset f x) = offset (star f) x := by funext; simp [offset_eval]

lemma IsCurrent.flat (p : IsCurrent X) (a : Axis) (f : Profile) (x : Site 2) :
    X a (offset f x) = X a f := by rw [offset,map_sub,map_smul,p.zero,smul_zero,sub_zero]

lemma IsCurrent.shift (p : IsCurrent X) (x : Site 2) (f : Profile) (A : Op (Bits Λ)) :
    L X a b f A = L X a b (offset f x) A +
      f x • (spin Λ b (star f) ◃ₘ spin Λ a 1 ◃ₘ A) -
      (conj (f x) * f x) • (spin Λ b 1 ◃ₘ spin Λ a 1 ◃ₘ A) +
      conj (f x) • (spin Λ b 1 ◃ₘ spin Λ a f ◃ₘ A) := by
  rw [L_eq,L_eq,offset_star,p.flat,p.flat]
  simp only [offset,map_sub,map_smul,turn_subL,turn_subR,turn_smulL,turn_smulR,
    Pi.star_apply,Complex.star_def]
  module

lemma shifted_rotation (p : IsCurrent X) (e : Frame a b c 1) (f g : Profile) :
    spin Λ b 1 ◃ₘ spin Λ a f ◃ₘ Z X a b g =
      -(spin Λ c f ◃ₘ Z X a b g) - spin Λ a f ◃ₘ Z X c b g := by
  rw [jacobi,e.flip.rotate,p.second e,turn_smulL,turn_smulR]
  simp only [neg_smul,one_smul,sub_eq_add_neg]

lemma shift_score (p : IsCurrent X) (e : Frame a b c 1) (x : Site 2) (f g : Profile) :
    L X a b f (Z X a b g) = L X a b (offset f x) (Z X a b g) +
      f x • (spin Λ b (star f) ◃ₘ Z X a c g) -
      (conj (f x) * f x) • (Z X a a g - Z X c c g) -
      conj (f x) • (spin Λ a f ◃ₘ Z X c b g) -
      conj (f x) • (spin Λ c f ◃ₘ Z X a b g) := by
  rw [p.shift x,p.diagonal e,shifted_rotation p e,p.first e,one_smul]
  module

def offsetTerm (X : Stream Λ) (a b c : Axis) (f g : Profile) (x : Site 2) :=
  f x • L X a c g (X b (star f)) -
  conj (f x) • L X c b g (X a f) -
  conj (f x) • L X a b g (X c f)

def Active (X : Stream Λ) (m : Test (Bits Λ)) (δ M : ℝ) (f : Profile) :=
  ∀ a, IBP m δ (src X a f) ∧ Size M (src X a f)

structure Pairing (X : Stream Λ) (m : Test (Bits Λ)) (δ M : ℝ) (f : Profile) : Prop where
  direct : Active X m δ M f
  reverse : Active X m δ M (star f)

lemma Pairing.adjoint (p : Pairing X m δ M f) : Pairing X m δ M (star f) :=
  ⟨p.reverse,by rw [star_star]; exact p.direct⟩

lemma Pairing.cancel (p : Pairing X m δ M f) (i : 0 ≤ δ) (a b : Axis) :
    ‖m (Z X a b f)‖ ≤ δ*M :=
  (p.direct a).1.score (p.reverse b).2 i

lemma Pairing.wick (p : Pairing X m δ M f) (i : 0 ≤ δ) (a b : Axis) (A : Op (Bits Λ)) :
    ‖m (Z X a b f ◇ₘ A) - m (L X a b f A)‖ ≤ 2*δ*M*‖A‖ :=
  (p.direct a).1.twice (p.reverse b).1 (p.direct a).2 (p.reverse b).2 i A

lemma Pairing.move (p : Pairing X m δ M g) (v : Active X m δ M f) (i : 0 ≤ δ)
    (a b c : Axis) :
    ‖m (spin Λ c f ◃ₘ Z X a b g) - m (L X a b g (X c f))‖ ≤ 4*δ*M^2 :=
  (p.direct a).1.transfer (p.reverse b).1 (v c).1 (p.direct a).2 (p.reverse b).2
    (v c).2.2 i

end Magnets.Ward
