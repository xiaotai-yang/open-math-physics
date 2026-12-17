import Magnets.Four.Tune

/-!
# Four spin Rayleigh polynomials

Total height conservation leaves only balanced monomials. In particular
the constant term is one and the first nonzero mixed term has degree two.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y i j : Λ} {A B C D U V X Y : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}
variable {p q : Direction}
variable {Z : ℝ} {K L M N : Op (Bits Λ)}

namespace Circle
variable (d : Circle s Z A B C)
include d

lemma cross12 (x y i j : Λ) :
    CrossBound (slots Z A B C (plus s x) (plus s y) (minus s i) (minus s j))
      (g Z s A (B*C) x i) (g Z s A (B*C) x j) (g Z s (A*B) C y i) (g Z s (A*B) C y j) := by
  intro u v
  have h := d.ray12 x y (pulse d.a.signs i south u) (pulse d.a.signs j south v)
  simp only [← minus.eq_def] at h
  simp only [tune12,d.empty,
    d.zero (Weight.plus s x) Weight.one Weight.one Weight.one (by norm_num),
    d.zero Weight.one (Weight.plus s y) Weight.one Weight.one (by norm_num),
    d.zero (Weight.plus s x) (Weight.plus s y) Weight.one Weight.one (by norm_num),
    d.zero Weight.one Weight.one (Weight.minus s i) Weight.one (by norm_num),
    pm13,
    pm23,
    d.zero (Weight.plus s x) (Weight.plus s y) (Weight.minus s i) Weight.one (by norm_num),
    d.zero Weight.one Weight.one Weight.one (Weight.minus s j) (by norm_num),
    pm14,
    pm24,
    d.zero (Weight.plus s x) (Weight.plus s y) Weight.one (Weight.minus s j) (by norm_num),
    d.zero Weight.one Weight.one (Weight.minus s i) (Weight.minus s j) (by norm_num),
    d.zero (Weight.plus s x) Weight.one (Weight.minus s i) (Weight.minus s j) (by norm_num),
    d.zero Weight.one (Weight.plus s y) (Weight.minus s i) (Weight.minus s j) (by norm_num),
    mul_zero,zero_add,add_zero,one_mul] at h
  linarith only [h]

lemma cross13 (x y i j : Λ) :
    CrossBound (slots Z A B C (plus s x) (minus s y) (plus s i) (minus s j))
      (g Z s (C*A) B x y) (g Z s A (B*C) x j) (g Z s (A*B) C y i) (g Z s (A*B*C) 1 i j) := by
  intro u v
  have h := d.ray13 x i (pulse d.a.signs y south u) (pulse d.a.signs j south v)
  simp only [← minus.eq_def] at h
  simp only [tune13,d.empty,
    d.zero (Weight.plus s x) Weight.one Weight.one Weight.one (by norm_num),
    d.zero Weight.one (Weight.minus s y) Weight.one Weight.one (by norm_num),
    pm12,
    d.zero Weight.one Weight.one (Weight.plus s i) Weight.one (by norm_num),
    d.zero (Weight.plus s x) Weight.one (Weight.plus s i) Weight.one (by norm_num),
    d.mp23,
    d.zero (Weight.plus s x) (Weight.minus s y) (Weight.plus s i) Weight.one (by norm_num),
    d.zero Weight.one Weight.one Weight.one (Weight.minus s j) (by norm_num),
    pm14,
    d.zero Weight.one (Weight.minus s y) Weight.one (Weight.minus s j) (by norm_num),
    d.zero (Weight.plus s x) (Weight.minus s y) Weight.one (Weight.minus s j) (by norm_num),
    pm34,
    d.zero (Weight.plus s x) Weight.one (Weight.plus s i) (Weight.minus s j) (by norm_num),
    d.zero Weight.one (Weight.minus s y) (Weight.plus s i) (Weight.minus s j) (by norm_num),
    mul_zero,zero_add,add_zero,one_mul] at h
  linarith only [h]

lemma cross14 (x y i j : Λ) :
    CrossBound (slots Z A B C (plus s x) (minus s y) (minus s i) (plus s j))
      (g Z s (C*A) B x y) (g Z s A (B*C) x i) (g Z s (A*B) C y j) (g Z s (A*B*C) 1 i j) := by
  intro u v
  have h := d.ray14 x j (pulse d.a.signs y south u) (pulse d.a.signs i south v)
  simp only [← minus.eq_def] at h
  simp only [tune14,d.empty,
    d.zero (Weight.plus s x) Weight.one Weight.one Weight.one (by norm_num),
    d.zero Weight.one (Weight.minus s y) Weight.one Weight.one (by norm_num),
    pm12,
    d.zero Weight.one Weight.one (Weight.minus s i) Weight.one (by norm_num),
    pm13,
    d.zero Weight.one (Weight.minus s y) (Weight.minus s i) Weight.one (by norm_num),
    d.zero (Weight.plus s x) (Weight.minus s y) (Weight.minus s i) Weight.one (by norm_num),
    d.zero Weight.one Weight.one Weight.one (Weight.plus s j) (by norm_num),
    d.zero (Weight.plus s x) Weight.one Weight.one (Weight.plus s j) (by norm_num),
    d.mp24,
    d.zero (Weight.plus s x) (Weight.minus s y) Weight.one (Weight.plus s j) (by norm_num),
    d.mp34,
    d.zero (Weight.plus s x) Weight.one (Weight.minus s i) (Weight.plus s j) (by norm_num),
    d.zero Weight.one (Weight.minus s y) (Weight.minus s i) (Weight.plus s j) (by norm_num),
    mul_zero,zero_add,add_zero,one_mul] at h
  linarith only [h]

end Circle
end Magnets.Lee
