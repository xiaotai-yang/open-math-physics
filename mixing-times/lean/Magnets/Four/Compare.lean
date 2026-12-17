import Magnets.Four.Margins

/-! # The three possible placements of the rising insertions -/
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

lemma pair_form (a : Network s A) (b : Network s B) (Z : ℝ) (x y : Λ)
    (f : Op (Bits Λ) → Op (Bits Λ) → ℝ)
    (e : ∀ L M, f L M = av Z (A*L*B*M)) :
    f 1 1 * f (plus s x) (plus s y) ≤ f (plus s x) 1 * f 1 (plus s y) := by
  simp only [e,mul_one]
  exact rayleigh_av Z a b _ _ north north

namespace Circle
variable (d : Circle s Z A B C)
include d

lemma ray12 (x y : Λ) (p : Network s U) (q : Network s V) :
    slots Z A B C 1 1 U V * slots Z A B C (plus s x) (plus s y) U V ≤
      slots Z A B C (plus s x) 1 U V * slots Z A B C 1 (plus s y) U V := by
  refine pair_form (((d.c.toNetwork.mul p).mul q).mul d.a.toNetwork) d.b.toNetwork Z x y
    (fun L M => slots Z A B C L M U V) ?_
  intro L M
  simp only [slots]
  rw [Matrix.mul_assoc (A*L*B*M*C),Matrix.mul_assoc (A*L*B*M),av_cycle]
  simp only [Matrix.mul_assoc]

lemma ray13 (x i : Λ) (p : Network s U) (q : Network s V) :
    slots Z A B C 1 U 1 V * slots Z A B C (plus s x) U (plus s i) V ≤
      slots Z A B C (plus s x) U 1 V * slots Z A B C 1 U (plus s i) V := by
  refine pair_form (q.mul d.a.toNetwork) ((d.b.toNetwork.mul p).mul d.c.toNetwork) Z x i
    (fun L M => slots Z A B C L U M V) ?_
  intro L M
  simp only [slots]
  rw [av_cycle]
  simp only [Matrix.mul_assoc]

lemma ray14 (x j : Λ) (p : Network s U) (q : Network s V) :
    slots Z A B C 1 U V 1 * slots Z A B C (plus s x) U V (plus s j) ≤
      slots Z A B C (plus s x) U V 1 * slots Z A B C 1 U V (plus s j) := by
  refine pair_form d.a.toNetwork (((d.b.toNetwork.mul p).mul d.c.toNetwork).mul q) Z x j
    (fun L M => slots Z A B C L U V M) ?_
  intro L M
  simp only [slots,Matrix.mul_assoc]

end Circle
end Magnets.Lee
