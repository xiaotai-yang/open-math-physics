import Gibbs.Insertion.Balls
import Gibbs.Ordered.LocalPower

/-! # Growth of connected supports under one commutator -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}


lemma enlarge_set (i : S ⊆ X) (r : ℕ) : hood Λ S r ⊆ hood Λ X r := by
  intro z y
  obtain ⟨l,x,g,t⟩ := mem_hood.mp y
  exact mem_hood.mpr ⟨l,x,i g,t⟩

lemma touch_growth (z : Z ⊆ Λ) (p : Small Z R)
    (t : ¬ Disjoint Z (hood Λ X r)) : Z ⊆ hood Λ X (r+R) := by
  obtain ⟨x,a,h⟩ := not_disjoint_iff.mp t
  obtain ⟨_,q,o,k⟩ := mem_hood.mp h
  exact fun _ b => mem_hood.mpr ⟨z b,q,o,k.trans (p x a _ b)⟩

lemma cone (i : S ⊆ Λ) (z : Z ⊆ Λ) (p : Small Z R) (t : ¬Disjoint Z S) (k : ℕ) :
    hood Λ (S ∪ Z) (k*R) ⊆ hood Λ S (k.succ*R) := by
  have f : Z ⊆ hood Λ S R := by
    obtain ⟨x,a,m⟩ := not_disjoint_iff.mp t
    exact fun _ b => mem_hood.mpr ⟨z b,x,m,p x a _ b⟩
  apply (enlarge_set (union_subset (sub_hood i) f) _).trans
  exact double_hood (by rw [Nat.succ_mul,add_comm])

lemma brack_zero (i : X ⊆ Λ) (p : Supported X A) (q : Supported S B)
    (h : Disjoint X S) : brack B A = 0 := by
  have t : Central X B := fun x hx => q.off x (disjoint_left.mp h hx)
  obtain ⟨Y,rfl⟩ := Central.support p i
  exact sub_eq_zero.mpr (t.commutes i Y).eq

end Gibbs.Insertion

