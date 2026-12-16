import Gibbs.Insertion.Decomposition

/-! # Starting the propagation bound after the local unitary rotation -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}

variable {G : Energy (Bits Λ)} {ρ β : ℝ}



def Bound (F : Op (Bits Λ) →L[ℂ] ℂ) (s : ℕ) (K b : ℝ) :=
  ∀ X : Region d, X ⊆ Λ → ∀ A : Op (Bits Λ), Supported X A →
    ‖F A‖ ≤ K*exp (b*size Λ X s)*‖A‖

lemma Bound.initial (o : Bound F s K b) (m : 0 ≤ K) (p : 0 ≤ b) (q : b ≤ 2)
    (l : X ⊆ S) (i : S ⊆ Λ) (z : Supported S G.mat)
    (H : Op (Bits Λ)) (x u J ε : ℝ) (R : ℕ) :
    Guard (track F G H x u 0) X R J ε (K*exp (b*size Λ S s)) 0 := by
  intro Y j A h
  rw [track_zero,penalty,mul_zero,add_zero]
  apply (o (S ∪ Y) (union_subset i j) _ (rotate_local l i j z h _)).trans
  rw [mul_assoc K (exp (b*size Λ S s)),←exp_add]
  have w : b*size Λ (S ∪ Y) s ≤ b*size Λ S s + 2*Y.card := by
    have v := mul_le_mul_of_nonneg_left (size_add Λ S Y s) p
    rw [mul_add] at v
    exact v.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right q (Nat.cast_nonneg _)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr w) m)
    (G.rotate_norm _ _) (norm_nonneg _) (by positivity)

lemma Bound.raise (o : Bound F s K b) (p : b ≤ a) (l : K ≤ M) (m : 0 ≤ M) :
    Bound F s M a := by
  intro X i A h
  exact (o X i A h).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul l (exp_le_exp.mpr (mul_le_mul_of_nonneg_right p (size_pos _ _ _).le))
      (exp_pos _).le m) (norm_nonneg _))

end Gibbs.Insertion

