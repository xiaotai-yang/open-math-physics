import Gibbs.Sandwich.Moment

/-! # Calculus for uniform polynomial localization bounds -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Moment
open Register Purity Alignment Double Remote Direct Sandwich

variable {d n m p s r k : ℕ} {Λ I S : Region d} {x y : Site d} {D G : Layout d}
  {A B U V : Op (D.V Λ)} {a b c C ε δ : ℝ}


lemma nonneg (h : Tiny D x p a A) : 0 ≤ a := (norm_nonneg A).trans h.1

lemma zero (D : Layout d) (Λ : Region d) (x : Site d) (p : ℕ) :
    Tiny D x p 0 (0 : Op (D.V Λ)) :=
  ⟨(norm_zero).le,fun _ _ => ⟨0,Local.zero _ _, by simp⟩⟩

lemma mono (h : Tiny D x p a A) (g : a ≤ b) : Tiny D x p b A := by
  refine ⟨h.1.trans g,fun r k => ?_⟩
  obtain ⟨Z,z,t⟩ := h.2 r k
  exact ⟨Z,z,t.trans g⟩

lemma lower (h : Tiny D x p a A) (g : k ≤ p) : Tiny D x k a A := by
  refine ⟨h.1,fun r i => ?_⟩
  obtain ⟨Z,z,t⟩ := h.2 r i
  exact ⟨Z,z,(mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (Nat.one_le_cast.mpr i) g) (norm_nonneg _)).trans t⟩

lemma add (h : Tiny D x p a A) (g : Tiny D x p b B) :
    Tiny D x p (a+b) (A+B) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.1 g.1),fun r i => ?_⟩
  obtain ⟨Z,z,t⟩ := h.2 r i
  obtain ⟨W,w,l⟩ := g.2 r i
  refine ⟨Z+W,z.add w,?_⟩
  rw [add_sub_add_comm]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity : 0 ≤ (r:ℝ)^p)).trans
  rw [add_mul]
  exact add_le_add t l

lemma scale (h : Tiny D x p a A) (z : ℂ) : Tiny D x p (‖z‖*a) (z • A) := by
  refine ⟨by rw [norm_smul];exact mul_le_mul_of_nonneg_left h.1 (norm_nonneg _),fun r i => ?_⟩
  obtain ⟨Y,y,t⟩ := h.2 r i
  refine ⟨z • Y,Shell.scale y z,?_⟩
  rw [←smul_sub,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left t (norm_nonneg _)

end Gibbs.Moment
