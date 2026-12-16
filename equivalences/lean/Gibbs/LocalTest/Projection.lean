import Gibbs.LocalTest.Leak

/-! # Replace a test by its compression on the two sides -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalTest
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {d R n m s k : ℕ} {Λ X Y S T I W : Region d} {z : Site d}
  {a b c u v x y t r J K L δ ε : ℝ}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {D G : Layout d} {w : Vacuum D} {A B P Q U V : Op μ}
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {l : T ⊆ Λ}
variable {F : Op μ →L[ℂ] ℂ} {C : ℝ}

def SmallChange (f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ)
    (F : Op μ →L[ℂ] ℂ) (δ K : ℝ) (Q : Op μ) : Prop :=
  ∀ (I : Region d) (i : I ⊆ Λ) (A : Op μ), Placed D f i A →
    ‖F A-F (A*Q)‖ ≤ δ/64*(K*cost δ I*‖A‖) ∧
    ‖F A-F (Q*A)‖ ≤ δ/64*(K*cost δ I*‖A‖)

structure Removal (w : Vacuum D) (f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ)
    (F : Op μ →L[ℂ] ℂ) (δ K : ℝ) (z : Site d) (S : Region d) (Q : Op μ) : Prop where
  sub : S ⊆ Λ
  small : δ*S.card ≤ 1/2
  localOp : Placed D f sub Q
  proj : Projection Q
  error : ‖f (miss w Λ {z})*Q‖ ≤ δ/64
  change : SmallChange f F δ K Q

lemma Removal.both (h : Removal w f F δ K z S Q) (k : 0 ≤ K) (b : 0 ≤ δ)
    (p : Placed D f i A) :
    ‖F A-F (Q*A*Q)‖ ≤ 3*(δ/64)*(K*cost δ I*‖A‖) := by
  have u := (h.change _ _ _ p).1
  have v := (h.change _ _ _ (join p h.localOp)).2
  have g := cost_pos δ I
  have a := (norm_mul_le A Q).trans (mul_le_of_le_one_right (norm_nonneg _) h.proj.bound)
  have e := mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (cost_union b h.small I) k) a (norm_nonneg _)
      (by positivity)) (show 0 ≤ δ/64 by positivity)
  rw [Matrix.mul_assoc]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F (A*Q)) _).trans
  exact (add_le_add u (v.trans e)).trans_eq (by ring)

end Gibbs.LocalTest
