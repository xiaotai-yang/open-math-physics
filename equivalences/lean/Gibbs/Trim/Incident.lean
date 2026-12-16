import Gibbs.Trim.Bare

/-! # The Hamiltonian contribution via the first commutator only -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Trim
open Parent Rows FinitePatch Register Purity Alignment Double Remote Sandwich
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {f : Op μ →⋆ₐ[ℂ] Op κ} {b c C K J δ ε T r : ℝ}
  {d n p q R : ℕ} {F : Family d} {H : Sample d} {x : Site d} {Λ : Region d}
variable {e : Op (Bits Λ) →⋆ₐ[ℂ] Op μ} {g : Op (Bits Λ) →⋆ₐ[ℂ] Op κ}
  {A : Λ → Axis → Op (Bits Λ)} {X : Op μ} {Z : Op κ}

def field (H : Sample d) := ((-1/2:ℝ):ℂ) • H.energy.mat

lemma incident (j : Bounds F R J) (i : H ∈ F) (z : H.sites) (a : Axis) :
    Axes.size (field H) (onsite H.sites (z,a)) ≤ Ordered.scale d R J := by
  have h := Ordered.iterated (j.range _ i) (j.incident _ i) j.nonneg 1
    (singleton_subset_iff.mpr z.property) (Supported.onsite z (mem_singleton_self _) a)
    (n := 1) (by rw [card_singleton,one_mul];exact Nat.succ_le_of_lt (by positivity))
  rw [pow_one,pow_one,Nat.one_ascFactorial,Nat.factorial_one,Nat.cast_one,onsite_norm,
    mul_one,mul_one,brack_apply] at h
  rw [Axes.size,field,H.energy_mat,Matrix.smul_mul,Matrix.mul_smul,←smul_sub,norm_smul,
    Complex.norm_real]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans h

lemma field_bare (j : Bounds F R J) (i : H ∈ F)
    (e : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ) (x : Site d) (q : ℕ) :
    Axes.Bare (leftOp μ κ (e (field H))) (tensorOp e g) x q (Ordered.scale d R J) := by
  intro z a
  have p := Ordered.scale_nonneg d R j.nonneg
  have k := Weight.pos x z.val
  constructor
  · rw [Axes.row,left_test (onsite _ _),tensor_test,map_one,←left_test,Axes.size,
      ←map_mul (leftOp μ κ),←map_mul (leftOp μ κ),←map_sub (leftOp μ κ),
      ←map_mul e,←map_mul e,←map_sub e]
    exact (embed_norm _ _).trans ((embed_norm _ _).trans ((incident j i z a).trans
      (le_mul_of_one_le_right p (one_le_pow₀
        ((show (1:ℝ) ≤ 3 by norm_num).trans (Weight.three x z.val))))))
  rw [Axes.col,right_test,tensor_test,map_one,←right_test,Axes.size,(lr _ _ _ _).eq,
    sub_self,norm_zero]
  positivity

end Gibbs.Trim
