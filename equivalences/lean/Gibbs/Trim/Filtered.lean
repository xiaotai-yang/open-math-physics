import Gibbs.Trim.Choice

/-! # Sandwich bounds on the filtered one-site tests suffice -/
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

def Safe (X P : Op μ) (B : ℝ) := P * X * P ≤ ((B^2:ℝ):ℂ) • X ∧ ‖P‖ ≤ B

def Shield (X : Op μ) (Z : Op κ) (e : Op (Bits Λ) →⋆ₐ[ℂ] Op μ)
    (g : Op (Bits Λ) →⋆ₐ[ℂ] Op κ) (A : Λ → Axis → Op (Bits Λ)) (x : Site d) (q : ℕ) (K : ℝ) :=
  ∀ (z : Λ) (j : Axis), Safe X (e (A z j)) (K*Weight.width x z.val^q) ∧
    Safe Z (g (A z j)) (K*Weight.width x z.val^q)

lemma tested (p : X.PosDef) (u : Z.PosDef) (l : 0 < K) (r : RealForm g)
    (y : ∀ z j, (A z j).IsHermitian) (s : Shield X Z e g A x q K) (z : Λ) (j : Axis) :
    LogBound.Bounds (leftOp μ κ X) (LogBound.sum X Z)
      (tensorOp e g (Axes.row Λ (A z j))) (K*Weight.width x z.val^q) ∧
    LogBound.Bounds (leftOp μ κ X) (LogBound.sum X Z)
      (tensorOp e g (Axes.col Λ (A z j)ᵀ)) (K*Weight.width x z.val^q) := by
  have k := mul_pos l (pow_pos (Weight.pos x z.val) q)
  obtain ⟨⟨a,b⟩,⟨c,h⟩⟩ := s z j
  rw [Axes.row,Axes.col,left_test (A z j),right_test,tensor_test,tensor_test,map_one,map_one,
    ←left_test,←right_test,r]
  exact ⟨LogBound.on_row p u k (embed_hermitian _ (y _ _)) a b,
    LogBound.on_col p u k (embed_hermitian _ (y _ _)) c h⟩

end Gibbs.Trim
