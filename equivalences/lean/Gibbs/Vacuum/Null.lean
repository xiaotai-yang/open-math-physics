import Gibbs.Vacuum.Back

/-! # A null test for the circuit output stays small after replacing its data -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Register
namespace Vacuum
variable {μ κ ι ν γ ω : Type} [Fintype μ] [DecidableEq μ]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [Fintype ν] [DecidableEq ν] [Fintype γ] [DecidableEq γ] [Fintype ω] [DecidableEq ω]

variable {ρ σ : State μ} {τ : State ι} {ξ : State (μ × ν)} {δ ε : ℝ}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {P : Op μ}

lemma mean_le {A : Op μ} (h : Within ρ σ δ) (n : ‖A‖ ≤ 1) :
    (ρ.mean A).re ≤ (σ.mean A).re + δ := by
  have k := (Complex.re_le_norm _).trans ((h.tests A).trans
    (mul_le_of_le_one_right h.nonneg n))
  rw [Complex.sub_re] at k
  linarith

lemma product_read (f : Op ι →⋆ₐ[ℂ] Op μ) (ρ : State μ) (η : State ν) (A : Op (ι × ν)) :
    (ρ.prod η).mean (levels ν f A) = ((ρ.onAlgebra f).prod η).mean A := by
  induction A using tensor_induction with
  | zero => simp
  | add A B i j => rw [map_add,State.mean_add,State.mean_add,i,j]
  | tensor X Y =>
    rw [levels_tensor,State.prod_mean,State.prod_mean,State.onAlgebra_mean]

lemma null_weight (k : Decouples.{0} f τ P)
    (h : (ξ.mean (leftOp _ _ P)).re ≤ δ)
    (b : Within (ρ.onAlgebra f) τ ε) {A : Op (ι × ν)}
    (e : Projection A) (w : ξ.mean (levels ν f A) = 0) :
    ((ρ.prod (ξ.onAlgebra (rightOp _ _))).mean (levels ν f A)).re ≤ 2*δ+ε := by
  have t := (k ξ).2 A ⟨e.pos,e.bound⟩ (by rw [w]; rfl)
  have s := b.both (Within.refl (ξ.onAlgebra (rightOp _ _)))
  rw [add_zero] at s
  rw [product_read]
  exact (mean_le s e.bound).trans
    (add_le_add_left (t.trans (mul_le_mul_of_nonneg_left h zero_le_two)) _)

end Vacuum
end Register
end Gibbs
