import Gibbs.Deflection.Perturbed
import Gibbs.Ordered.Curvature

/-! # Duhamel comparison in a fixed weighted Hilbert–Schmidt norm -/
noncomputable section
open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Deflection
open CkgGap CKG Rows
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] 
  {D K : Energy μ} {X Y P A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u : ℝ}

open Ordered

lemma invariant [Nonempty μ] (K : Energy μ) (X : Op μ) (t : ℝ) :
    matHsNorm (K.rotate t X * K.gibbs.eval sqrt) =
      matHsNorm (X * K.gibbs.eval sqrt) := by
  rw [←hs_rotate (X:=K) (A:=X * K.gibbs.eval sqrt) t]
  congr 1
  apply K.toBasis_injective
  ext i j : 1
  rw [Energy.rotate_coord,Energy.toBasis_mul,Energy.toBasis_mul,Direct.canon_root,
    Energy.toBasis_smul,Energy.root,Energy.to_from,CKG.W,←diagonal_smul,
    Matrix.mul_diagonal,Matrix.mul_diagonal,Energy.rotate_coord,mul_assoc]

def flatRight (Y : Op μ) : Op μ →L[ℝ] Ordered.E (μ × μ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => flat (X * Y)
    map_add' := by intro A B;rw [Matrix.add_mul];rfl
    map_smul' := by intro z A;rw [Matrix.smul_mul];rfl }

lemma motion (L M : Generator μ) (X Y : Op μ) (p : 0 ≤ C) (h : 0 ≤ t)
    (w : ∀ s, 0 ≤ s → matHsNorm (flow M (t-s)
      (L (flow L s X)-M (flow L s X))*Y) ≤ C*exp s) :
    matHsNorm ((flow L t X-flow M t X)*Y) ≤ C*exp t := by
  let F := flatRight Y
  have f := fun u => F.hasFDerivAt.comp_hasDerivAt u
    (@duhamel_deriv (Op μ) (Op μ) _ _ _ _ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ _)
      L M 1 X t u)
  have k := norm_change h f (exp_barrier C 1) (by
    intro s hs
    rw [one_mul,mul_one]
    change ‖flat (flow M (t-s) (L (flow L s X)-M (flow L s X))*Y)‖ ≤ _
    rw [flat_norm]
    exact w s hs.1)
  simp only [Function.comp_def,sub_zero,sub_self,evolution_zero,
    ContinuousLinearMap.one_apply,←map_sub,one_mul,mul_zero,exp_zero,mul_one] at k
  rw [←flat_norm]
  exact k.trans (sub_le_self _ p)

end Gibbs.Deflection
