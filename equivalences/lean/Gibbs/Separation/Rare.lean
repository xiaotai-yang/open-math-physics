import Gibbs.Separation.Smooth

/-! # One variational test bounds the weight of a rare event -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Separation
open Contraction Recovery Planar
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ : ℝ}

def lower (a : ℝ) (p : 0 < δ) :
    Profile (a*(log (1+δ) - log δ) - 1)
      (fun t => t + (1-t)*(a/(t+δ))) where
  f t := a*(log (1+δ) - log (t+δ)) - (1-t)
  at_zero := by simp
  at_one := by simp
  cts := by
    have h : ContinuousOn (fun t : ℝ => log (t+δ)) (Set.Icc 0 1) :=
      (continuousOn_id.add continuousOn_const).log
        (fun _ ht => (add_pos_of_nonneg_of_pos ht.1 p).ne')
    fun_prop
  slope t ht := by
    have z := hasDerivAt_id' t
    have b := (z.add_const δ).log (add_pos ht.1 p).ne'
    refine ((((b.const_sub (log (1+δ))).const_mul a).sub (z.const_sub 1))).congr_deriv ?_
    have u := sub_pos.mpr ht.2
    have v := add_pos ht.1 p
    field_simp
    ring

end Gibbs.Separation

