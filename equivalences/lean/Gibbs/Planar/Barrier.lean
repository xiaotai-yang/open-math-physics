import Gibbs.Entropy.Variational

/-! # A one-sided test for relative entropy by the quadratic path -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Planar

/-- The derivative is 1 − 1/(4(t+δ)). The second argument
is a convex combination of the two available lower bounds on the flux. -/
def barrier {δ : ℝ} (p : 0 < δ) :
    Profile ((log (1+δ) - log δ)/4 - 1)
      (fun t => t + (1-t)*(1/(4*(t+δ)))) where
  f t := (log (1+δ) - log (t+δ))/4 - (1-t)
  at_zero := by simp
  at_one := by simp
  cts := by
    have h : ContinuousOn (fun t : ℝ => log (t+δ)) (Set.Icc 0 1) :=
      (continuousOn_id.add continuousOn_const).log
        (fun _ ht => (add_pos_of_nonneg_of_pos ht.1 p).ne')
    exact ((continuousOn_const.sub h).div_const 4).sub (continuousOn_const.sub continuousOn_id)
  slope t ht := by
    have z := hasDerivAt_id' t
    have a := (z.add_const δ).log (add_pos ht.1 p).ne'
    refine (((a.const_sub (log (1+δ))).div_const 4).sub (z.const_sub 1)).congr_deriv ?_
    have b := sub_pos.mpr ht.2
    have c := add_pos ht.1 p
    field_simp
    ring

end Gibbs.Planar
