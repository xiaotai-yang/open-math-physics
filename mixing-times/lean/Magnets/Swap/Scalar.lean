import Magnets.Swap.Involution

/-! # Bounds for a small real tilt, of either sign -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open Filter Topology
variable {a b c d u v w x y z t m h r f g δ ε : ℝ}

lemma small_hyperbolic (e : |t| ≤ 1) :
    cosh t ≤ 1+t^2 ∧ |sinh t-t| ≤ t^2 := by
  have p := abs_le.mp (abs_exp_sub_one_sub_id_le e)
  have q := abs_le.mp (abs_exp_sub_one_sub_id_le (x:= -t) (by rwa [abs_neg]))
  rw [cosh_eq,sinh_eq,abs_le]
  constructor
  · linarith only [p,q]
  constructor <;> linarith only [p,q]

lemma tilt_estimate (e : |t| ≤ 1) (p : |x| ≤ 1) :
    cosh t + sinh t * x ≤ exp (t*x + 2*t^2) := by
  obtain ⟨u,v⟩ := small_hyperbolic e
  have z := mul_le_mul v p (abs_nonneg _) (sq_nonneg t)
  rw [← abs_mul,mul_one] at z
  linarith only [u,(le_abs_self _).trans z,add_one_le_exp (t*x + 2*t^2)]

lemma tilt_amplitude (e : |t| ≤ 1) : |sinh t / cosh t| ≤ 2*|t| := by
  obtain ⟨u,v⟩ := small_hyperbolic e
  rw [abs_div,abs_of_pos (cosh_pos _)]
  apply (div_le_self (abs_nonneg _) (one_le_cosh _)).trans
  have z : t^2 ≤ |t| := by
    rw [← sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) e
  linarith only [abs_sub_abs_le_abs_sub (sinh t) t,v,z]

end Magnets.Lee.Flow
