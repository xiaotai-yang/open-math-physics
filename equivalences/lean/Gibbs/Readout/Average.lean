import Gibbs.Readout.Identity
import Gibbs.Parent.Time

/-! # The smoothing is a probability average of physical rotations -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Readout
open CkgGap Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {D : Energy μ} {X A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t : ℝ} {x y z : Site d}

open MeasureTheory

def integrand (D : Energy μ) (X : Op μ) (t : ℝ) :=
  ((2:ℂ)*↑(Rows.density t)) • D.rotate (2*t) X

lemma scaled (b t : ℝ) : phase b (2*t) = phase (2*b) t := by
  rw [phase,phase]
  push_cast
  congr 1
  ring

lemma average (D : Energy μ) (X : Op μ) :
    Integrable (integrand D X) ∧ (∫ t, integrand D X t) = smooth D X := by
  let f := fun k t => ((2:ℂ) * ((Rows.density t:ℂ) * phase (2*D.freq k) t)) • D.piece k X
  have m (k) : Integrable (f k) :=
    ((Rows.density_int _).const_mul (2:ℂ)).smul_const _
  have e : integrand D X = fun t => ∑ k, f k t := by
    funext t
    rw [integrand]
    conv_lhs => arg 2; arg 3; rw [← D.pieces X]
    rw [Energy.rotate_sum,smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Energy.rotate_piece,smul_smul,scaled,mul_assoc]
  rw [e,integral_finset_sum _ fun k _ => m k]
  refine ⟨integrable_finset_sum _ fun k _ => m k,?_⟩
  rw [smooth,Energy.multiplierMap]
  refine sum_congr rfl fun k _ => ?_
  unfold f
  erw [integral_smul_const,integral_const_mul,Rows.transform,multiplier,Complex.ofReal_mul,
    Complex.ofReal_ofNat]

lemma mass : 2 * (∫ t, Rows.density t) = 1 := by
  have h := Rows.transform 0
  simp only [phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at h
  erw [integral_ofReal,Complex.ofReal_inj] at h
  change (∫ t, Rows.density t) = CKG.sechWeight 0 at h
  rw [h,CKG.sechWeight]
  norm_num

lemma bound (D : Energy μ) (X : Op μ) : ‖smooth D X‖ ≤ ‖X‖ := by
  rw [←(average D X).2]
  have o : ∀ t, ‖integrand D X t‖ ≤ 2 * Rows.density t * ‖X‖ := by
    intro t
    rw [integrand,norm_smul,norm_mul,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_of_nonneg (Rows.density_pos _).le]
    exact mul_le_mul_of_nonneg_left (D.rotate_norm _ _) (mul_nonneg zero_le_two
      (Rows.density_pos _).le)
  refine (norm_integral_le_of_norm_le ((Rows.density_integrable.const_mul 2).mul_const ‖X‖)
    (ae_of_all _ o)).trans_eq ?_
  rw [integral_mul_const,integral_const_mul,mass,one_mul]

end Gibbs.Readout
