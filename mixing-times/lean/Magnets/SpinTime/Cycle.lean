import Magnets.SpinTime.Strip
import Gibbs.Conditioning.Pairing

/-! # Finite-temperature boundary values of an ordered two-point function -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C P Q U V : Op ι} {z w : ℂ}
variable {D : Energy ι} {K u t : ℝ}
variable {v M : ℝ}

lemma rotate_adjoint (D : Energy ι) (t : ℝ) (A : Op ι) :
    (D.rotate t A)ᴴ = D.rotate t Aᴴ := by
  simp only [Energy.rotor_action,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

variable [Nonempty ι]
lemma thermal (D : Energy ι) : D.power (-1) = (D.Z:ℂ) • D.gibbs.mat := by
  rw [show (-1:ℝ) = -(1/2) + -(1/2) by ring,← Energy.power_mul,
    Energy.power_root,Energy.root_square]

lemma mean_power (D : Energy ι) (A : Op ι) :
    (D.Z:ℂ) * D.gibbs.mean A = trace (D.power (-1)*A) := by
  rw [thermal,Matrix.smul_mul,trace_smul,smul_eq_mul]; rfl

lemma thermal_cycle (D : Energy ι) (A B : Op ι) :
    D.gibbs.mean (D.slide 1 A * B) = D.gibbs.mean (B*A) := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr D.Z_pos.ne')
  rw [mean_power,mean_power,Energy.slide,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,Energy.power_mul,neg_add_cancel,Energy.power_zero,
    one_mul,Matrix.mul_assoc,trace_mul_comm A,Matrix.mul_assoc]

lemma transfer (D : Energy ι) (h : A.IsHermitian) (g : B.IsHermitian) (b : 0 < K)
    (l : ∀ t, ‖D.gibbs.mean (A*D.rotate t B)‖ ≤ K*exp (v*|t|))
    (j : u ∈ Set.Icc (0:ℝ) 1) :
    ‖D.gibbs.mean (D.slide u B * A)‖ ≤ K*exp (1+v^2) := by
  let F := fun z => D.gibbs.mean (D.move z B * A)
  have d : Differentiable ℂ F :=
    D.gibbs.meanMap.differentiable.comp ((D.move_diff B).mul_const A)
  have m (z : ℂ) (k : z.re ∈ Set.Icc (0:ℝ) 1) : ‖F z‖ ≤ D.moveCost B * ‖A‖ := by
    exact (D.gibbs.mean_bound _).trans ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (D.move_bound (abs_le.mpr ⟨by linarith [k.1],k.2⟩) B)
        (norm_nonneg _)))
  have e (x : ℝ) (k : x = 0 ∨ x = 1) (t : ℝ) :
      ‖F (x+t*Complex.I)‖ ≤ K*exp (v*|t|) := by
    unfold F
    rcases k with rfl|rfl
    · rw [Complex.ofReal_zero,zero_add,Energy.move_imag,← norm_star,
        ← State.mean_star,conjTranspose_mul,h.eq,rotate_adjoint,g.eq]
      exact l t
    rw [Energy.move_formula,thermal_cycle]
    exact l t
  have z := strip_transfer d m b e j
  unfold F at z
  rwa [Energy.move_at] at z

end Magnets.Ward
