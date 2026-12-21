import ThermalSeparability.Small.Path

/-! Complex-time evolution of one matrix block with the square
root of the state attached. On the two edges the weight sits on
opposite sides of the rotated observable. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {A B C X Y E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]
  [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq X]
  [DecidableEq Y] [DecidableEq E] {ε δ : ℝ}

open Analysis

def flowed (ρ : State X) (t : ℝ) (Q : Op X) :=
  cp ρ (axis t) * Q * (cp ρ (axis t))ᴴ

def wave (ρ : State X) (Q : Op X) (z : ℂ) := cp ρ z * Q * cp ρ (1/2-z)

variable {ρ : State X}
theorem wave_entire (h : ρ.Faithful) (Q : Op X) : Entire (wave ρ Q) := by
  have d : Differentiable ℂ (cp ρ) := fun _ => (cp_deriv h _).differentiableAt
  apply entry_diff
  unfold wave
  fun_prop

theorem wave_left (ρ : State X) (Q : Op X) (t : ℝ) :
    wave ρ Q (axis t) = flowed ρ t Q * ρ.eval sqrt := by
  rw [flowed,cp_axis_star,←cp_half,wave,Matrix.mul_assoc _ (cp ρ (-axis t)),cp_mul,
    show -axis t+1/2=1/2-axis t by ring]

theorem wave_right (ρ : State X) (Q : Op X) (t : ℝ) :
    wave ρ Q (edge t) = ρ.eval sqrt * flowed ρ t Q := by
  rw [flowed,cp_axis_star,←cp_half,wave,←Matrix.mul_assoc,←Matrix.mul_assoc,cp_mul,
    show edge t=1/2+axis t by simp [edge,line,axis],show 1/2-(1/2+axis t)= -axis t by ring]

theorem op_left (ρ : State X) (Q : Op X) : matHsNorm (Q*ρ.eval sqrt) ≤ ‖Q‖ :=
  (matHsNorm_mul_le_opNorm_mul_hsNorm Q _).trans_eq (by rw [root_hs,mul_one];rfl)

theorem op_right (ρ : State X) (Q : Op X) : matHsNorm (ρ.eval sqrt*Q) ≤ ‖Q‖ :=
  (matHsNorm_mul_le_hsNorm_mul_opNorm _ Q).trans_eq (by rw [root_hs,one_mul];rfl)

theorem flowed_norm (h : ρ.Faithful) (Q : Op X) (t : ℝ) :
    ‖flowed ρ t Q‖ ≤ ‖Q‖ :=
  embed_norm (motion (cp_unitary ρ h t)) Q

theorem wave_bound (hp : ρ.Faithful) {Q : Op X} (hQ : ‖Q‖ ≤ 1) {z : ℂ}
    (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) : matHsNorm (wave ρ Q z) ≤ 1 := by
  refine hs_lines zero_le_one (wave_entire hp Q) ⟨matHsNorm (1 : Op X),matHsNorm_nonneg _,?_⟩
    (fun t => ?_) (fun t => ?_) hl hr
  · intro w a b
    have k : 0 ≤ (1/2-w).re := by simp;linarith
    have e : ‖wave ρ Q w‖ ≤ 1 := by
      unfold wave
      exact (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans
        (mul_le_one₀ ((cp_ball _ a).op a) (norm_nonneg _) hQ))
          (norm_nonneg _) ((cp_ball _ k).op k))
    have i := matHsNorm_mul_le_opNorm_mul_hsNorm (wave ρ Q w) (1:Op X)
    rw [mul_one] at i
    exact i.trans (mul_le_of_le_one_left (matHsNorm_nonneg _) e)
  · rw [wave_left]
    exact (op_left _ _).trans ((flowed_norm hp _ _).trans hQ)
  · rw [wave_right]
    exact (op_right _ _).trans ((flowed_norm hp _ _).trans hQ)

end ThermalSeparability.Small
