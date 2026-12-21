import JointAreaLaws.Rates.Trace

/-! The global log estimate and the final Gaussian ratio. A tiny or zero numerator needs no relative error hypothesis of its own. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Numeric Bits
namespace Plan
variable {J K : Type} [Fintype J] [Fintype K] {a : Plan} {A : Block J} {B : Block K}
    {Z Y : ℝ} {F : ℂ}

def delta (a : Plan) := exp (-(3*a.prec:ℝ))
def precisionGoal (a : Plan) := exp (-(2*a.prec:ℝ))
theorem delta_pos (a : Plan) : 0 < a.delta := exp_pos _
theorem delta_small (a : Plan) : a.delta ≤ 1/2 := half_exp _ (by linarith [a.prec_min])
theorem precisionGoal_pos (a : Plan) : 0 < a.precisionGoal := exp_pos _
theorem precisionGoal_lower (a : Plan) : a.tolerance ≤ a.delta :=
  exp_le_exp.mpr (by linarith [a.prec_min])

structure Denominator (a : Plan) (Z : ℝ) (B : Block K) : Prop where
  small : B.Small (4*a.size)
  log : |(B.log a.size:ℝ)-Real.log Z| ≤ a.delta
  trace : |(Matrix.trace B.value).re-Z| ≤ a.delta*Z

theorem denominator (hz : 0 < Z) (hy : Z ≤ Y) (hy' : Y ≤ (1+a.tolerance)*Z)
    (hs : B.Small (4*a.size)) (hl : |(B.log a.size:ℝ)-Real.log Y| ≤ a.error)
    (ht : |(trace B.value).re-Y| ≤ a.error*Y) : Denominator a Z B := by
  have h₀ := hz.trans_le hy
  have hδ : 2*a.error+a.tolerance ≤ a.delta := by
    unfold tolerance error delta
    exact add_exp (mul_exp (bound_exp (by norm_num : (2:ℝ) ≤ 1+1))
      le_rfl (exp_pos _).le le_rfl) le_rfl (by linarith [a.prec_min]) (by linarith [a.prec_min])
  have hs' := a.error_pos
  refine ⟨hs,?_,?_⟩
  · have hh := log_le_log h₀ hy'
    rw [log_mul (by unfold tolerance;positivity) hz.ne'] at hh
    rw [abs_le] at hl ⊢
    have hu := log_le_sub_one_of_pos (show 0 < 1+a.tolerance by unfold tolerance;positivity)
    constructor <;> linarith [log_le_log hz hy]
  have hv : Y ≤ 2*Z := by nlinarith [mul_le_mul_of_nonneg_right a.tolerance_small hz.le]
  have hd : a.error*Y ≤ 2*a.error*Z := by linarith [mul_le_mul_of_nonneg_left hv hs'.le]
  rw [abs_le] at ht ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_right hδ hz.le, mul_nonneg a.delta_pos.le hz.le]

theorem read_precision (h : a.Aux J) :
    (1:ℝ)/2^(8*a.size)*((Fintype.card J:ℝ)*(4*2^(4*a.size)))+4*a.delta ≤ a.precisionGoal := by
  have hp : (Fintype.card J:ℝ)*4 ≤ exp (100*a.logSize) :=
    mul_exp h.card (bound_exp (by norm_num : (4:ℝ) ≤ 1+3)) (by norm_num)
      (by linarith [a.log_min])
  have he : (1:ℝ)/2^(8*a.size)*((Fintype.card J:ℝ)*(4*2^(4*a.size))) ≤ a.margin := by
    rw [show 8*a.size = 4*a.size + 4*a.size by omega,pow_add]
    apply le_trans _ (a.fp hp)
    have hq := div_le_div_of_nonneg_left (by positivity : 0 ≤ (Fintype.card J:ℝ)*4)
      (by positivity : (0:ℝ)<2^a.size) (pow_le_pow_right₀ (by norm_num) (by omega :
        a.size ≤ 4*a.size))
    apply le_trans _ hq
    exact le_of_eq (by field_simp)
  exact add_exp he (mul_exp (bound_exp (by norm_num : (4:ℝ) ≤ 1+3)) le_rfl
    (exp_pos _).le le_rfl) (by linarith [a.prec_min]) (by linarith [a.prec_min])

theorem Denominator.read (h : Denominator a Z B) (hz : 0 < Z) (hj : a.Aux J)
    (hs : A.Small (4*a.size)) (hf : ‖F‖ ≤ 1)
    (ha : ‖Matrix.trace A.value - (Z:ℂ)*F‖ ≤ a.tolerance*Z) :
    (A.sumDigit ≠ 0 → A.power-B.power ≤ ((Fintype.card K+4*a.size+4:ℕ):ℤ)) ∧
    ‖value (rational (8*a.size) A B) - F‖ ≤ a.precisionGoal := by
  have ht := ha.trans (mul_le_mul_of_nonneg_right a.precisionGoal_lower hz.le)
  obtain ⟨hb,hq⟩ := quotient_error hz a.delta_pos.le a.delta_small ht h.trace hf
  have he : ‖quotient A B‖ ≤ 4 := by
    linarith [(norm_sub_norm_le _ _).trans hq,a.delta_small]
  exact ⟨zero_cutoff hb h.small he,
    readout hz a.delta_pos.le a.delta_small ht h.trace hf hs (read_precision hj)⟩
end Plan


end JointAreaLaws.Rates
