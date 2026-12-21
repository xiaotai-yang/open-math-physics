import JointAreaLaws.Numeric.Ratio

/-! A rational output with additive error using an approximate numerator and an independently contracted partition function. -/
noncomputable section
namespace JointAreaLaws.Numeric
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Bits
variable {I J : Type} [Fintype I] [Fintype J] {n p : ℕ}
    {A : Block I} {B : Block J} {ε δ Z : ℝ} {F : ℂ}

theorem quotient_error (hz : 0 < Z) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (ha : ‖trace A.value - (Z:ℂ)*F‖ ≤ δ*Z)
    (hb : |(trace B.value).re - Z| ≤ δ*Z) (hf : ‖F‖ ≤ 1) :
    0 < (trace B.value).re ∧ ‖quotient A B - F‖ ≤ 4*δ := by
  let R := (trace B.value).re
  have hh : Z/2 ≤ R := by unfold R;nlinarith [(abs_le.mp hb).1]
  have hr : 0 < R := by linarith
  refine ⟨hr,?_⟩
  rw [quotient,div_sub' (Complex.ofReal_ne_zero.mpr hr.ne'),norm_div,Complex.norm_real,
    Real.norm_of_nonneg hr.le,div_le_iff₀ hr]
  have hu : ‖(Z:ℂ)*F - (R:ℂ)*F‖ ≤ δ*Z := by
    rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) hf).trans hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((Z:ℂ)*F) _).trans
    ((add_le_add ha hu).trans (by change δ*Z+δ*Z ≤ 4*δ*R;nlinarith))

theorem readout (hz : 0 < Z) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (ha : ‖trace A.value - (Z:ℂ)*F‖ ≤ δ*Z)
    (hb : |(trace B.value).re - Z| ≤ δ*Z) (hf : ‖F‖ ≤ 1)
    (hs : A.Small p) (hε : (1:ℝ)/2^n * (Fintype.card I*(4*2^p)) + 4*δ ≤ ε) :
    ‖value (rational n A B) - F‖ ≤ ε := by
  obtain ⟨hp,hq⟩ := quotient_error hz hd hd' ha hb hf
  have h₁ := (ration_error n A B hp).trans (mul_le_mul_of_nonneg_left (sum_bound hs) (by positivity))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ hq).trans hε)


end JointAreaLaws.Numeric
