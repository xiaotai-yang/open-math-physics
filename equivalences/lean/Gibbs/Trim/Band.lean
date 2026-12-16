import Gibbs.Trim.Compare

/-! # Locality of the compact frequency cutoff -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Trim
open Parent Rows FinitePatch Register Purity Alignment Double Remote Sandwich
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {f : Op μ →⋆ₐ[ℂ] Op κ} {b c C K J δ ε T r : ℝ}
  {d n p q R : ℕ} {F : Family d} {H : Sample d} {x : Site d} {Λ : Region d}

def rate := norming⁻¹ * 2 * Parent.multiplier

lemma rate_pos : 0 < rate := mul_pos (mul_pos (inv_pos.mpr norming_pos) zero_lt_two)
  Parent.multiplier_pos

lemma bounded (k : Orbit f D P G Q b) (h : 0 ≤ b) (l : 0 ≤ T) :
    ‖f (cut D P T)-cut G Q T‖ ≤ rate*T*b := by
  let L : Op μ →L[ℂ] Op κ := LinearMap.toContinuousLinearMap f.toLinearMap
  rw [cut,cut,map_smul,←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr norming_pos.le)]
  change norming⁻¹ * ‖L (∫ u in Set.Icc (-T) T,band D P u) - _‖ ≤ _
  have q := (band_finite D P).integrableOn (s := Set.Icc (-T) T)
  rw [←L.integral_comp_comm q,←integral_sub (L.integrable_comp q) (band_finite G Q).integrableOn]
  have v (u : ℝ) (_ : u ∈ Set.Icc (-T) T) :
      ‖(fun u => L (band D P u)-band G Q u) u‖ ≤ Parent.multiplier*b := uniform k h u
  refine (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const
    measure_Icc_lt_top v) (inv_nonneg.mpr norming_pos.le)).trans_eq ?_
  rw [Real.volume_real_Icc,max_eq_left (by linarith),rate]
  ring

lemma error (k : Orbit f D P G Q b) (h : 0 ≤ b) (l : 0 ≤ T) :
    ‖f (P-cut D P T)-(Q-cut G Q T)‖ ≤ (1+rate*T)*b := by
  rw [map_sub,sub_sub_sub_comm,add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (unfiltered k) (bounded k h l))

end Gibbs.Trim
