import Magnets.Lee.Telescope

/-!
# Passing to the exponential

The product limit only requires differentiability at zero. In particular
it does not require the individual local generators to commute.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [NormOneClass M] [CompleteSpace M]
  {X Y H : M} {C ε : ℝ} {F G : ℝ → M}

theorem product_limit (f : HasDerivAt F H 0) (i : F 0 = 1) :
    Tendsto (fun n : ℕ => F (1/n) ^ n) atTop (𝓝 (NormedSpace.exp H)) := by
  let G (t : ℝ) := NormedSpace.exp (t • H)
  have g : HasDerivAt G H 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using
      hasDerivAt_exp_smul_const H (0:ℝ)
  have j : G 0 = 1 := by simp [G]
  let C := 1+‖H‖
  have hc : 0 < C := by unfold C;positivity
  rw [Metric.tendsto_nhds]
  intro ε v
  let δ := ε/(2*exp C)
  have u : 0 < δ := by unfold δ;positivity
  have l := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  filter_upwards [eventually_gt_atTop (0:ℕ), l.eventually (local_size f i),
    l.eventually (local_size g j), l.eventually (local_error f g (i.trans j.symm) u)]
    with n k a b d
  have hn : (0:ℝ)<n := by exact_mod_cast k
  have eq : G (1/n)^n = NormedSpace.exp H := by
    letI := NormedAlgebra.restrictScalars ℚ ℝ M
    unfold G
    rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      mul_one_div_cancel hn.ne',one_smul]
  rw [dist_eq_norm,← eq]
  have p := telescope a b (one_le_exp (by positivity)) n
  refine p.trans_lt ((mul_le_mul_of_nonneg_left d (by positivity)).trans_lt ?_)
  rw [← exp_nat_mul,abs_of_pos (by positivity : 0 < 1/(n:ℝ)),mul_left_comm (n:ℝ),
    mul_one_div_cancel hn.ne',mul_one]
  change n * exp C * (δ * (1/n)) < ε
  unfold δ
  field_simp
  linarith

end Magnets.Lee
