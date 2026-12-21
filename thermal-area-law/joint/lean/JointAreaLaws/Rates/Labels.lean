import JointAreaLaws.Rates.Cost

/-! All auxiliary index sets used by the transfer algorithm, including a simultaneous pair of four-layer words, have logarithmic size linear in the spatial width. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Boundary
namespace Plan
variable (a : Plan) {J K : Type} [Fintype J] [Fintype K]

def Fits (J : Type) [Fintype J] := (Fintype.card J:ℝ) ≤ exp (52*a.length:ℝ)
def Aux (J : Type) [Fintype J] := (Fintype.card J:ℝ) ≤ exp (300*a.length:ℝ)

abbrev Direct := Channel.Labels a.dim
abbrev Grid := Fin (2*a.degree+1) × a.Direct
abbrev Active (J : Type) := Bool × J
abbrev SideLabels (J : Type) := Port.Operator.Double (Active J)

theorem nodes_count : (↑(2*a.degree+1:ℕ):ℝ) ≤ exp (4*a.length:ℝ) := by
  have he : (a.degree:ℝ) ≤ (a.length:ℝ)^2 := by
    rw [degree,length];push_cast
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [a.largeR]) (by norm_num))
      (sq_nonneg _)
  push_cast
  have hl : (a.length:ℝ) ≤ exp a.length := bound_exp (by linarith)
  have hh := mul_exp (bound_exp (by norm_num : (2:ℝ) ≤ 1+1))
    (he.trans (power_exp hl (Nat.cast_nonneg _) 2 le_rfl)) (Nat.cast_nonneg _)
    (z := 1+2*a.length) (by push_cast;linarith)
  exact add_exp hh (le_of_eq exp_zero.symm)
    (by linarith [a.length_base,a.base_min]) (by linarith [a.length_base,a.base_min])

theorem direct_count : (Fintype.card a.Direct:ℝ) ≤ exp (48*a.length:ℝ) := by
  unfold Direct Channel.Labels;rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact mul_exp a.length_cap a.length_cap (by positivity) (by linarith)

theorem direct_fit : a.Fits a.Direct :=
  a.direct_count.trans (exp_le_exp.mpr (by linarith [a.length_base,a.base_min]))

theorem grid_fit : a.Fits a.Grid := by
  unfold Fits Grid;rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact mul_exp a.nodes_count a.direct_count (by positivity) (by linarith)

variable {a}
theorem Fits.active (h : a.Fits J) : (Fintype.card (Active J):ℝ) ≤ exp (53*a.length:ℝ) := by
  unfold Active;rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_exp (bound_exp (by norm_num : (2:ℝ) ≤ 1+1)) h (by positivity)
    (by linarith [a.length_base,a.base_min])

theorem Fits.score (h : a.Fits J) : a.Aux (Boundary.Double J) := by
  unfold Aux Boundary.Double;rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  exact mul_exp (bound_exp (by norm_num : (2:ℝ) ≤ 1+1)) (mul_exp h h (by positivity) le_rfl)
    (by positivity) (by linarith [a.length_base,a.base_min])

theorem Fits.pair (h : a.Fits J) :
    (Fintype.card (SideLabels J):ℝ) ≤ exp (110*a.length:ℝ) := by
  have he : (Fintype.card (SideLabels J):ℝ) = 4*(Fintype.card (Active J):ℝ)^2 := by
    simp only [SideLabels,Port.Operator.Double,Fintype.card_prod,Fintype.card_bool];push_cast;ring
  rw [he]
  exact mul_exp (bound_exp (by norm_num : (4:ℝ) ≤ 1+3))
    (power_exp h.active (by positivity) 2 le_rfl) (sq_nonneg _)
    (by push_cast;linarith [a.length_base,a.base_min])

theorem Fits.trace (h : a.Fits J) (g : a.Fits K) : a.Aux (SideLabels J × SideLabels K) := by
  rw [Aux,Fintype.card_prod,Nat.cast_mul]
  exact mul_exp h.pair g.pair (by positivity) (by linarith [a.length_base,a.base_min])

theorem Fits.card (h : a.Fits J) :
    (Fintype.card (Active J):ℝ) ≤ exp a.logSize :=
  h.active.trans (exp_le_exp.mpr (by linarith [a.length_area,a.area_log,a.log_min]))

theorem Aux.card (h : a.Aux J) :
    (Fintype.card J:ℝ) ≤ exp (3*a.logSize) :=
  h.trans (exp_le_exp.mpr (by linarith [a.length_area,a.area_log]))

end Plan


end JointAreaLaws.Rates
