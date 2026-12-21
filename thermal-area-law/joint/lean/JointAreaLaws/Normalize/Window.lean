import JointAreaLaws.Normalize.Correction

/-! The logarithm of the physical partition function per group is bounded by a polynomial in the local workspace. Dividing by the number of groups is essential before exponentiation. -/
noncomputable section
namespace JointAreaLaws.Normalize
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}

variable (j : Job M d R t)
def window (j : Job M d R t) := 2 * span R (width j) * (d + j.u^2 * many R) + 1
def power (j : Job M d R t) (z : ℚ) := -z / (2 * (rows j:ℚ))

theorem row_pos : 0 < rows j := groups_pos _ _ _
theorem row_one : (1:ℝ) ≤ rows j := by exact_mod_cast row_pos j

theorem delta_small (ha : Enough M.a d R t) : j.plan.delta ≤ j.slack :=
  (exp_le_exp.mpr (show -(3*(j.plan.prec:ℝ)) ≤ -(2*(j.plan.prec:ℝ))
    by linarith [j.plan.prec_min])).trans (j.precision_slack ha)

theorem error_small (ha : Enough M.a d R t) : j.plan.error ≤ j.slack :=
  (exp_le_exp.mpr (show -(10*(j.plan.prec:ℝ)) ≤ -(2*(j.plan.prec:ℝ))
    by linarith [j.plan.prec_min])).trans (j.precision_slack ha)

theorem physical_log (ha : Enough M.a d R t) {z : ℚ}
    (hz : |(z:ℝ)-log j.energy.Z| ≤ 2*j.plan.delta) :
    |(z:ℝ)-log j.H.E.Z| ≤ 3*j.slack := by
  have he := (j.compared ha).log
  rw [abs_le] at he hz ⊢
  constructor <;> linarith [delta_small j ha]

theorem norm_bound :
    ‖j.H.E.mat‖ ≤ (j.u:ℝ)^2 * (j.n * (many R:ℝ)) := by
  have he := j.toSource.ideal_norm
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg j.positive.le,
    inv_mul_le_iff₀ j.positive] at he
  have hh : j.b ≤ (j.u:ℝ)^2 := (beta_error j.p _).1.trans j.cold
  exact he.trans (mul_le_mul_of_nonneg_right hh (by positivity))

theorem pressure_bound :
    |log j.H.E.Z| ≤ j.n * ((d:ℝ) + (j.u:ℝ)^2*many R) := by
  rw [← Stitch.logZ]
  apply (Field.pressure_size j.H.E.hermitian).trans
  apply (add_le_add (config_cost j.Λ) (norm_bound j)).trans
  change (j.n:ℝ)*d + _ ≤ _
  exact le_of_eq (by ring)

theorem power_bound (hm : Packing.Suitable M d R t) {z : ℚ}
    (hz : |(z:ℝ)-log j.energy.Z| ≤ 2*j.plan.delta) :
    |(power j z:ℝ)| ≤ window j := by
  have he := abs_le.mp (physical_log j hm.enough hz)
  have hs := abs_le.mp (pressure_bound j)
  have hu : |(z:ℝ)| ≤ 1+j.n * ((d:ℝ) + (j.u:ℝ)^2*many R) := by
    rw [abs_le];constructor <;> linarith [j.slack_small,j.slack_pos]
  have hr : 0 < (rows j:ℝ) := by exact_mod_cast row_pos j
  have hn : (j.n:ℝ) ≤ 2*(rows j*(span R (width j):ℝ)) := by
    exact_mod_cast (geometry j hm.radius).upper
  rw [power,Rat.cast_div,Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,
    abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*(rows j:ℝ)),div_le_iff₀ (by positivity)]
  have ht : |(z:ℝ)| ≤ (window j:ℝ)*rows j := by
    apply hu.trans
    have hv := mul_le_mul_of_nonneg_right hn (show 0 ≤ (d:ℝ)+(j.u:ℝ)^2*many R by positivity)
    unfold window;push_cast;linarith [row_one j]
  exact ht.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem window_size (h : Wiring.Basics C f) : Small C.r (fun i => window (f i)) :=
  (((h.size.trans (small_span f)).scale 2).mul ((Small.const _ d).add
    ((h.u_small.pow 2).mul (Small.const _ (many R))))).add_right 1


end JointAreaLaws.Normalize
