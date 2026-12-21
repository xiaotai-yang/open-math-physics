import JointAreaLaws.Input.Energy
import JointAreaLaws.Input.Window

/-! One additive input-precision constant handles the local reconstruction, both observables and all terms in the fourfold probe expansion. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Rates
variable {d R k a : ℕ} {M : Mode}

def components (d k : ℕ) := (d^k)^2
def scaleCost (d R k : ℕ) : ℝ := 1 + errorCost d R k + (components d k:ℝ)^4
def Enough (a d R k : ℕ) := 1000000*scaleCost d R k ≤ (2:ℝ)^a

theorem enough_exists (d R k : ℕ) : ∃ a,Enough a d R k := by
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (1000000*scaleCost d R k) (by norm_num : (1:ℝ)<2)
  exact ⟨a,ha.le⟩

theorem source_bound (S : Source d R) (k : ℕ) (s : ℝ) :
    2*allowance d k S.p ≤ S.loss k s := by
  have hn : 1 ≤ (S.Λ.length:ℝ) := by rw [Box.length];push_cast;linarith [Nat.cast_nonneg (α := ℝ) (S.Λ.side 0)]
  have hb : 1 ≤ 2+S.b+|S.b*s| := by linarith [S.positive,abs_nonneg (S.b*s)]
  have he : 4*(d:ℝ)^k ≤ errorCost d R k := le_add_of_nonneg_left (by positivity)
  apply le_trans (b := 4*(d:ℝ)^k * tiny S.p) (le_of_eq (by unfold allowance;ring))
  exact mul_le_mul he (le_mul_of_one_le_left (tiny_pos _).le (one_le_mul_of_one_le_of_one_le hn hb))
    (tiny_pos _).le (cost_pos ..).le

namespace Job
variable (j : Job M d R k)
def slack := j.ε/1000000
def V := fixedProbe k j.p j.left.support j.left.V
def W := fixedProbe k j.p j.right.support j.right.V

theorem slack_pos : 0 < j.slack := div_pos j.ask.eps (by norm_num)
theorem slack_small : 1000000*j.slack < 1 := by unfold slack;linarith [j.ask.eps_lt]

theorem sum_cost (ha : Enough M.a d R k) :
    j.loss k j.s + (1+(components d k:ℝ)^4)*tiny j.p ≤ j.slack := by
  let t := (j.Λ.length:ℝ)*(2+j.b+|j.b*j.s|)*tiny j.p
  have h₀ : 1 ≤ (j.Λ.length:ℝ)*(2+j.b+|j.b*j.s|) :=
    one_le_mul_of_one_le_of_one_le j.ask.sites (by linarith [j.ask.width])
  have hu : tiny j.p ≤ t := le_mul_of_one_le_left (tiny_pos _).le h₀
  have hc : 0 ≤ scaleCost d R k := by unfold scaleCost;have := cost_pos d R k;positivity
  have he : scaleCost d R k*t ≤ j.slack := by
    apply (mul_le_mul_of_nonneg_left j.ask.small hc).trans
    rw [tiny,slack,← div_eq_mul_inv,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold Enough at ha
    linarith [mul_le_mul_of_nonneg_right ha j.ask.eps.le]
  change errorCost d R k*t+_ ≤ _
  unfold scaleCost at he
  linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+(components d k:ℝ)^4)]

theorem cost (ha : Enough M.a d R k) : j.loss k j.s ≤ j.slack :=
  (le_add_of_nonneg_right (by have := tiny_pos j.p;positivity)).trans (j.sum_cost ha)

theorem bits_bound (ha : Enough M.a d R k) :
    (1+(components d k:ℝ)^4)*tiny j.p ≤ j.slack :=
  (le_add_of_nonneg_left (j.loss_pos k j.s).le).trans (j.sum_cost ha)

theorem tiny_slack (ha : Enough M.a d R k) : tiny j.p ≤ j.slack :=
  (le_mul_of_one_le_left (tiny_pos _).le (le_add_of_nonneg_right (by positivity))).trans
    (j.bits_bound ha)

theorem compared (ha : Enough M.a d R k) :
    Perturb.Small j.H.E j.energy j.s j.relTime j.slack :=
  ⟨(j.thermal_error k _).trans (j.cost ha),(j.real_error k j.s).trans (j.cost ha),
    by linarith [j.slack_small]⟩

theorem changeV (ha : Enough M.a d R k) : Perturb.Change j.left.V j.V j.slack :=
  let h := fixed_bound j.p j.left.limited j.left.localOp j.left.bound
  ⟨h.old,h.new,h.distance.trans ((source_bound _ _ _).trans (j.cost ha))⟩

theorem changeW (ha : Enough M.a d R k) : Perturb.Change j.right.V j.W j.slack :=
  let h := fixed_bound j.p j.right.limited j.right.localOp j.right.bound
  ⟨h.old,h.new,h.distance.trans ((source_bound _ _ _).trans (j.cost ha))⟩

theorem price_bound (ha : Enough M.a d R k) :
    (1+(components d k:ℝ)^4)*j.plan.precisionGoal ≤ j.slack := by
  apply le_trans _ (j.bits_bound ha)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Plan.precisionGoal]
  exact (exp_le_exp.mpr (by change -(2*(j.plan.prec:ℝ)) ≤ -(j.plan.p:ℝ)
                            linarith [j.plan.p_prec,j.plan.prec_min])).trans (tiny_lower le_rfl)

theorem precision_slack (ha : Enough M.a d R k) : j.plan.precisionGoal ≤ j.slack :=
  (le_mul_of_one_le_left j.plan.precisionGoal_pos.le (le_add_of_nonneg_right (by positivity))).trans
    (j.price_bound ha)

end Job


end JointAreaLaws.Input
