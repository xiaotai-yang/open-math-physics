import Gibbs.Conditioning.Sech
import Gibbs.Conditioning.Weight

/-!
# An exponentially weighted real-time commutator estimate
-/
noncomputable section
open Matrix Finset Real MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Energy ι)

def SlowComm (E A : Op ι) (K : ℝ) :=
  ∀ t, ‖brack E (D.rotate t A)‖ ≤ K * exp |t|

def sechCost := 2 * (∫ x, envelope x ∂onUnit)

lemma sechCost_nonneg : 0 ≤ sechCost :=
  mul_nonneg zero_le_two (integral_nonneg envelope_nonneg)

lemma Energy.rotate_add (s t : ℝ) (A : Op ι) :
    D.rotate s (D.rotate t A) = D.rotate (s+t) A := by
  rw [Energy.rotate,Energy.rotate,Energy.rotate,flow_add,ContinuousLinearMap.mul_apply]

variable {D} {E A : Op ι} {K : ℝ}

theorem SlowComm.average (h : SlowComm D E A K) (hk : 0 ≤ K) {u : ℝ} (hu : |u| ≤ 1) :
    SlowComm D E (D.multiplierMap (multiplier u) A) (sechCost * K) := by
  intro t
  obtain ⟨f,e⟩ := D.sech_integral u A
  let L := (brack E).comp (flow (ham 1 D.mat) t)
  rw [← e]
  change ‖L _‖ ≤ _
  rw [← L.integral_comp_comm f]
  have m (x : ℝ) : ‖L (D.averageIntegrand u A x)‖ ≤ (2 * K * exp |t|) * envelope x := by
    rw [Energy.averageIntegrand,map_smul,norm_smul,norm_mul,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_of_nonneg (weight_pos _).le]
    change _ * ‖brack E (D.rotate t (D.rotate (u*clock x) A))‖ ≤ _
    rw [D.rotate_add]
    apply (mul_le_mul_of_nonneg_left (h _) (mul_nonneg zero_le_two (weight_pos _).le)).trans
    have q : |t+u*clock x| ≤ |t|+|clock x| := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hu
    calc
      _ ≤ 2 * CKG.weight x * (K * exp (|t|+|clock x|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr q) hk)
          (mul_nonneg zero_le_two (weight_pos _).le)
      _ = (2 * K * exp |t|) * (CKG.weight x * exp |clock x|) := by rw [exp_add];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (envelope_bound x) (by positivity)
  apply (norm_integral_le_of_norm_le (envelope_finite.const_mul _) (Filter.Eventually.of_forall m)).trans
  rw [integral_const_mul,sechCost]
  exact le_of_eq (by ring)

theorem SlowComm.now (h : SlowComm D E A K) : ‖brack E A‖ ≤ K := by
  have e : D.rotate 0 A = A := by
    apply D.toBasis_injective
    ext i j : 1
    simp [Energy.rotate_coord,phase]
  simpa only [e,abs_zero,exp_zero,mul_one] using h 0

lemma SlowComm.of_exponential {v s P Q : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) (hp : 0 ≤ P)
    (hq : 0 ≤ Q)
    (p : ∀ t, ‖E * D.rotate t A - D.rotate t A * E‖ ≤
      P * exp (-(1/2)*s) * exp (v*|t|))
    (q : ∀ t, ‖E * D.rotate t A - D.rotate t A * E‖ ≤ Q) :
    SlowComm D E A ((P+Q) * exp (-(Modes.reduced v)*s)) := by
  intro t
  exact (time_split hv hs hp hq (p t) (q t)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (half_le_self (abs_nonneg _))) (by positivity))

end Gibbs
