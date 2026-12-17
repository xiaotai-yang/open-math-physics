import Magnets.Current.Kernel

/-! # Passing a real-time propagation estimate through the two sech filters -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C P Q U V : Op ι} {z w : ℂ}
variable {D : Energy ι} {K u t : ℝ}

open MeasureTheory CKG

def Slow (D : Energy ι) (L : Generator ι) (A : Op ι) (K : ℝ) :=
  ∀ t, ‖L (D.rotate t A)‖ ≤ K * exp (|t|/2)

variable {L : Generator ι}

theorem Slow.average (h : Slow D L A K) (hk : 0 ≤ K) {u : ℝ} (hu : |u| ≤ 2) :
    Slow D L (D.multiplierMap (multiplier u) A) (sechCost * K) := by
  intro t
  obtain ⟨f,e⟩ := D.sech_integral u A
  let R := L.comp (flow (ham 1 D.mat) t)
  rw [← e]
  change ‖R _‖ ≤ _
  rw [← R.integral_comp_comm f]
  have m (x : ℝ) : ‖R (D.averageIntegrand u A x)‖ ≤ (2 * K * exp (|t|/2)) * envelope x := by
    rw [Energy.averageIntegrand,map_smul,norm_smul,norm_mul,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_of_nonneg (weight_pos _).le]
    change _ * ‖L (D.rotate t (D.rotate (u*clock x) A))‖ ≤ _
    rw [D.rotate_add]
    apply (mul_le_mul_of_nonneg_left (h _) (mul_nonneg zero_le_two (weight_pos _).le)).trans
    have q : |t+u*clock x|/2 ≤ |t|/2+|clock x| := by
      have l := abs_add_le t (u*clock x)
      rw [abs_mul] at l
      linarith only [l,mul_le_mul_of_nonneg_right hu (abs_nonneg (clock x))]
    calc
      _ ≤ 2 * CKG.weight x * (K * exp (|t|/2+|clock x|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr q) hk)
          (mul_nonneg zero_le_two (weight_pos _).le)
      _ = (2 * K * exp (|t|/2)) * (CKG.weight x * exp |clock x|) := by rw [exp_add];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (envelope_bound x) (by positivity)
  apply (norm_integral_le_of_norm_le (envelope_finite.const_mul _) (Filter.Eventually.of_forall m)).trans
  rw [integral_const_mul,sechCost]
  exact le_of_eq (by ring)

theorem Slow.now (h : Slow D L A K) : ‖L A‖ ≤ K := by
  have e : D.rotate 0 A = A := by
    apply D.toBasis_injective
    ext i j : 1
    simp [Energy.rotate_coord,phase]
  simpa only [e,abs_zero,zero_div,exp_zero,mul_one] using h 0


def filterCost := (1/2)*sechCost*sechCost

lemma filterCost_nonneg : 0 ≤ filterCost := by
  have := sechCost_nonneg
  unfold filterCost
  positivity

theorem Slow.filtered (h : Slow D L A K) (hk : 0 ≤ K) :
    ‖L (smear D 2 A)‖ ≤ filterCost * K := by
  letI := IsScalarTower.restrictScalars ℝ ℂ (Op ι)
  have d (u : ℝ) := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u
    (smear_derivative D A u)
  let B := fun u => D.multiplierMap (multiplier u) (D.multiplierMap (multiplier u) A)
  have m : ∀ u ∈ Set.Ico (0:ℝ) 2, ‖L ((1/4:ℂ) • B u)‖ ≤
      (1/4) * (sechCost * (sechCost * K)) := by
    intro u hu
    have k : |u| ≤ 2 := (abs_of_nonneg hu.1).le.trans hu.2.le
    have s := ((h.average hk k).average (mul_nonneg sechCost_nonneg hk) k).now
    rw [map_smul,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left s (by norm_num)
  have z := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u => L (smear D u A)) (fun x _ => (d x).hasDerivWithinAt) m 2
    ⟨by norm_num,le_rfl⟩
  simp only [smear_zero,map_zero,sub_zero] at z
  exact z.trans_eq (by unfold filterCost;ring)

lemma smear_norm (D : Energy ι) (A : Op ι) : ‖smear D 2 A‖ ≤ filterCost * ‖A‖ := by
  have p : Slow D 1 A ‖A‖ := fun t => (D.rotate_norm t A).trans
    (le_mul_of_one_le_right (norm_nonneg _) (one_le_exp (by positivity)))
  exact p.filtered (norm_nonneg _)

end Magnets.Ward
