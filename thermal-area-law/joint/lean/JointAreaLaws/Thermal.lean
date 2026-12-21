import JointAreaLaws.Temperature
import JointAreaLaws.Reflected

/-!
Proposition 1, Theorem 1 and Corollary 1 of the short manuscript.
The constants below depend only on dimension, on-site dimension bound
and interaction range. The exponent is uniform in the volume, cut, and x.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs Matrix Real Filter
open scoped Topology

theorem scale_nonneg {b : ℝ} (h : 0 ≤ b) : 0 ≤ scale b := le_min h (sqrt_nonneg _)

theorem scale_mono : Monotone scale :=
  fun _ _ h => min_le_min h (sqrt_le_sqrt h)

def areaCost (D d R : ℕ) := max (Box.linearCost D d R) (Box.rootCost D (max d 1) R)

theorem areaCost_pos (D d R : ℕ) : 0 < areaCost D d R :=
  (Box.rootCost_pos (le_max_right d 1) D R).trans_le (le_max_right _ _)

namespace Box.Local
variable {D d R : ℕ} {Λ : Box D d} {x b : ℝ} (H : Λ.Local R b) (A : Λ.Region)

theorem small_power (hr : 1 ≤ R) (hb : 0 < b) (hx : 0 < x) (hx' : x ≤ 1/2)
    (δ : ℝ) (hδ : 0 < δ) :
    Cheap (1/x) (Λ.across A (H.power x))
      (exp (areaCost D d R * Λ.boundary A * scale (b*x)) + δ) := by
  have hlin := H.linear_thermal A hb hx (by linarith) δ hδ
  by_cases ha : Λ.boundary A = 0
  · simpa only [ha,Nat.cast_zero,mul_zero,zero_mul] using hlin
  rcases le_total (b*x) 1 with ht|ht
  · apply hlin.mono
    have he : b*x ≤ √(b*x) := by
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      rw [sq_sqrt (by positivity)]
      exact pow_le_of_le_one (by positivity) ht (by norm_num)
    rw [scale,min_eq_left he]
    exact add_le_add (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))) le_rfl
  · apply (H.sqrt_thermal A hr hb hx hx' ht (Nat.one_le_iff_ne_zero.mpr ha)).mono
    have he : √(b*x) ≤ b*x := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    rw [scale,min_eq_right he,areaCost,max_eq_left Λ.size_pos]
    apply le_trans _ (le_add_of_nonneg_right hδ.le)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))

theorem double_power (hx : 0 < x) :
    Λ.across A (H.power (x/2)) * Λ.across A (H.power (x/2)) = Λ.across A (H.power x) := by
  rw [across,across,submatrix_mul_equiv,power,power,← cp_real H.σ (x/2) (by positivity),
    ← cp_real H.σ x hx,cp_mul,← Complex.ofReal_add,add_halves]

theorem thermal (hr : 1 ≤ R) (hb : 0 < b) (hx : 0 < x) (hx' : x ≤ 1) :
    projective (1/x) (Λ.across A (H.power x)) ≤
      exp (2*areaCost D d R * Λ.boundary A * scale (b*x)) := by
  let C := areaCost D d R * Λ.boundary A
  let B := exp (C * scale (b*(x/2)))
  have hc : 0 ≤ C := mul_nonneg (areaCost_pos _ _ _).le (Nat.cast_nonneg _)
  have hz : 0 < x/2 := by positivity
  have hm (δ : ℝ) (hδ : 0 < δ) :
      projective (1/x) (Λ.across A (H.power x)) ≤ (B+δ)*(B+δ) := by
    have h := H.small_power A hr hb hz (by linarith) δ hδ
    have e := (Cheap.mul hz hz (by linarith) h h).bound
    rw [add_halves,H.double_power A hx] at e
    exact e
  have ht : Tendsto (fun δ : ℝ => (B+δ)*(B+δ)) (𝓝[>] 0) (𝓝 (B*B)) := by
    have h : Continuous (fun δ : ℝ => (B+δ)*(B+δ)) := by fun_prop
    simpa using h.continuousWithinAt (x := 0) (s := Set.Ioi 0)
      |>.tendsto
  apply (ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun δ h => hm δ h)).trans
  unfold B
  rw [← exp_add,exp_le_exp,← two_mul,show 2 * areaCost D d R * Λ.boundary A = 2*C by
    unfold C; ring, mul_assoc 2 C]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (scale_mono (show b*(x/2) ≤ b*x by nlinarith)) hc) (by norm_num : (0:ℝ) ≤ 2)

end Box.Local

/-- Proposition 1. -/
theorem thermal_area_law : ThermalLaw := by
  intro D d R hr
  refine ⟨2*areaCost D d R,mul_pos (by norm_num) (areaCost_pos _ _ _),?_⟩
  intro b hb Λ H A x hx hx'
  exact H.thermal A hr hb hx hx'

/-- Theorem 1. -/
theorem mutual_information : MutualInformationLaw := thermal_area_law.half.mi

/-- Corollary 1. -/
theorem reflected_entropy : ReflectedLaw := thermal_area_law.half.reflected

end JointAreaLaws
