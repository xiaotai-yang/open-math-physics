import Gibbs.Analysis.Speed
import Gibbs.Quantum.Positive

/-!
# A shifted comparison with an exponentially decaying conclusion
-/
noncomputable section
open Real Set
namespace Gibbs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] {ι : Type*}

def shift (L : X →L[ℂ] X) (b : ℝ) := L + (b:ℂ) • (1 : X →L[ℂ] X)

omit [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] in
lemma shift_flow (L : X →L[ℂ] X) (b t : ℝ) (x : X) :
    evolution (shift L b) t x = (exp (b*t) : ℂ) • evolution L t x := by
  rw [shift, add_comm, evolution_shift, mul_comm b]

theorem damped_speed (V : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ V, 0 < w i)
    (δ : ι → X →L[ℂ] X) (hd : ∀ i ∈ V, ∀ x, ‖δ i x‖ ≤ 2 * ‖x‖)
    (L : X →L[ℂ] X) (P : ι → X →L[ℂ] X)
    (flow : ∀ i ∈ V, ∀ t : ℝ, 0 ≤ t → ∀ x, ‖evolution (P i) t x‖ ≤ 2 * ‖x‖)
    {b : ℝ} (hb : 0 < b)
    (comm : ∀ x R, 0 ≤ R → (∀ j ∈ V, ‖δ j x‖ ≤ R * w j) →
      ∀ i ∈ V, ‖defect (shift L b) (P i) (δ i) x‖ ≤ b/8 * R * w i)
    {A : X} {B : ℝ} (hB : 0 ≤ B) (init : ∀ i ∈ V, ‖δ i A‖ ≤ B * w i)
    {t : ℝ} (ht : 0 ≤ t) (i : ι) (hi : i ∈ V) :
    ‖δ i (evolution L t A)‖ ≤ 4 * B * w i * exp (-(b/2)*t) := by
  have k := finite_speed_to V w hw δ hd (shift L b) P flow (M := b/8) (by positivity) comm hB init ht i hi
  rw [shift_flow, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (exp_pos _)] at k
  apply (mul_le_mul_iff_right₀ (exp_pos (b*t))).mp
  refine k.trans (le_of_eq ?_)
  rw [mul_left_comm, ← exp_add, show b*t + -(b/2)*t = 4*(b/8)*t by ring]

end Gibbs
