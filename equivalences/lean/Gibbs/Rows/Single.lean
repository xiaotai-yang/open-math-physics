import Gibbs.Rows.Window

/-! # Linearity transports the two estimates through the band integral -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}
open Ordered
variable {d R n : ℕ} {Λ S : Region d} {V : Interaction d} {J r T : ℝ}
  {H : Energy (Bits Λ)} {Z : Op (Bits Λ)}

def moving (D : Energy μ) (s t : ℝ) : Op μ →ₗ[ℂ] Op μ :=
  (flow (ham 1 D.mat) t).toLinearMap.comp
    ((LinearMap.mulRight ℂ (D.power (-s))).comp (LinearMap.mulLeft ℂ (D.power s)))

def realMap (F : Op μ →ₗ[ℂ] Op μ) : Op μ →L[ℝ] Op μ :=
  LinearMap.toContinuousLinearMap {
    toFun := F
    map_add' := map_add F
    map_smul' := by
      intro x A
      change F (x • A) = x • F A
      erw [←Complex.coe_smul x A,←Complex.coe_smul x (F A),map_smul] }

lemma cut_norm (D : Energy μ) (p : ‖P‖ = 1) (q : 0 ≤ T)
    (a : |s| ≤ 2) (t : ℝ) : ‖move D (cut D P T) s t‖ ≤ moveCost T :=
  cut_estimate (D := D) (P := P) (x := scalar T) (realMap (moving D s t)) q (fun _ k => moving_band (P := P) a k D p t)

lemma cut_residual (q : 0 ≤ T) (a : |s| ≤ 2) (h : energy D P Y ≤ x) (t : ℝ) :
    matHsNorm (Regularization.row D (move D (cut D P T) s t) Y) ≤
      sqrt x * moveCost T * exp (π*|t|) := by
  let F := asVector.comp (realMap ((rowMap D Y).comp (moving D s t)))
  rw [←flat_norm]
  refine (cut_estimate (D := D) (P := P) (x := scalar T * sqrt x * exp (π*|t|))
    F q ?_).trans_eq ?_
  · intro u k
    have w := moving_error a k h t
    rw [←flat_norm] at w
    exact w
  unfold moveCost
  ring

def single (T : ℝ) := 2+2*moveCost T

lemma single_ge (q : 0 ≤ T) : 2 ≤ single T := by
  unfold single
  linarith [moveCost_nonneg q]

lemma cut_tested (q : 0 ≤ T) (p : ‖P‖ = 1) (h : energy D P Y ≤ x) :
    Tested D Y (cut D P T) (single T) (sqrt x * single T) := by
  intro s a t
  have b : |1/2+s| ≤ 2 := by
    rw [abs_le] at a ⊢
    constructor <;> linarith
  have c : |s| ≤ 2 := by linarith
  constructor
  · rw [slide_move]
    unfold single
    linarith [cut_norm D p q c t,cut_norm D p q b t]
  apply (cut_residual q c h t).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by unfold single; linarith [moveCost_nonneg q]) (sqrt_nonneg _)) (exp_nonneg _)

end Rows
end Gibbs
