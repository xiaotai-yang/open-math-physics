import Gibbs.Averaging.Resolvent

/-! # One averaging step doubles a slowly growing orbit bound -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Averaging
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {L : Generator μ}
  {a b c x y δ ε T r : ℝ} {A B H P Q U X Y : Op μ} {ρ σ τ : State μ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Slow (L : Generator μ) (F : Generator μ) (A : Op μ) (x : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → ‖F (flow L t A)‖ ≤ x * exp (t/2)

lemma Slow.now {F : Generator μ} (h : Slow L F A x) : ‖F A‖ ≤ x := by
  simpa only [flow_zero,ContinuousLinearMap.one_apply,zero_div,exp_zero,mul_one]
    using h 0 le_rfl


lemma orbit_step {F : Generator μ}
    (h : Slow L F A x) (t : ℝ) (u : 0 ≤ t) (s : ℝ) (y : 0 ≤ s) :
    ‖F (flow L t (flow L s A))‖ ≤
      2*x*exp (t/2)*(1/2)*exp ((1-1/2)*s) := by
  have k := h (t+s) (add_nonneg u y)
  rw [flow_add,ContinuousLinearMap.mul_apply,add_div,exp_add] at k
  apply k.trans
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,show (1:ℝ)/2*s = s/2 by ring]
  exact le_of_eq (by ring)

lemma Slow.next {F : Generator μ} (g : H.IsHermitian)
    (h : Slow (ham T H) F A x) (b : B - ham T H B = A) : Slow (ham T H) F B (2*x) := by
  intro t u
  have p : 0 ≤ x := (norm_nonneg _).trans h.now
  have y := mul_nonneg (mul_nonneg zero_le_two p) (exp_pos (t/2)).le
  exact estimate (Rows.realMap (F.comp (flow (ham T H) t)).toLinearMap) b y (1/2)
    (orbit_step h t u) (fun s _ => contract g T s B)

end Gibbs.Averaging
