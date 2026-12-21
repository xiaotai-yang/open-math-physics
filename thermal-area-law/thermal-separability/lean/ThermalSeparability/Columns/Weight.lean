import ThermalSeparability.Columns.Orbit
import ThermalSeparability.Analysis.Gaussian

/-! A single Poisson profile bounds the angle-averaged discrepancy.
The Gaussian is dominated by both boundary kernels. -/
noncomputable section
namespace ThermalSeparability.Rotation
open Matrix hiding col
open Locality Columns
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Powers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
  {ρ : State (A × B)} {P Q : Powers.Site B} {X Y : Op (A × B)} {z : ℂ}

open MeasureTheory Filter
open scoped Topology

theorem reset_covariant (ρ : State (A × B)) (P : Powers.Site B) :
    Covariant ρ (P.add A) (reset ρ P) := by
  intro z s i
  simp only [reset,α,←Matrix.mul_assoc]
  rw [lp_mul,Matrix.mul_assoc _ (liftPower _ _ (-s)),lp_mul,
    show -s + -z = -(z+s) by ring,add_assoc]

theorem reset_balanced (h : ρ.Faithful) (P : Powers.Site B) : Balanced (reset ρ P) where
  left := reset_iso h _
  right := reset_row h _
  diff := reset_diff h _
  bound r hr := by
    let b := ‖cp ((P.add A).red ρ) (-r)‖
    let K := ∑ i : A×A, ‖link B i‖
    have hk : 0 ≤ K := sum_nonneg fun _ _ => norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    refine ⟨b*K*‖β ρ P (-(1/2))‖*b,by positivity,fun z hz i => ?_⟩
    have g (s : ℂ) (hs : -r ≤ s.re) : ‖α ρ P s‖ ≤ b :=
      (embed_norm _ _).trans (cp_cap _ hs)
    have e : ‖link B i‖ ≤ K := single_le_sum (f:=fun i => ‖link B i‖)
      (fun _ _ => norm_nonneg _) (mem_univ i)
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul (g _ (by simp;linarith [(abs_le.mp hz).1]))
        e (norm_nonneg _) hb)) (norm_nonneg _))) (g _ (by simp;linarith [(abs_le.mp hz).2]))
          (norm_nonneg _) (by positivity))

theorem gaussian_cosh (t : ℝ) : weightG t * cosh (π*(-t))^2 ≤ exp (π^2) := by
  have h : cosh (π*(-t)) ≤ exp |π*t| := by
    rw [mul_neg,cosh_neg,cosh_eq]
    linarith [exp_le_exp.mpr (le_abs_self (π*t)),exp_le_exp.mpr (neg_le_abs (π*t))]
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cosh_pos _).le h 2) (weightG_pos t).le
  apply g.trans
  rw [weightG,sq (exp _),←exp_add,←exp_add,exp_le_exp,abs_mul,abs_of_pos pi_pos]
  nlinarith [sq_nonneg (π-|t|),sq_abs t]

def gaussCost := 4 * exp (π^2)

theorem gaussCost_pos : 0 < gaussCost := by unfold gaussCost;positivity

theorem weighted_discrepancy (h : ρ.Faithful) (k : P.Before Q) (v : ℝ) :
    weightG v * discrepancy ρ P Q v ≤ gaussCost * cost (score ρ Q [P]) (-v) := by
  have b := local_profile h k
  have g := discrepancy_bound h k v
  let f := score ρ Q [P]
  let a := 1-(f (axis (-v))).re
  let c := 1-(f (edge (-v))).re
  have ha : 0 ≤ a := sub_nonneg.mpr (b.left _)
  have hc : 0 ≤ c := sub_nonneg.mpr (b.right _)
  have he : 2*a+2*c ≤ 4*cosh (π*(-v))^2 * cost f (-v) := by
    have hl : π*c ≤ cost f (-v) * cosh (π*(-v))^2 :=
      (div_le_iff₀ (pow_pos (cosh_pos _) 2)).mp (b.edge_bound _)
    have hr : π*a ≤ cost f (-v) * cosh (π*(-v))^2 := by
      by_cases e : -v = 0
      · have e0 : a = 0 := by unfold a f;rw [e,show axis 0 = 0 by simp [axis],b.origin];simp
        rw [e0,mul_zero]
        exact mul_nonneg (b.nonneg _) (sq_nonneg _)
      have ht : π*a/sinh (π*(-v))^2 ≤ cost f (-v) := by
        unfold f
        rw [b.eq e]
        exact le_add_of_nonneg_right (div_nonneg (mul_nonneg pi_pos.le hc) (sq_nonneg _))
      have hp := sq_pos_of_ne_zero (show sinh (π*(-v)) ≠ 0 from
        fun h' => by have := sinh_lower (-v);rw [h',abs_zero] at this;exact e (abs_nonpos_iff.mp this))
      exact ((div_le_iff₀ hp).mp ht).trans (mul_le_mul_of_nonneg_left (by
        linarith [cosh_sq_sub_sinh_sq (π*(-v))]) (b.nonneg _))
    nlinarith only [hl,hr,mul_nonneg (sub_nonneg.mpr two_le_pi) ha,
      mul_nonneg (sub_nonneg.mpr two_le_pi) hc,ha,hc]
  apply (mul_le_mul_of_nonneg_left (g.trans he) (weightG_pos v).le).trans
  unfold gaussCost f
  linarith only [mul_le_mul_of_nonneg_right (gaussian_cosh v) (b.nonneg (-v))]

end ThermalSeparability.Rotation
