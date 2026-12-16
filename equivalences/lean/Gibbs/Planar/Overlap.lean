import Gibbs.Planar.Discriminate
import Gibbs.Recovery.Pairing
import Gibbs.Quantum.Pressure

/-! # The last change in the two-replica argument -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Planar

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : State ι} {A X : Op ι} {δ : ℝ}

def reserve (K : ℝ) := exp (-(8 * (K+1)))

lemma reserve_pos (K : ℝ) : 0 < reserve K := exp_pos _

lemma reserve_small {K : ℝ} (k : 0 ≤ K) : reserve K ≤ 1/4 := by
  rw [reserve,exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (8*(K+1))])

variable [Nonempty ι]

lemma overlap_core {K : ℝ} (h : ρ.Covered σ) (k : 0 ≤ K) (d : ρ.entropy σ ≤ 2*K)
    (hA : ‖A‖ ≤ 1) {z : ℂ} (a : ‖z‖ ≤ 1) (b : ‖ρ.mean A - z‖ ≤ 1/4) :
    (σ.mean A - z).re ≤ 2*(1-reserve K) := by
  by_contra! e
  rw [Complex.sub_re] at e
  have x := (Complex.re_le_norm _).trans ((σ.mean_bound _).trans hA)
  have y := (Complex.abs_re_le_norm _).trans a
  have w := (Complex.re_le_norm _).trans b
  rw [Complex.sub_re] at w
  have l := obstruction h (reserve_pos K) hA
    (by linarith [reserve_small k]) (by linarith [(abs_le.mp y).1])
  rw [reserve,log_exp] at l
  linarith

/-- The cost K of the last change need not be bounded uniformly in the volume. -/
theorem last_change (D E : Energy ι) {K : ℝ} (h : ‖E.mat - D.mat‖ ≤ K)
    (hA : ‖A‖ ≤ 1) {z : ℂ} (a : ‖z‖ ≤ 1) (b : ‖D.gibbs.mean A - z‖ ≤ 1/4) :
    ‖(z - E.gibbs.mean A)/2‖ ≤ 1-reserve K := by
  have d : D.gibbs.entropy E.gibbs ≤ 2*K := by
    rw [Energy.entropy_gibbs]
    linarith [(Complex.re_le_norm _).trans (D.gibbs.mean_bound (E.mat-D.mat)),
      (abs_le.mp (D.pressure_lipschitz E)).2]
  obtain ⟨c,x,y⟩ := Recovery.align (E.gibbs.mean A - z)
  have l : ‖star c‖ = 1 := by
    have t := congrArg norm x
    rw [norm_mul,norm_one,norm_star] at t
    rw [norm_star]
    nlinarith [norm_nonneg c]
  have r := overlap_core (A:=star c • A) (z:=star c*z)
    (D.gibbs.covered_of_faithful _ E.faithful) ((norm_nonneg _).trans h) d
    (by rwa [norm_smul,l,one_mul]) (by rwa [norm_mul,l,one_mul])
    (by rwa [State.mean_smul,← mul_sub,norm_mul,l,one_mul])
  rw [State.mean_smul,← mul_sub,y,Complex.ofReal_re] at r
  rw [norm_div,norm_sub_rev,Complex.norm_ofNat]
  linarith

end Gibbs.Planar
