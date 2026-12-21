import ThermalSeparability.Powers.Integrate
import ThermalSeparability.Analysis.Quadratic
import ThermalSeparability.Quantum.ScalarTest

/-!
Modular changes of coordinates in a subalgebra. The endpoint estimates
use the same global state and only two partial-trace identities.
-/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

variable {ρ : State A} {P Q : Site A} {z w : ℂ}

def liftPower (P : Site A) (ρ : State A) (z : ℂ) := P.inc (cp (P.red ρ) z)

def turn (P : Site A) (ρ : State A) (z : ℂ) (X : Op A) :=
  liftPower P ρ (-z) * X * liftPower P ρ z

theorem lp_mul (P : Site A) (ρ : State A) (z w : ℂ) :
    liftPower P ρ z * liftPower P ρ w = liftPower P ρ (z+w) := by
  rw [liftPower,liftPower,← map_mul,cp_mul];rfl

theorem lp_zero (h : ρ.Faithful) (P : Site A) : liftPower P ρ 0 = 1 := by
  rw [liftPower,cp_full _ (P.faithful h),map_one]

theorem lp_unit (h : ρ.Faithful) (P : Site A) (z : ℂ) : IsUnit (liftPower P ρ z) :=
  IsUnit.of_mul_eq_one (liftPower P ρ (-z)) (by rw [lp_mul,add_neg_cancel,lp_zero h])

theorem lp_inverse (h : ρ.Faithful) (P : Site A) (z : ℂ) :
    (liftPower P ρ z)⁻¹ = liftPower P ρ (-z) := by
  apply (lp_unit h P z).mul_right_cancel
  rw [inv_mul (lp_unit h P z),lp_mul,neg_add_cancel,lp_zero h]

theorem lp_star (P : Site A) (ρ : State A) (z : ℂ) :
    (liftPower P ρ z)ᴴ = liftPower P ρ (star z) := by
  rw [liftPower,←embed_star,cp_star];rfl

theorem turn_zero (h : ρ.Faithful) (P : Site A) (X : Op A) : turn P ρ 0 X = X := by
  rw [turn,neg_zero,lp_zero h,one_mul,mul_one]

theorem turn_star (P : Site A) (ρ : State A) (z : ℂ) (X : Op A) :
    (turn P ρ z X)ᴴ = turn P ρ (-star z) Xᴴ := by
  rw [turn,conjTranspose_mul,conjTranspose_mul,lp_star,lp_star,star_neg,turn,
    neg_neg,Matrix.mul_assoc]

theorem turn_add (P : Site A) (ρ : State A) (z w : ℂ) (X : Op A) :
    turn P ρ (z+w) X = turn P ρ z (turn P ρ w X) := by
  rw [turn,neg_add,← lp_mul,add_comm z,←lp_mul]
  simp only [turn,Matrix.mul_assoc]

theorem turn_mul (h : ρ.Faithful) (P : Site A) (z : ℂ) (X Y : Op A) :
    turn P ρ z (X*Y) = turn P ρ z X * turn P ρ z Y := by
  simp only [turn,Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (liftPower _ _ z),lp_mul,add_neg_cancel,lp_zero h,one_mul]

theorem turn_inc (P : Site A) (ρ : State A) (z : ℂ) (T : Op P.L) :
    turn P ρ z (P.inc T) = P.inc (cp (P.red ρ) (-z) * T * cp (P.red ρ) z) := by
  rw [map_mul,map_mul];rfl

theorem turn_inside (h : P.Contains X) (ρ : State A) (z : ℂ) :
    P.Contains (turn P ρ z X) :=
  ((show P.Contains (liftPower P ρ (-z)) from ⟨_,rfl⟩).mul h).mul ⟨_,rfl⟩

theorem turn_mean (h : ρ.Faithful) (k : P.Contains X) (z : ℂ) :
    ρ.mean (turn P ρ z X) = ρ.mean X := by
  rw [turn,←lp_inverse h]
  apply Site.expectation k ((P.inc_unit _).mp (lp_unit h P z))
  rw [←cp_one (P.red ρ),cp_mul,cp_mul,add_comm]

theorem turn_isometric (h : ρ.Faithful) (k : P.Contains X) (hz : z.re = 0) :
    ρ.mean (turn P ρ z X * (turn P ρ z X)ᴴ) = ρ.mean (X * Xᴴ) := by
  have kg : P.Contains Xᴴ := by
    obtain ⟨D,rfl⟩ := k
    exact ⟨Dᴴ,embed_star _ _⟩
  rw [turn_star,show -star z = z by apply Complex.ext <;> simp [hz],
    ← turn_mul h,turn_mean h (k.mul kg)]

theorem turn_half (h : ρ.Faithful) (k : P.Contains X) (hz : z.re = 1/2) :
    ρ.mean (turn P ρ z X * (turn P ρ z X)ᴴ) = ρ.mean (Xᴴ * X) := by
  obtain ⟨D,rfl⟩ := k
  let ψ := P.red ρ
  have he : z + star z = 1 := by
    apply Complex.ext <;> simp [hz]; norm_num
  rw [turn_inc,←embed_star,←map_mul,←embed_star,←map_mul,P.mean,P.mean,State.mean,State.mean]
  change trace (ψ.mat * ((cp ψ (-z) * D * cp ψ z) * (cp ψ (-z) * D * cp ψ z)ᴴ)) =
    trace (ψ.mat * (Dᴴ * D))
  rw [conjTranspose_mul,conjTranspose_mul,cp_star,cp_star,star_neg,←cp_one ψ]
  simp only [←Matrix.mul_assoc]
  rw [cp_mul,show 1 + -z = star z by linear_combination -he,
    Matrix.mul_assoc _ (cp ψ z) (cp ψ (star z)),cp_mul,he,trace_mul_cycle,
    ←Matrix.mul_assoc,←Matrix.mul_assoc,cp_mul,neg_add_cancel,
    cp_full _ (P.faithful h),one_mul,trace_mul_comm _ D,Matrix.mul_assoc]

theorem turn_contraction (ρ : State A) (P : Site A) (hz : z.re = 0) (g : ‖X‖ ≤ 1) :
    ‖turn P ρ z X‖ ≤ 1 := by
  have b (w : ℂ) (e : w.re = 0) : ‖liftPower P ρ w‖ ≤ 1 :=
    (embed_norm _ _).trans ((cp_ball _ e.ge).op e.ge)
  exact (norm_mul_le _ _).trans (mul_le_one₀
    ((norm_mul_le _ _).trans (mul_le_one₀ (b _ (by simp [hz])) (norm_nonneg _) g))
    (norm_nonneg _) (b _ hz))

theorem cauchy_factor (ρ : State A) (hx : (ρ.mean (X * Xᴴ)).re ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖ρ.mean (X * Y)‖ ≤ 1 := by
  have ha : matHsNorm (ρ.eval sqrt * X) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [← gram_trace,gram,conjTranspose_mul,root_star,←Matrix.mul_assoc,
      trace_mul_cycle,←Matrix.mul_assoc,root_sq,Matrix.mul_assoc,one_pow]
    exact hx
  have hb : matHsNorm (Y * ρ.eval sqrt) ≤ 1 := by
    exact (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans (by rw [root_hs,mul_one];exact hy)
  rw [State.mean,← root_sq ρ,Matrix.mul_assoc,trace_mul_comm,←Matrix.mul_assoc,Matrix.mul_assoc]
  exact (norm_trace_mul_le_hsNorm _ _).trans (mul_le_one₀ ha (matHsNorm_nonneg _) hb)

end ThermalSeparability.Powers
