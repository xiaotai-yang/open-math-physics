import JointAreaLaws.Wire.Trial

/-! Tune the endpoints to simulate either sign of a prescribed
interaction. The common shift cancels in the Gibbs state. -/
noncomputable section
namespace JointAreaLaws.Wire
open Gibbs Matrix Real Finset Lower
open scoped Matrix.Norms.L2Operator

def polarity (x : ℝ) : ℝ := if x < 0 then -1 else 1

theorem polarity_sq (x : ℝ) : polarity x ^ 2 = 1 := by unfold polarity;split <;> norm_num

theorem polarity_val (x : ℝ) : |x| * polarity x = x := by
  unfold polarity;split
  · rename_i h;rw [abs_of_neg h];ring
  · rename_i h;rw [abs_of_nonneg (le_of_not_gt h),mul_one]

variable {n : ℕ}
namespace Line
variable (G : Line n)

def coupling (n : ℕ) (w : ℝ) := √(|w|/(n+1:ℝ))

theorem coupling_nn (n : ℕ) (w : ℝ) : 0 ≤ coupling n w := sqrt_nonneg _

theorem coupling_sq (n : ℕ) (w : ℝ) :
    ((n:ℝ)+1)*coupling n w^2 = |w| := by
  rw [coupling,sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]

def parity := G.cross_term.choose

theorem parity_sq : G.parity^2 = 1 := G.cross_term.choose_spec.1

def strength (w : ℝ) := (-G.parity)*polarity w * coupling n w

theorem strength_sq (w : ℝ) : G.strength w ^ 2 = coupling n w ^ 2 := by
  rw [strength,mul_pow,mul_pow,neg_sq,G.parity_sq,polarity_sq,one_mul,one_mul]

def shift (w : ℝ) := -(coupling n w ^ 2 * (form G.D.H.mat G.u + form G.D.H.mat G.v))

def field (a b : ℝ) := (a:ℂ) • G.inlet + (b:ℂ) • G.outlet
def solution (a b : ℝ) := (a:ℂ) • G.u + (b:ℂ) • G.v

theorem response (a b : ℝ) : Response G.D (G.field a b) (G.solution a b) :=
  (G.response_left.scale a).add (G.response_right.scale b)

theorem energy_shift (a b : ℝ) :
    form G.D.H.mat (G.solution a b) =
    a^2 * form G.D.H.mat G.u + b^2 * form G.D.H.mat G.v + a*b*((n:ℝ)+1)*G.parity := by
  rw [solution,diagonal_sum G.D.H.hermitian,form_scalar,form_scalar,mulVec_smul,
    pair_smul,pair_smul',Complex.star_def,Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  have h : 2*(pair G.u (G.D.H.mat *ᵥ G.v)).re = ((n:ℝ)+1)*G.parity :=
    G.cross_term.choose_spec.2
  linear_combination a*b*h

def perturbation (w a b : ℝ) := G.field (coupling n w*a) (G.strength w*b)
def correction (w a b : ℝ) := G.solution (coupling n w*a) (G.strength w*b)
def state (w a b : ℝ) := trial G.D (G.correction w a b)

theorem tuned (w a b : ℝ) (ha : a^2 = 1) (hb : b^2 = 1) :
    -form G.D.H.mat (G.correction w a b) = G.shift w + w*a*b := by
  rw [correction,G.energy_shift,mul_pow,mul_pow,ha,hb,mul_one,mul_one,G.strength_sq]
  unfold shift
  have h : coupling n w * G.strength w * ((n:ℝ)+1) * G.parity = -w := by
    rw [strength]
    calc
      _ = -(((n:ℝ)+1)*coupling n w^2) * polarity w * G.parity^2 := by ring
      _ = _ := by rw [coupling_sq,G.parity_sq,mul_one,neg_mul,polarity_val]
  linear_combination -(a*b)*h

theorem field_norm (w a b : ℝ) (ha : a^2 = 1) (hb : b^2 = 1) :
    ‖G.perturbation w a b‖ ≤ 2 * coupling n w := by
  apply (norm_add_le _ _).trans
  have h₁ : |coupling n w * a| = coupling n w := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (coupling_nn _ _),sq_abs,mul_pow,ha,mul_one]
  have h₂ : |G.strength w * b| = coupling n w := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (coupling_nn _ _),sq_abs,mul_pow,hb,mul_one,strength_sq]
  rw [norm_smul,norm_smul,G.inlet_norm,G.outlet_norm,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,h₁,h₂];exact le_of_eq (by ring)

def error (n : ℕ) (w : ℝ) := 2*√(((n:ℝ)+1)*|w|)

theorem error_nn (n : ℕ) (w : ℝ) : 0 ≤ error n w := by unfold error; positivity

theorem perturb_bound (w a b : ℝ) (ha : a^2 = 1) (hb : b^2 = 1) :
    ((n:ℝ)+1)*‖G.perturbation w a b‖ ≤ error n w ∧
    ((n:ℝ)+1)*‖G.perturbation w a b‖^2 ≤ 4*|w| := by
  have he := G.field_norm w a b ha hb
  constructor
  · apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)+1)).trans_eq
    rw [← sq_eq_sq₀ (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (coupling_nn _ _)))
      (error_nn _ _),error,mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity)]
    linear_combination 4*((n:ℝ)+1)*coupling_sq n w
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) (by positivity :
    0 ≤ (n:ℝ)+1)).trans_eq
  rw [mul_pow];linarith [coupling_sq n w]

end Line
end JointAreaLaws.Wire
