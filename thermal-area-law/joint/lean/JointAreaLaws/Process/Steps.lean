import JointAreaLaws.Process.Expansion

/-! Relative Schatten estimates for short steps and their ordered product, allowing arbitrary contractions between steps. -/
noncomputable section
namespace JointAreaLaws.Process
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  {P Q : Op X} {x y η : ℝ} {E : Energy X} {z : ℂ}

theorem heat_mul (E : Energy X) (z w : ℂ) :
    heat E z * heat E w = heat E (z+w) := by
  rw [heat_normalize,heat_normalize,heat_normalize,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,cp_mul,← Complex.exp_add,mul_add]

def stepLoss (x : ℝ) := 2*x^2*exp (x+x)

theorem stepLoss_nonneg (t : ℝ) : 0 ≤ stepLoss t := by unfold stepLoss;positivity

theorem relative (h : Expansion P ((-z) • E.mat) x) :
    ‖(P-heat E z)*heat E (-z)‖ ≤ stepLoss x := by
  have g : ‖(-(-z)) • E.mat‖ ≤ x := by
    rw [neg_neg,← norm_neg,← neg_smul]
    exact h.size
  have q := (Expansion.exact_exp g).value
  rw [stepLoss,exp_add,← mul_assoc]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (h.distance (Expansion.exact_exp h.size)) q (norm_nonneg _) (by positivity))

theorem step_error (h : Expansion P ((-z) • E.mat) x) (hz : 0 ≤ z.re)
    (hz' : z.re ≤ 1) (he : stepLoss x ≤ η) :
    sx z.re (P-heat E z) ≤ η * exp (log E.Z*z.re) := by
  have hu := sx_mul le_rfl hz (by simpa using hz') ((P-heat E z)*heat E (-z)) (heat E z)
  rw [zero_add,sx_zero,Matrix.mul_assoc,heat_mul,neg_add_cancel,heat_zero,mul_one] at hu
  exact hu.trans (mul_le_mul ((relative h).trans he) (heat_bound _ hz) (sx_nonneg _ _)
    ((stepLoss_nonneg _).trans he))

theorem step_bound (h : Expansion P ((-z) • E.mat) x) (hz : 0 < z.re)
    (hz' : z.re < 1) (he : stepLoss x ≤ η) (hQ : ‖Q‖ ≤ 1) :
    sx z.re (P*Q) ≤ exp (log E.Z*z.re+η) := by
  have hu := sx_triangle hz hz' (P-heat E z) (heat E z)
  rw [sub_add_cancel] at hu
  have hg := sx_mul hz.le le_rfl (by simpa using hz'.le) P Q
  rw [add_zero,sx_zero] at hg
  refine (hg.trans (mul_le_of_le_one_right (sx_nonneg _ _) hQ)).trans
    (hu.trans ((add_le_add (step_error h hz.le hz'.le he) (heat_bound _ hz.le)).trans ?_))
  rw [exp_add,mul_comm (exp _),← add_one_mul]
  exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le

theorem product (A : List (Op X)) (hx : 0 ≤ x) (hx' : A.length*x ≤ 1)
    (ha : ∀ P ∈ A, sx x P ≤ exp y) :
    sx (A.length*x) A.prod ≤ exp (A.length*y) := by
  induction A with
  | nil => simp [opNorm_one]
  | cons P A ih =>
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul] at hx'
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm,add_mul,one_mul,
      add_comm (_ * y),List.prod_cons,exp_add]
    exact (sx_mul hx (by positivity) (by linarith) _ _).trans
      (mul_le_mul (ha P (by simp)) (ih (by linarith) fun Q hQ => ha Q (by simp [hQ]))
        (sx_nonneg _ _) (exp_pos _).le)

theorem difference_pow (n : ℕ) (hx : 0 < x) (hx' : n*x < 1) (he : 0 ≤ η)
    (hp : sx x P ≤ exp y) (hq : sx x Q ≤ exp y)
    (hd : sx x (P-Q) ≤ η*exp y) :
    sx (n*x) (P^n-Q^n) ≤ n*η*exp (n*y) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,pow_zero,sub_self,sx_zero]
    exact (norm_zero (E := Op X)).le
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hx'
    have hne : 0 ≤ n*x := by positivity
    have hv : sx (n*x) (Q^n) ≤ exp (n*y) := by
      by_cases hh : n = 0
      · simp [hh,opNorm_one]
      exact sx_pow hx.le hq n (Nat.pos_of_ne_zero hh) (by linarith)
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,pow_succ,
      show P^n*P-Q^n*Q = (P^n-Q^n)*P+Q^n*(P-Q) by noncomm_ring]
    refine (sx_triangle (by positivity) hx' _ _).trans ((add_le_add
      ((sx_mul hne hx.le hx'.le _ _).trans
        (mul_le_mul (ih (by linarith)) hp (sx_nonneg _ _) (by positivity)))
      ((sx_mul hne hx.le hx'.le _ _).trans
        (mul_le_mul hv hd (sx_nonneg _ _) (exp_pos _).le))).trans_eq ?_)
    rw [add_mul _ _ y,one_mul,exp_add]
    ring

theorem heat_pow (E : Energy X) (z : ℂ) (n : ℕ) : heat E z ^ n = heat E (n*z) := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ,h,heat_mul,Nat.cast_succ,add_mul,one_mul]

theorem power_error (n : ℕ) (hn : 0 < n) (h : Expansion P ((-z) • E.mat) x)
    (hz : 0 < z.re) (hz' : n*z.re < 1) (he : stepLoss x ≤ η) :
    sx (n*z.re) (P^n-heat E (n*z)) ≤ n*η*exp (log E.Z*(n*z.re)+n*η) := by
  have hz1 : z.re < 1 := (le_mul_of_one_le_left hz.le (show (1 : ℝ) ≤ n by exact_mod_cast hn)).trans_lt hz'
  have hp := step_bound h hz hz1 he (norm_one (α := Op X)).le
  rw [mul_one] at hp
  have he' := (stepLoss_nonneg _).trans he
  have hl := exp_le_exp.mpr (le_add_of_nonneg_right (a := log E.Z*z.re) he')
  have hd := difference_pow n hz hz' he' hp ((heat_bound _ hz.le).trans hl)
    ((step_error h hz.le hz1.le he).trans (mul_le_mul_of_nonneg_left hl he'))
  rw [heat_pow,mul_add,mul_left_comm (n:ℝ)] at hd
  exact hd


end JointAreaLaws.Process
