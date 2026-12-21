import JointAreaLaws.Rates.Geometry

/-! A single mesh, step cap, removal penalty and sweep count for all intervals in a merge tree. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Conditioning Segment
namespace Plan
variable (a : Plan) {b : ℝ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

theorem base_exp : (a.base:ℝ) ≤ exp (a.base/100) := by
  have hu : (a.base:ℝ) ≤ 200 * exp (a.base/200) := by
    linarith [add_one_le_exp ((a.base:ℝ)/200)]
  exact hu.trans (mul_exp (bound_exp (by norm_num : (200:ℝ) ≤ 1+200)) le_rfl (exp_pos _).le
    (by linarith [a.base_min]))

theorem u_base : (a.u:ℝ) ≤ a.base := by
  rw [base,Nat.cast_mul];exact le_mul_of_one_le_left (by positivity) (by linarith [a.largeR])

theorem ball_size (hb : b ≤ (a.u:ℝ)^2) : a.ball b ≤ exp (a.base/10) := by
  have h1 := power_exp a.base_exp (by positivity) 3 (y := a.base/10)
    (by push_cast;linarith [a.base_min])
  apply le_trans _ h1
  have hu : b ≤ (a.base:ℝ)^2 := hb.trans (pow_le_pow_left₀ (by positivity) a.u_base _)
  unfold ball
  have ht : b+1 ≤ 100*(a.base:ℝ)^2 := by nlinarith [a.base_min]
  linarith [mul_le_mul_of_nonneg_left ht a.base_pos.le]

theorem mesh_pos : 0 < a.mesh := tiny_pos _
theorem mesh_le : a.mesh ≤ 1 := Numeric.penalty_le _
theorem mesh_upper : a.mesh ≤ exp (-(a.base/2:ℝ)) := tiny_upper (by linarith)

theorem steps_enough (hb : b ≤ (a.u:ℝ)^2) : a.ball b < a.steps*a.mesh^2 := by
  have he : (a.steps:ℝ)*a.mesh^2 = 2^(2*a.base) := by
    rw [steps,mesh,tiny,Nat.cast_pow,Nat.cast_ofNat,inv_pow,← pow_mul,
      show 4*a.base = 2*a.base + a.base*2 by omega,pow_add,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  rw [he]
  refine lt_of_lt_of_le ((a.ball_size hb).trans_lt ?_) (bit_lower (n := 2*a.base)
    (x := a.base) (by push_cast;linarith))
  exact exp_lt_exp.mpr (by linarith [a.base_min])

def settings (a : Plan) (b : ℝ) (o : a.Register A)
    (menu : List (JointAreaLaws.Search.Axis (a.Register A) (a.Register A))) :
    Params (a.Register A) (a.Register A) := ⟨o,o,menu,a.ball b,a.mesh,a.steps⟩

def scans := 100*a.base^3

theorem scans_enough (hb : b ≤ (a.u:ℝ)^2) :
    (2*a.link b+2)-log (a.tolerance/2) ≤ (a.scans:ℝ)/2 := by
  have hu : b ≤ (a.base:ℝ)^2 := hb.trans (pow_le_pow_left₀ (by positivity) a.u_base _)
  have hp : (a.prec:ℝ) ≤ (a.base:ℝ)^2 := by
    rw [prec,base];push_cast
    have he : (a.u:ℝ)+a.p ≤ a.L*(a.u:ℝ)^2 := by
      nlinarith [a.accR,a.wideR,mul_le_mul_of_nonneg_right a.largeR (sq_nonneg (a.u:ℝ))]
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by ring)
  rw [tolerance,log_div (exp_pos _).ne' (by norm_num),log_exp,link,scans]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hu a.base_pos.le,
    mul_le_mul_of_nonneg_right a.base_min (sq_nonneg (a.base:ℝ)),log_two_upper,a.prec_min]

variable {a}

omit [DecidableEq A] in
theorem Alphabet.valid (ha : Alphabet A a) (hb : 0 ≤ b) (hb' : b ≤ (a.u:ℝ)^2)
    (o : a.Register A) {menu : List (JointAreaLaws.Search.Axis (a.Register A) (a.Register A))}
    (hm : ∀ i,i ∈ menu) : (a.settings b o menu).Valid := by
  refine ⟨hm,a.mesh_pos,a.mesh_le,?_,a.steps_enough hb'⟩
  change (Fintype.card (JointAreaLaws.Search.Axis (a.Register A) (a.Register A)):ℝ) *
    (2*(6*a.ball b)*((2+6)*a.mesh)) ≤ 1
  have ht := mul_le_mul ha.axes (a.ball_size hb') (a.ball_nn hb) (exp_pos _).le
  rw [← exp_add] at ht
  have hh := mul_le_mul ht a.mesh_upper a.mesh_pos.le (exp_pos _).le
  rw [← exp_add] at hh
  have hn := mul_exp (bound_exp (by norm_num : (96:ℝ) ≤ 1+96)) hh
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (a.ball_nn hb)) a.mesh_pos.le)
    (z := 0) (by linarith [a.base_min])
  rw [exp_zero] at hn;linarith

omit [DecidableEq A] in
theorem Alphabet.penalty (ha : Alphabet A a) (hb : b ≤ (a.u:ℝ)^2)
    {m : ℕ} (hm : (m:ℝ) ≤ exp a.prec) :
    m * (tax (a.Register A) a.weight *
      exp (Grouped.charge A (a.Inner A) (a.link b) a.u)) ≤ a.tolerance/8 := by
  have h₁ := power_exp a.weight_upper a.weight_pos.le 2
    (y := -(10*a.prec:ℝ)) (by push_cast;linarith)
  have h₂ : tax (a.Register A) a.weight ≤ exp (-(9*a.prec:ℝ)) :=
    mul_exp h₁ (log_dim ha.register) (by positivity) (by linarith [a.base_precR,a.prec_min])
  have h₃ := mul_exp h₂ (exp_le_exp.mpr (ha.charge hb)) (exp_pos _).le
    (z := -(8*a.prec:ℝ)) (by linarith [a.base_precR])
  have h₄ := mul_exp hm h₃ (mul_nonneg (tax_pos _ a.weight_pos).le (exp_pos _).le)
    (z := -(7*a.prec:ℝ)) (by linarith)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8)]
  exact mul_exp h₄ (bound_exp (by norm_num : (8:ℝ) ≤ 1+7)) (by norm_num) (by linarith [a.prec_min])

end Plan


end JointAreaLaws.Rates
