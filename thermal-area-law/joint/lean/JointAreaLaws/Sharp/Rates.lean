import JointAreaLaws.Sharp.Rebuild

/-! Balancing the strip and the number of slabs. This is where the cube root of the joint temperature and accuracy parameter arises. -/
noncomputable section
namespace JointAreaLaws
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Sharp
variable {u j n : ℕ} {b x C L D B : ℝ} {z : ℂ}

structure Depth (u j : ℕ) (b x : ℝ) (z : ℂ) : Prop where
  pos : 1 ≤ j
  le : j ≤ u
  coefficient : b*‖z‖^2 ≤ u*(j:ℝ)
  cost : x*j ≤ 2*(u:ℝ)^2
  energy : b ≤ (u:ℝ)^2

def target (u : ℕ) (C x : ℝ) := 10*C*u+x
def budget (u : ℕ) (C : ℝ) := ⌈exp (20*C*u)⌉₊

namespace Depth
variable (h : Depth u j b x z)
include h

theorem u_pos : 0 < u := h.pos.trans h.le

theorem cut {r : ℕ} (hr : budget u C < r) (hc : 100 ≤ C)
    (hB : B ≤ C*u*b) (hz : z.re = 1/4) :
    4*B*‖z‖^2/(z.re*j) + target u C x*j ≤ 4*u*log r := by
  have hu := h.u_pos
  have hj : 0 < j := h.pos
  have hC : 0 < C := by linarith
  have hlog : 20*C*u ≤ log r := by
    have he : exp (20*C*u) ≤ (r:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hr.le)
    exact (le_log_iff_exp_le ((exp_pos _).trans_le he)).mpr he
  have h₁ : 4*B*‖z‖^2/(z.re*j) ≤ 16*C*(u:ℝ)^2 := by
    rw [hz,div_le_iff₀ (by positivity)]
    calc
      _ ≤ 4*(C*u*b)*‖z‖^2 := by gcongr
      _ = (4*C*u)*(b*‖z‖^2) := by ring
      _ ≤ (4*C*u)*(u*j) := mul_le_mul_of_nonneg_left h.coefficient (by positivity)
      _ = _ := by ring
  have hj' : (j:ℝ) ≤ u := by exact_mod_cast h.le
  have h₂ := mul_le_mul_of_nonneg_left hj' (by positivity : 0 ≤ 10*C*u)
  have h₃ := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 4*(u:ℝ))
  unfold target
  linarith [h.cost,mul_le_mul_of_nonneg_right hc (sq_nonneg (u:ℝ)),sq_nonneg (u:ℝ)]

theorem remainder (hc : 100 ≤ C) (hB : B ≤ C*u*b)
    (hD : D ≤ exp (C*u)) (hd : 0 ≤ D) (hL : log L ≤ C*u) (hz : z.re = 1/4) :
    D^2 * (16 * exp (z.re*(5 * log L + 2*log 16 + 4*B/(2*u)/(2*u)) - target u C x)) ≤ exp (-x) := by
  have hu : (1:ℝ) ≤ u := by exact_mod_cast h.u_pos
  have hp : 0 < (u:ℝ) := by linarith
  have hC : 0 < C := by linarith
  have ht : 4*B/(2*u)/(2*u) ≤ C*u := by
    rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h.energy (by positivity : 0 ≤ 4*C*u)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hD 2)
    (by positivity : 0 ≤ 16*exp _)).trans ?_
  have h16 := exp_log (by norm_num : (0:ℝ)<16)
  rw [sq,← exp_add]
  conv_lhs => rhs;lhs;rw [← h16]
  rw [← exp_add,← exp_add,exp_le_exp,hz,target]
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]

end Depth

theorem budget_count {a : ℕ} (hc : 100 ≤ C) (hu : 0 < u) (ha : (a:ℝ) ≤ exp (C*u)) :
    (↑(a^2 * budget u C):ℝ) ≤ exp (23*C*u) := by
  have hp : 0 < C := by linarith
  have hu' : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have he : 2 ≤ exp (C*u) := by nlinarith [add_one_le_exp (C*u)]
  have h : (budget u C:ℝ) ≤ exp (C*u) * exp (20*C*u) := by
    have hh := Nat.ceil_lt_add_one (exp_pos (20*C*u)).le
    unfold budget
    nlinarith [one_le_exp_iff.mpr (by positivity : 0 ≤ 20*C*u)]
  push_cast
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) ha 2) h (by positivity)
    (by positivity)).trans_eq ?_
  rw [sq,← exp_add,← exp_add,← exp_add];congr 1;ring

def width (b x : ℝ) := √b + √x + (b*x) ^ (1/3:ℝ)

theorem choose_depth (hb : 0 < b) (hx : 0 ≤ x) {y : ℝ} (hy : b ≤ y)
    (hz : b*‖z‖^2 ≤ y) (hu : width y x ≤ u) :
    ∃ j,Depth u j b x z := by
  have hp := hb.trans_le hy
  have h₁ : √y ≤ u := (le_add_of_nonneg_right (by positivity)).trans
    ((le_add_of_nonneg_right (by positivity)).trans (show √y+√x+(y*x)^(1/3:ℝ) ≤ _ from hu))
  have h₂ : √x ≤ u := (le_add_of_nonneg_left (sqrt_nonneg y)).trans
    ((le_add_of_nonneg_right (by positivity)).trans (show √y+√x+(y*x)^(1/3:ℝ) ≤ _ from hu))
  have h₃ : (y*x)^(1/3:ℝ) ≤ u := (le_add_of_nonneg_left (by positivity)).trans hu
  have hl := (sqrt_pos.mpr hp).trans_le h₁
  have hys := (sqrt_le_iff.mp h₁).2
  have hxs := (sqrt_le_iff.mp h₂).2
  have hc : y*x ≤ (u:ℝ)^3 := by
    have he := pow_le_pow_left₀ (by positivity) h₃ 3
    rwa [← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/3*(↑(3:ℕ):ℝ) = 1 by norm_num,rpow_one] at he
  refine ⟨⌈y/u⌉₊,Nat.ceil_pos.mpr (by positivity),Nat.ceil_le.mpr ?_,?_,?_,hy.trans hys⟩
  · rw [div_le_iff₀ hl,← sq];exact hys
  · exact hz.trans ((div_le_iff₀' hl).mp (Nat.le_ceil _))
  have he := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_nonneg hp.le hl.le)).le hx
  apply he.trans
  rw [mul_add,mul_one,← mul_div_assoc]
  linarith [(div_le_iff₀ hl).mpr (by linarith : x*y ≤ (u:ℝ)^2*u)]
end Sharp

end JointAreaLaws
