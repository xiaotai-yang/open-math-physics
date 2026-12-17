import Gibbs.Open3.Slots

/-!
# The prescribed exponential width and the number of paths

For m = height n the coarse horizontal side has L intervals, where
L = ⌈exp ((α+3)*m)⌉. There are exactly (⌊L/(D*m)⌋ - 1)² vertical paths.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Gibbs.Open3.Slab
open Gibbs.Loop (Frame)
variable {d n T L : ℕ} {α M : ℝ}

def lengthAt (α : ℝ) (n : ℕ) := ⌈exp ((α+3)*height n)⌉₊
def extent (T : ℕ) (α : ℝ) (n : ℕ) := slots T n (lengthAt α n)

lemma length_lower (α : ℝ) (n : ℕ) :
    exp ((α+3)*height n) ≤ lengthAt α n := Nat.le_ceil _

lemma length_exp (h : 10 ≤ α) (n : ℕ) : exp (height n) ≤ lengthAt α n :=
  (exp_le_exp.mpr (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))).trans
    (length_lower _ _)

lemma tall (h : 10 ≤ α) (n : ℕ) : height n ≤ lengthAt α n := by
  exact_mod_cast (show (height n:ℝ) ≤ lengthAt α n by
    linarith [add_one_le_exp (height n),length_exp h n])

lemma extent_lower (h : 10 ≤ α) (v : (pitch T:ℝ) ≤ height n) :
    exp ((α+2)*height n) ≤ extent T α n := by
  by_contra! b
  have y : 1 ≤ exp ((α+2)*height n) :=
    one_le_exp (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have t : (extent T α n:ℝ)+2 ≤ 3 * exp ((α+2)*height n) := by linarith
  have a : (lengthAt α n:ℝ) < ((extent T α n:ℝ)+2) * meshStep T n := by
    unfold extent
    exact_mod_cast slots_cover T n (lengthAt α n)
  have c := a.trans_le (mul_le_mul_of_nonneg_right t (Nat.cast_nonneg _))
  apply ((length_lower α n).trans_lt c).not_ge
  rw [mul_comm (3:ℝ),mul_assoc,show (α+3)*height n = (α+2)*height n + (height n:ℝ)
    by ring,exp_add]
  exact mul_le_mul_of_nonneg_left (step_limit v) (exp_pos _).le

lemma extent_pos (h : 10 ≤ α) (v : (pitch T:ℝ) ≤ height n) : 0 < extent T α n := by
  exact_mod_cast (exp_pos _).trans_le (extent_lower h v)

lemma extent_upper (h : 10 ≤ α) (T n : ℕ) :
    (extent T α n : ℝ) ≤ exp ((α+3)*height n) := by
  have t : extent T α n * 2 ≤ lengthAt α n :=
    (Nat.mul_le_mul_left _ (step_ge T n)).trans (slots_fit T n _)
  have u : (extent T α n:ℝ)*2 ≤ lengthAt α n := by exact_mod_cast t
  have l : 1 ≤ exp ((α+3)*height n) :=
    one_le_exp (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have k : (lengthAt α n:ℝ) < exp ((α+3)*height n)+1 := Nat.ceil_lt_add_one (exp_pos _).le
  linarith

lemma volume (ξ : Frame d) (h : 10 ≤ α) (v : (pitch T:ℝ) ≤ height n) :
    ((physical ξ n (lengthAt α n)).sites.card:ℝ) ≤ exp ((α+5)*height n*d) := by
  have s := width_linear ξ (extent_pos h v)
  have k : (pitch T:ℝ)+1 ≤ exp (height n) :=
    (add_le_add_left v _).trans (add_one_le_exp _)
  have l : (height n:ℝ) ≤ exp (height n) := by linarith [add_one_le_exp (height n)]
  rw [sites,cube_card,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    mul_comm _ (d:ℝ),exp_nat_mul]
  refine pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (s.trans ?_) _
  refine (mul_le_mul (mul_le_mul k l (by positivity) (exp_pos _).le)
    (extent_upper h T n) (by positivity) (by positivity)).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  ring

lemma extent_gain (h : 10 ≤ α) (v : (pitch T:ℝ) ≤ height n) :
    (extent T α n:ℝ) * exp (height n) ≤
    (extent T α n:ℝ)^2 * exp (-(α+1)*height n) := by
  rw [sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (extent_lower h v) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  exact le_of_eq (by ring)

end Gibbs.Open3.Slab
