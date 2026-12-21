import JointAreaLaws.Sampling.Disk
import Mathlib.Data.Nat.Dist

/-! The product of the inverse grid spacings grows only exponentially. There is no factor of the grid size in the exponent. -/
noncomputable section
namespace JointAreaLaws.Sampling
open Real Finset Filter
open scoped Topology
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {n i : ℕ}

theorem grid_product (hi : i ≤ n) :
    ∏ j ∈ (range (n+1)).erase i,(Nat.dist i j:ℝ) = i.factorial * ((n-i).factorial:ℝ) := by
  have hu : (range (n+1)).erase i = range i ∪ Ico (i+1) (n+1) := by
    ext j;simp;omega
  have hd : Disjoint (range i) (Ico (i+1) (n+1)) := disjoint_left.mpr (by
    intro j hj hk;simp at *;omega)
  rw [hu,prod_union hd,prod_Ico_eq_prod_range,show n+1-(i+1)=n-i by omega]
  have he (m : ℕ) : ∏ j ∈ range m,((j+1:ℕ):ℝ) = m.factorial := by
    rw [← Nat.cast_prod,prod_range_add_one_eq_factorial]
  congr 1
  · rw [← he,← prod_range_reflect (fun j => ((j+1:ℕ):ℝ))]
    apply prod_congr rfl
    intro j hj
    rw [mem_range] at hj
    congr 1;unfold Nat.dist;omega
  rw [← he]
  apply prod_congr rfl
  intro j hj
  congr 1;unfold Nat.dist;omega

theorem exp_four (n : ℕ) : exp (n:ℝ) ≤ (4:ℝ)^n := by
  have h : 1 ≤ log (4:ℝ) := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [log_inv] at hh
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)];linarith
  rw [← le_log_iff_exp_le (by positivity),log_pow]
  exact le_mul_of_one_le_right (by positivity) h

theorem product_bound (hi : i ≤ n) :
    ∏ j ∈ (range (n+1)).erase i,(2*(n:ℝ)/Nat.dist i j) ≤ 32^n := by
  rw [prod_div_distrib,grid_product hi,prod_const,card_erase_of_mem
    (mem_range.mpr (show i < n+1 by omega)),card_range,Nat.add_sub_cancel,mul_pow]
  have he (k) : (n:ℝ)^k/k.factorial ≤ 4^n :=
    (pow_div_factorial_le_exp _ (by positivity) k).trans (exp_four n)
  calc
    _ = 2^n * ((n:ℝ)^i/i.factorial * ((n:ℝ)^(n-i)/(n-i).factorial)) := by
      rw [div_mul_div_comm,← pow_add,Nat.add_sub_of_le hi,mul_div_assoc]
    _ ≤ (2:ℝ)^n*(4^n*4^n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (he i) (he _) (by positivity) (by positivity))
        (by positivity)
    _ = _ := by rw [← mul_pow,← mul_pow];norm_num

theorem grid_distance (i j : ℕ) :
    ‖(i:ℂ)-j‖ = (Nat.dist i j:ℝ) := by
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  rcases le_total i j with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)),Nat.dist_eq_sub_of_le h,Nat.cast_sub h]
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h]


end JointAreaLaws.Sampling
