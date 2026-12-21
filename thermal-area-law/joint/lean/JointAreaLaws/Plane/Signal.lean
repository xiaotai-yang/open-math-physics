import JointAreaLaws.Plane.Hopping

/-! Two weak sites on the left and one on the right give constant
signal strength at distances proportional to the temperature scale. -/
noncomputable section
namespace JointAreaLaws.Plane
open Real Gibbs Matrix Finset
variable {n k : ℕ} {t : ℝ}

def profile (n : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  if j < 2 ∨ n ≤ j then 1 else √t

theorem profile_pos (n : ℕ) (ht : 0 < t) (j : ℕ) : 0 < profile n t j := by
  unfold profile;split <;> positivity

def signal (n : ℕ) (t : ℝ) := exp (-(3*π + n*π/t))

theorem signal_pos (n : ℕ) (t : ℝ) : 0 < signal n t := exp_pos _

theorem signal_le (n : ℕ) (ht : 0 < t) : signal n t ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem sum_profile (n : ℕ) (ht : 0 < t) :
    ∑ j ∈ range (n+1), |-π| / profile n t j ^ 2 ≤ 3*π + n*π/t := by
  have he (j : ℕ) (hj : j ∈ range n) : |-π| / profile n t j ^ 2 ≤
      π/t + (if j = 0 then π else 0) + (if j = 1 then π else 0) := by
    have h := mem_range.mp hj
    simp only [abs_neg,abs_of_pos pi_pos,profile,or_iff_left (not_le.mpr h)]
    have hp : 0 ≤ π/t := by positivity
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with e|e|e
    · subst j;simp [hp]
    · subst j;simp [hp]
    simp [e.not_gt,sq_sqrt ht.le,show j ≠ 0 by omega,show j ≠ 1 by omega]
  rw [sum_range_succ,show profile n t n = 1 from if_pos (Or.inr le_rfl),one_pow,div_one,
    abs_neg,abs_of_pos pi_pos]
  have h := sum_le_sum he
  rw [abs_neg,abs_of_pos pi_pos,sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    sum_ite_eq',sum_ite_eq',← mul_div_assoc] at h
  split_ifs at h <;> linarith [pi_pos]

theorem signal_lower (hn : n = 4*k+1) (ht : 0 < t) :
    signal n t ≤ -(kernel (hopping n (profile n t)) (fun y => (fermion y:ℂ)) (Fin.last n) 0).re := by
  have hh (r : ℝ) (hr : r ≠ 0) := kernel_bound (profile n t) (profile_pos n ht)
    (if_pos (Or.inl (by decide))) (if_pos (Or.inr le_rfl)) hn hr
  have hs := first_pole (hopping n (profile n t)) (Fin.last n) 0
    (by simp [Fin.ext_iff,hn]) (fun r hr => (exp_pos _).le.trans (hh r hr))
  have he : signal n t ≤ (kernel (hopping n (profile n t)) (pole (-π)) (Fin.last n) 0).re :=
    (exp_le_exp.mpr (neg_le_neg (sum_profile n ht))).trans (hh _ (neg_ne_zero.mpr pi_ne_zero))
  linarith [signal_pos n t]

end JointAreaLaws.Plane
