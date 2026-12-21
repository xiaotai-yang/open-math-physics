import JointAreaLaws.Process.Residual

/-! The sum over fault sets and the weight change for adding a fault. -/
noncomputable section
namespace JointAreaLaws.Process
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I]
    {a μ d : ℝ}

def overhead (m : ℕ) (a μ d : ℝ) := exp μ * (μ + (1+a/d)^m - 1)

theorem price_sum (a μ : ℝ) :
    ∑ S : Finset I,price a μ S = μ + (1+a)^Fintype.card I - 1 := by
  have hu := prod_one_add (f := fun _ : I => a) univ
  simp only [prod_const,card_univ,powerset_univ] at hu
  rw [hu,← add_sum_erase _ _ (mem_univ (∅:Finset I)),
    ← add_sum_erase _ (fun S : Finset I => a^S.card) (mem_univ ∅)]
  simp only [price,if_true,card_empty,pow_zero]
  have he : ∑ S ∈ (univ : Finset (Finset I)).erase ∅,(if S = ∅ then μ else a^S.card) =
      ∑ S ∈ (univ : Finset (Finset I)).erase ∅,a^S.card := by
    exact sum_congr rfl fun S hS => if_neg (mem_erase.mp hS).1
  rw [he];ring

theorem overhead_nonneg {m : ℕ} (ha : 0 ≤ a) (hm : 0 ≤ μ) (hd : 0 < d) :
    0 ≤ overhead m a μ d :=
  mul_nonneg (exp_pos _).le (sub_nonneg.mpr
    (le_add_of_nonneg_of_le hm (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))))

theorem small_exp (ha : 0 ≤ a) (ha' : a ≤ 1/2) : exp a ≤ 1+2*a := by
  apply (exp_bound_div_one_sub_of_interval ha (by linarith)).trans
  rw [div_le_iff₀ (by linarith : 0 < 1-a)]
  nlinarith

theorem overhead_le {m : ℕ} (ha : 0 ≤ a) (hm : 0 ≤ μ) (hd : 0 < d)
    (he : μ ≤ 1/2) (hl : m*(a/d) ≤ 1/2) :
    overhead m a μ d ≤ 2*μ+4*m*(a/d) := by
  have hu : (1+a/d)^m ≤ exp (m*(a/d)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm];apply add_one_le_exp) _
  have hv := (hu.trans (small_exp (by positivity) hl))
  have hn := overhead_nonneg (m := m) ha hm hd
  rw [overhead] at hn ⊢
  have hi := nonneg_of_mul_nonneg_right hn (exp_pos _)
  exact (mul_le_mul_of_nonneg_right ((small_exp hm he).trans (by linarith : 1+2*μ ≤ 2)) hi).trans
    (by linarith)

omit [Fintype I] in
theorem price_adjust (hd : 0 < d) (a μ : ℝ) {F S : Finset I} (h : Disjoint F S) :
    d^F.card * price a μ S = price (a/d) μ S * d^(F ∪ S).card := by
  rw [card_union_of_disjoint h,pow_add,price,price]
  split
  · subst S;simp [mul_comm]
  rw [div_pow];field_simp

def weighted (d : ℝ) (V : Finset I → ℝ) (F : Finset I) := d^F.card * V F

theorem weighted_residual (hd : 0 < d) (F : Finset I) (a μ : ℝ) (V : Finset I → ℝ)
    {e : ℝ} (h : e ≤ exp μ * ∑ S ∈ Fᶜ.powerset, price a μ S * V (F ∪ S)) :
    d^F.card * e ≤ ∑ S, (exp μ * price (a/d) μ S) *
      (if Disjoint F S then weighted d V (F ∪ S) else 0) := by
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg hd.le _)).trans_eq
  rw [mul_left_comm,Finset.mul_sum]
  simp only [mul_ite,mul_zero,← sum_filter]
  have he : Fᶜ.powerset = univ.filter (fun S => Disjoint F S) := by
    ext S;simp [Finset.subset_compl_iff_disjoint_left]
  rw [he,Finset.mul_sum]
  refine sum_congr rfl fun S hs => ?_
  ·
    rw [← mul_assoc (d^F.card),price_adjust hd _ _ (mem_filter.mp hs).2,weighted];ring


end JointAreaLaws.Process
