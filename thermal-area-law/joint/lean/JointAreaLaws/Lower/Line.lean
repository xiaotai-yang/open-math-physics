import JointAreaLaws.Lower.LineWitness

/-! Theorem 3(i), including the precise logarithmic exponent and the
quantifier over every sufficiently large real temperature parameter. -/
noncomputable section
namespace JointAreaLaws
open Real

namespace Lower.Tape

theorem budget_floor (m : ℕ) (hm : 1 ≤ m) : (2:ℝ)^m ≤ budgetFor m := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have ha : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  have hb : 1 ≤ (2*(m:ℝ))^3 := one_le_pow₀ (by linarith)
  unfold budgetFor
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hb)
  nlinarith

theorem choose_size (b : ℝ) (hb : budgetFor 8 ≤ b) :
    ∃ m, 8 ≤ m ∧ budgetFor m ≤ b ∧ b < budgetFor (m+1) := by
  have h : ∃ k : ℕ, b < budgetFor (8+k) := by
    obtain ⟨k,hk⟩ := exists_nat_gt b
    have he : (k:ℝ) ≤ 2^(8+k) :=
      by exact_mod_cast (show k ≤ (2:ℕ)^(8+k) by have := Nat.lt_two_pow_self (n := 8+k);omega)
    exact ⟨k,hk.trans_le (he.trans (budget_floor _ (by omega)))⟩
  have e : b < budgetFor (8+Nat.find h) := Nat.find_spec h
  have hn : Nat.find h ≠ 0 := by intro he;rw [he,add_zero] at e;exact hb.not_gt e
  let k := Nat.find h - 1
  have ht : k+1 = Nat.find h := by unfold k;omega
  exact ⟨8+k,by omega,le_of_not_gt (Nat.find_min h (by omega)),by rwa [add_assoc,ht]⟩

theorem cost_to_rate (b : ℝ) (m : ℕ) (hm : 8 ≤ m) (hb : budgetFor m ≤ b)
    (hu : b < budgetFor (m+1)) :
    lineRate b (1/1000000000000) ≤ (2:ℝ)^m / 10 := by
  have h₂ := (budget_floor m (by omega)).trans hb
  have hp : 0 < b := lt_of_lt_of_le (by positivity) h₂
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  let L := log (2+b)
  have hlog : (m:ℝ)/2 ≤ L := by
    have hh := log_le_log (by positivity : (0:ℝ) < 2^m) (by linarith : (2:ℝ)^m ≤ 2+b)
    rw [log_pow] at hh
    have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [log_inv] at he
    unfold L
    nlinarith
  have hl : 0 < L := by linarith
  have hc : (2*((m:ℝ)+1))^3 ≤ (8*L)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hs : b ≤ 132*100000000000000*((2:ℝ)^m * 2)^2 * (8*L)^3 := by
    unfold budgetFor at hu
    rw [pow_succ,Nat.cast_add,Nat.cast_one] at hu
    exact hu.le.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  unfold lineRate
  change _ / L^(3/2:ℝ) ≤ _
  rw [div_le_iff₀ (by positivity),← sq_le_sq₀ (by positivity) (by positivity),
    mul_pow,sq_sqrt hp.le,mul_pow,← Real.rpow_mul_natCast hl.le,
    show (3/2:ℝ)*(↑(2:ℕ):ℝ) = (↑(3:ℕ):ℝ) by norm_num,rpow_natCast]
  linarith [show 0 ≤ ((2:ℝ)^m)^2 * L^3 by positivity]

end Lower.Tape

open Lower.Tape

theorem matching_line (b : ℝ) (hb : budgetFor 8 ≤ b) : LineExample 128 2 b (1/1000000000000) := by
  obtain ⟨m,hm,hl,hu⟩ := choose_size b hb
  obtain ⟨Λ,H,A,hA,h⟩ := witness m hm b hl
  exact ⟨Λ,H,A,hA,(cost_to_rate b m hm hl hu).trans h⟩

theorem matching_line_uniform :
    ∃ (d R : ℕ) (c b₀ : ℝ), 0 < d ∧ 0 < R ∧ 0 < c ∧ 0 < b₀ ∧
      ∀ b ≥ b₀, LineExample d R b c := by
  exact ⟨128,2,1/1000000000000,budgetFor 8,by decide,by decide,by norm_num,
    (show 0 < (2:ℝ)^8 by norm_num).trans_le (budget_floor 8 (by decide)),matching_line⟩

end JointAreaLaws
