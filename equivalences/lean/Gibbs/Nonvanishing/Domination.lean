import Gibbs.Nonvanishing.Truncation

/-! # Choose the insertion depth one polynomial degree above the logarithmic penalty -/
noncomputable section
open Real Finset Filter
namespace Gibbs.Nonvanishing
open Remote Direct
variable {d R n m k s t : ℕ} {Λ Z B : Region d} {z : Site d} {F : Family d}
  {a b c C A ε J L δ γ x : ℝ}

def degree (d : ℕ) := (d+1)*2+1

lemma large_power (d : ℕ) (i : 1 ≤ m) : m^2 ≤ m^degree d :=
  pow_le_pow_right₀ i (by unfold degree; omega)

lemma deeper (d : ℕ) : Tendsto (fun m : ℕ => m^degree d) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with m j i
  exact j.trans ((show m ≤ m^2 by nlinarith).trans (large_power d i))

lemma geometry (d R : ℕ) : ∀ᶠ m : ℕ in atTop, 7*m+R+R ≤ (m^degree d)^4 := by
  filter_upwards [eventually_ge_atTop (7+R+R)] with m h
  have i : 1 ≤ m := by omega
  have u := large_power d i
  have y := pow_le_pow_right₀ (one_le_pow₀ i (n := degree d)) (show 1 ≤ 4 by decide)
  rw [pow_one] at y
  exact (show 7*m+R+R ≤ m^2 by nlinarith).trans (u.trans y)

lemma weight_le (d R : ℕ) (j : 0 ≤ J) :
    ∀ᶠ m : ℕ in atTop, Direct.weight d R J (countAt d m) ≤ exp (rate/2 * ((m^degree d:ℕ):ℝ)) := by
  let w := Rows.energyRate d R J 1
  have h : 0 < w := Rows.energyRate_pos d R j zero_le_one
  obtain ⟨N,b⟩ := exists_nat_gt (w*(1+15^d)^2/(rate/2))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with m t i
  have u := (div_lt_iff₀ (half_pos rate_pos)).mp (b.trans_le (Nat.cast_le.mpr t))
  apply exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (count_bound d i) 2) h.le).trans
  rw [mul_pow,←mul_assoc,degree,Nat.cast_pow,pow_succ (m:ℝ) ((d+1)*2),pow_mul]
  apply (mul_le_mul_of_nonneg_right u.le (sq_nonneg _)).trans
  exact le_of_eq (by ring)

end Gibbs.Nonvanishing
