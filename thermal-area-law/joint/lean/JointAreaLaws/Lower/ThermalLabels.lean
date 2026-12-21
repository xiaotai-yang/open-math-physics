import JointAreaLaws.Lower.Eigenvectors

/-! At inverse temperature proportional to N² (2m)³, few labels are
missing. The probability of an illegal configuration is exponentially
small in N. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Gibbs Matrix Real Finset
variable {m n : ℕ} [NeZero m]

def cooling (m n : ℕ) : ℝ := 100000000000000 * rate m n

theorem cooling_pos (m n : ℕ) [NeZero m] : 0 < cooling m n :=
  mul_pos (by norm_num) rate_pos

def vacancies (ρ : State (Space m n)) :=
  ∑ p : Good m n, Lower.diag ρ (code m n p) * ((n+1:ℝ) - (labels p.2).card)

theorem vacancy_eq (ρ : State (Space m n)) :
    vacancies ρ = ∑ i, ρ.p i * ∑ x ∈ legal m n, defectEnergy (lookup (column ρ i) x) := by
  simp only [vacancies,diag_columns,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,Finset.sum_subtype (legal m n) (p := fun x => x ∈ legal m n)
    (fun _ => Iff.rfl),mul_sum]
  apply sum_congr rfl
  intro x _
  rw [defectEnergy,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [lookup_code (column ρ i) (x,d),Fintype.card_fin]
  push_cast
  ring

theorem vacancies_le (ρ : State (Space m n)) :
    vacancies ρ ≤ 1 + 468000000 * rate m n * (ρ.mean (ham m n)).re := by
  rw [vacancy_eq,mean_form]
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (missing_energy (column ρ i))
    (ρ.pos i))).trans ?_
  simp only [norm_column,mul_add,mul_one,mul_left_comm (ρ.p _) (468000000 * rate m n),
    sum_add_distrib,← mul_sum,ρ.sum,le_refl]

variable (hn : n+1 = 2^m) (E : Energy (Space m n))
  (he : E.mat = (cooling m n:ℂ) • ham m n)
include hn he

theorem mean_energy :
    cooling m n * (E.gibbs.mean (ham m n)).re ≤ 42*(n+1:ℝ) := by
  have ht := pressure_bound E hn (show 3000000000*rate m n ≤ cooling m n from by
    unfold cooling;linarith [rate_pos (m := m) (n := n)]) he
  have hh := (mean_exp E).trans ht
  have hs := (le_mul_of_one_le_left (exp_pos _).le (ground_bound hn E he)).trans hh
  rw [exp_le_exp,he,State.mean_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hs
  linarith

theorem thermal_vacancies :
    vacancies E.gibbs ≤ 1 + (n+1:ℝ)/1000 := by
  have h := mean_energy hn E he
  unfold cooling at h
  apply (vacancies_le _).trans
  linarith [show (0:ℝ) ≤ n by positivity]

theorem thermal_illegal : illegalMass E.gibbs * (3:ℝ)^(n+1) ≤ 1 := by
  have h := illegal_rare E he hn (cooling_pos m n).le
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (3:ℝ)^(n+1))).trans
  rw [mul_right_comm,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  have hd : 0 < (Fintype.card (Space m n):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← log_le_iff_le_exp (by positivity),log_mul hd.ne' (by positivity),log_pow]
  push_cast
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hh : (n:ℝ)+1 ≤ rate m n :=
    (le_mul_of_one_le_right (by positivity) hm).trans (rate_volume _ _)
  unfold cooling
  nlinarith [dim_bound m n,rate_pos (m := m) (n := n)]

end JointAreaLaws.Lower.Tape
