import JointAreaLaws.Lower.Addresses

/-!
A mutual-information witness robust to a small exceptional sector. It only
uses the number of missing addresses and the label symmetry on one side.
The entropy of the clocks is not subtracted from the witness.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Matrix Gibbs Real CkgGap Finset
open scoped ComplexOrder

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]

omit [DecidableEq X] [Nonempty X] in
theorem moment_with_error {p q : X → ℝ} {L : X → Finset I} (hp : ∀ x, 0 ≤ p x)
    (hpq : ∀ x, p x ≤ q x) (ht : ∑ x, q x = 1) (he : Exchangeable p L)
    (hl : ∀ x, 2*(L x).card ≤ Fintype.card I)
    (hδ : (∑ x, (q x - p x)) * (3:ℝ)^Fintype.card I ≤ 1) (R : Finset I) :
    ∑ x, q x * exp (score (L x) R) ≤ 2 := by
  have hpm : ∑ x, p x ≤ 1 := (sum_le_sum fun x _ => hpq x).trans_eq ht
  have h₁ : ∑ x, p x * exp (score (L x) R) ≤ 1 := by
    simp only [score_exp,← mul_div_assoc,← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr (he.moment hp hpm hl _)
  have h₂ : ∑ x, (q x-p x) * exp (score (L x) R) ≤ 1 := by
    apply le_trans _ hδ
    rw [Finset.sum_mul]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hpq x))
    rw [score_exp]
    exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
      (pow_le_pow_right₀ (by norm_num) (card_le_univ _))
  simp only [sub_mul,sum_sub_distrib] at h₂
  linarith

def expectedMissing (ρ : State (X × Y)) (L : X → Finset I) (R : Y → Finset I) : ℝ :=
  ∑ z, diag ρ z * missing (L z.1) (R z.2)

theorem address_information (ρ : State (X × Y)) (hρ : ρ.mat.PosDef)
    (L : X → Finset I) (R : Y → Finset I)
    (hl : ∀ x, 2*(L x).card ≤ Fintype.card I)
    (hr : ∀ y, 2*(R y).card ≤ Fintype.card I)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, p x ≤ diag (left ρ) x)
    (he : Exchangeable p L)
    (hδ : (∑ x, (diag (left ρ) x - p x)) * (3:ℝ)^Fintype.card I ≤ 1) :
    Fintype.card I / (2:ℝ) * log (3/2) - expectedMissing ρ L R * log 3 - log 2 ≤
      mutualInfo ρ := by
  let g := fun z : X × Y => score (L z.1) (R z.2)
  have h := diagonal_information ρ hρ g
  have h₁ : Fintype.card I / (2:ℝ) * log (3/2) - expectedMissing ρ L R * log 3 ≤
      ∑ i, diag ρ i * g i := by
    have hsum := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
      (score_lower (L i.1) (R i.2) (hr _)) (diag_nonneg ρ i)
    simp only [mul_sub, sum_sub_distrib, ← mul_assoc,← Finset.sum_mul,diag_sum,one_mul] at hsum
    exact hsum
  let z := ∑ i, diag (independent ρ) i * exp (g i)
  have h₂ : z ≤ 2 := by
    unfold z independent
    simp only [Fintype.sum_prod_type,diag_prod,g]
    rw [sum_comm]
    calc
      _ = ∑ y, diag (right ρ) y * ∑ x, diag (left ρ) x * exp (score (L x) (R y)) := by
        simp only [Finset.mul_sum,mul_left_comm,mul_assoc]
      _ ≤ ∑ y, diag (right ρ) y * 2 := sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (moment_with_error hp hq (diag_sum _) he hl hδ (R y))
          (diag_nonneg _ _)
      _ = 2 := by rw [← Finset.sum_mul,diag_sum,one_mul]
  have h₃ : log z ≤ log 2 := by
    have hz : 0 ≤ z := sum_nonneg fun i _ => mul_nonneg (diag_nonneg _ _) (exp_pos _).le
    rcases hz.eq_or_lt with e|e
    · rw [← e,log_zero]; exact log_nonneg (by norm_num)
    exact log_le_log e h₂
  unfold z at h₃
  linarith

end JointAreaLaws.Lower
