import Magnets.Coins.Event

/-! # Positive association for finite Bernoulli products -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}
variable {i : α} {L U : Finset α} {f g : Finset α → ℝ} {A B : Finset α → Prop}

theorem harris (h : p ∈ Set.Icc (0:ℝ) 1)
    (a : Antitone f) (b : Antitone g) (K : Finset α) :
    expect p K f * expect p K g ≤ expect p K (fun F => f F * g F) := by
  induction K using Finset.induction_on generalizing f g with
  | empty => simp only [expect_empty,le_refl]
  | @insert i K y ih =>
    let m (f : Finset α → ℝ) := fun F => f (insert i F)
    have r (f : Finset α → ℝ) (w : Antitone f) : Antitone (m f) :=
      fun _ _ k => w (insert_subset_insert i k)
    have u (f : Finset α → ℝ) (w : Antitone f) : 0 ≤ expect p K f - expect p K (m f) :=
      sub_nonneg.mpr (expect_le h (fun F _ => w (subset_insert i F)))
    have w := sub_nonneg.mpr h.2
    have t := mul_nonneg (mul_nonneg h.1 w) (mul_nonneg (u f a) (u g b))
    rw [expect_insert y,expect_insert y,expect_insert y]
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (ih a b) w)
      (mul_le_mul_of_nonneg_left (ih (r f a) (r g b)) h.1))
    unfold m at *
    linarith only [t]

lemma flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases h : P
  · rw [and_iff_right h,flag_yes h,one_mul]
  rw [flag_no h,flag_no (fun b => h b.1),zero_mul]

omit [DecidableEq α] in
lemma decreasing (a : Monotone A) : Antitone (fun F => flag (¬A F)) :=
  fun _ _ h => flag_mono (mt (a h))

theorem harris_all {ι : Type*} (K : Finset α) (h : p ∈ Set.Icc (0:ℝ) 1)
    {C : ι → Finset α → Prop} (a : ∀ i, Monotone (C i)) (s : Finset ι) :
    (∏ i ∈ s, chance p K (fun F => ¬C i F)) ≤
      chance p K (fun F => ∀ i ∈ s, ¬C i F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chance,expect_const]
  | @insert i s m ih =>
    let g (F : Finset α) := flag (∀ j ∈ s, ¬C j F)
    have b : Antitone g :=
      fun _ _ w => flag_mono (fun v j y => mt (a j w) (v j y))
    rw [prod_insert m]
    apply (mul_le_mul_of_nonneg_left ih (chance_nn h _ _)).trans
    apply (harris h (decreasing (a i)) b K).trans_eq
    exact expect_congr p fun F _ => by
      change flag (¬C i F) * g F = flag (∀ x ∈ insert i s, ¬C x F)
      rw [forall_mem_insert,flag_and]

end Magnets
