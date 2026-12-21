import ThermalSeparability.Restriction
import ThermalSeparability.Statements

/-!
# The two changes of scale in the manuscript

A polynomial prefactor with the trace cap costs only a fixed change of
exponential rate. The high-temperature input needed to replace the
exponential by the all-temperature ratio is proved in this project.
-/
noncomputable section
namespace ThermalSeparability
open Gibbs JointAreaLaws Real
open scoped Matrix.Norms.L2Operator

variable {D d R : ℕ} {Λ : Box D d} {b c K : ℝ}

theorem cap_power {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m)
    (b c s : ℝ) :
    min 2 (K * a^m * exp (-c*s/b)) ≤
      max 2 K * √a * exp (-(c/(2*m))*s/b) := by
  let y := √a * exp (-(c/(2*m))*s/b)
  have hm' : 0 < m := hm
  have hy : 0 ≤ y := by unfold y; positivity
  have he : K * a^m * exp (-c*s/b) = K * y^(2*m) := by
    unfold y
    rw [mul_pow,pow_mul,sq_sqrt ha,← exp_nat_mul]
    have hh : (↑(2*m):ℝ) * (-(c / (2*m))*s/b) = -c*s/b := by
      push_cast
      rw [← mul_div_assoc]
      congr 1
      field_simp
    rw [hh,mul_assoc]
  rw [he, mul_assoc (max 2 K)]
  change _ ≤ max 2 K * y
  rcases le_total y 1 with h|h
  · exact (min_le_right _ _).trans (mul_le_mul (le_max_right _ _)
      (pow_le_of_le_one hy h (by omega)) (by positivity) (by positivity))
  · exact (min_le_left _ _).trans ((le_max_left 2 K).trans
      (le_mul_of_one_le_right (by positivity) h))

theorem ratio_exp (hb : 0 < b) (c : ℝ) (r : ℕ) :
    ratio b c r = exp (-(log (1+1/b)*c)*r) := by
  have ht : b/(1+b) = (1+1/b)⁻¹ := by field_simp; ring
  unfold ratio
  rw [rpow_def_of_pos (by positivity),ht, log_inv]
  congr 1
  ring

theorem cold_rate (hb : 0 < b) (hc : 0 < c) (r : ℕ) :
    exp (-c*r/b) ≤ ratio b c r := by
  rw [ratio_exp hb,exp_le_exp]
  have h : log (1+1/b) ≤ 1/b := by
    simpa using log_le_sub_one_of_pos (show 0 < 1+1/b by positivity)
  calc
    _ = -((1/b)*c)*r := by ring
    _ ≤ _ := by gcongr

def rateLoss (t : ℝ) := max 1 (log (1+1/t))

theorem loss_pos (t : ℝ) : 0 < rateLoss t := zero_lt_one.trans_le (le_max_left _ _)

theorem all_rate {t : ℝ} (ht : 0 < t) (hb : t ≤ b) (hc : 0 < c) (r : ℕ) :
    exp (-c*r/(max 1 b)) ≤ ratio b (c / rateLoss t) r := by
  have hb' := ht.trans_le hb
  have hl := loss_pos t
  have h1 : 1 ≤ rateLoss t := le_max_left _ _
  rw [ratio_exp hb', exp_le_exp]
  have h : log (1+1/b) ≤ rateLoss t / max 1 b := by
    rcases le_total 1 b with h|h
    · rw [max_eq_right h]
      exact (show log (1+1/b) ≤ 1/b by
        simpa using log_le_sub_one_of_pos (show 0 < 1+1/b by positivity)).trans
        (div_le_div_of_nonneg_right h1 hb'.le)
    · rw [max_eq_left h,div_one]
      exact (log_le_log (by positivity)
        (add_le_add_right (one_div_le_one_div_of_le ht hb) 1)).trans (le_max_right _ _)
  calc
    -c*r/(max 1 b) = -((rateLoss t / max 1 b) * (c / rateLoss t))*r := by
      field_simp
    _ ≤ _ := by gcongr

/-- The same energy and the same Gibbs state with a larger strength bound. -/
def weaken (H : Λ.Local R b) {b' : ℝ} (h : b ≤ b') : Λ.Local R b' where
  E := H.E
  term := H.term
  total := H.total
  hermitian := H.hermitian
  support := H.support
  range := H.range
  strength x := (H.strength x).trans h

theorem all_temperatures (low : LowTemperatureLaw) : SeparationLaw := by
  intro D d R hR
  obtain ⟨K,c,hK,hc,bound⟩ := low D d R hR
  let t := threshold D d R
  refine ⟨K,c/rateLoss t,hK,div_pos hc (loss_pos _),?_⟩
  intro b hb Λ H A C r dis gap
  apply Approx.cap
  rcases le_total b t with h|h
  · exact (hot_exact H hb h dis).mono (by unfold ratio; positivity)
  have ht : 0 < t := threshold_pos _ _ Λ.size_pos
  let H' := weaken H (le_max_right 1 b)
  have ha := bound (max 1 b) (le_max_left _ _) Λ H' A C r dis gap
  exact ha.mono (mul_le_mul_of_nonneg_left (all_rate ht h hc r) (by positivity))

def PolynomialLaw (m : ℕ → ℕ) : Prop :=
  ∀ D d R : ℕ, 1 ≤ R → ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ b ≥ (1 : ℝ), ∀ (Λ : Box D d) (H : Λ.Local R b) (A C : Λ.Region)
      (r : ℕ) (dis : Disjoint A C), Λ.Gap A C r →
      Approx (joint Λ H.σ dis) (K * (area Λ A C : ℝ) ^ m D * exp (-c*r/b))

theorem cold_of_polynomial {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i)
    (poly : PolynomialLaw m) : LowTemperatureLaw := by
  intro D d R hR
  obtain ⟨K,c,hK,hc,bound⟩ := poly D d R hR
  have hm' : 0 < m D := hm D
  refine ⟨max 2 K, c/(2*m D), by positivity, by positivity, ?_⟩
  intro b hb Λ H A C r dis gap
  exact (bound b hb Λ H A C r dis gap).cap.mono (cap_power (Nat.cast_nonneg _) (hm D) b c r)

theorem of_polynomial {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i)
    (poly : PolynomialLaw m) : SeparationLaw :=
  all_temperatures (cold_of_polynomial hm poly)

end ThermalSeparability
