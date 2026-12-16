import Gibbs.Insertion.Near

/-! # The strip estimate reduces every candidate bound above four times the edge bound -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
variable {f : ℂ → ℂ} {ρ β l₀ τ : ℝ}

def ratioMax (β ρ : ℝ) := max (3/4) (exp (-spread β ρ))

lemma ratioMax_range (p : 0 < β) (q : 0 < ρ) : 0 < ratioMax β ρ ∧ ratioMax β ρ < 1 :=
  ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),max_lt (by norm_num) (exp_lt_one_iff.mpr
    (neg_neg_of_pos (by unfold spread; positivity)))⟩

lemma height_one (p : 0 < M) (b : 0 < β) (j : 0 ≤ τ) :
    1 ≤ height M β τ :=
  le_add_of_nonneg_right (mul_nonneg b.le (log_nonneg (le_add_of_nonneg_right (by positivity))))

lemma endpoint {g : ℝ → ℂ} (k : Slope g M β K L)
    (b : 0 < M) (p : 0 < β) (m : 0 ≤ K) (w : 1 ≤ L)
    (l : τ ∈ band) (u : rim τ ≤ M⁻¹)
    (h : ‖g 0‖ ≤ a*exp L) (j : ‖g (1/2)‖ ≤ a*exp L) :
    ‖g τ‖ ≤ a*exp L + K/2*exp (height M β (rim τ)*L) := by
  obtain ⟨o,f⟩ := rim_range l
  rcases min_choice τ (1/2-τ) with r|r
  · have t := k.estimate b p m (zero_le_one.trans w) o u f
    rw [show rim τ = τ from r] at t ⊢
    exact t.trans (add_le_add h le_rfl)
  · have t := k.reflect.estimate b p m (zero_le_one.trans w) o u f
    rw [show rim τ = 1/2-τ from r,sub_sub_cancel,sub_zero] at t
    rw [show rim τ = 1/2-τ from r]
    exact t.trans (add_le_add j le_rfl)

end Gibbs.Insertion

