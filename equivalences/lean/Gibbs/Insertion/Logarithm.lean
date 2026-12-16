import Gibbs.Insertion.Circle

/-! # A strict quadratic upper bound for a logarithm on a real interval -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
variable {f : ℂ → ℂ} {ρ β l₀ τ : ℝ}

lemma log_gain (h : |x| ≤ 1/2) :
    log (1+x) ≤ x-x^2/9 := by
  obtain ⟨i,j⟩ := abs_le.mp h
  have t : 0 < 1+x := by linarith
  let y := √(1+x)
  have p : 0 ≤ y := sqrt_nonneg _
  have k : y^2 = 1+x := sq_sqrt t.le
  have l := log_le_sub_one_of_pos (sqrt_pos.mpr t)
  rw [log_sqrt t.le] at l
  have b : (y+1)^2 ≤ 9 := by nlinarith
  have z : x^2 = (y+1)^2*(y-1)^2 := by
    rw [←mul_pow,show (y+1)*(y-1)=x by nlinarith]
  have m := mul_le_mul_of_nonneg_right b (sq_nonneg (y-1))
  change log (1+x)/2 ≤ y-1 at l
  nlinarith

def height (B β t : ℝ) := 1 + β * log (1+B*t)
def step (B t : ℝ) := t + B⁻¹

lemma step_id (b : 0 < M) (t x : ℝ) :
    1+M*(t+step M t*x) = (1+M*t)*(1+x) := by
  unfold step
  field_simp
  ring

lemma height_gain (b : 0 < M) (p : 0 < β) (l : 0 ≤ τ)
    (a : 0 ≤ u) (k : u ≤ τ+step M τ*x) (y : |x| ≤ 1/2) :
    height M β u ≤ height M β τ+β*x-(β/9)*x^2 := by
  have i := mul_le_mul_of_nonneg_left k b.le
  have t : 0 < 1+x := by linarith [(abs_le.mp y).1]
  have z := log_le_log (show 0 < 1+M*u by positivity) (add_le_add le_rfl i)
  rw [step_id b,log_mul (by positivity) t.ne'] at z
  have w := mul_le_mul_of_nonneg_left (z.trans
    (add_le_add le_rfl (log_gain y))) p.le
  unfold height
  linarith

end Gibbs.Insertion

