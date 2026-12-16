import Gibbs.Analysis.Errors

/-! # Square roots halve the exponent and preserve exponential remainders -/
noncomputable section
open Real
namespace Gibbs.DecayAt
variable {p : ℕ} {u : ℕ → ℝ → ℝ}

lemma root (h : DecayAt (2*p) u) : DecayAt p (fun s b => sqrt (u s b)) := by
  obtain ⟨C,c,x,y,t⟩ := h
  refine ⟨sqrt C,c/2,by positivity,by positivity,fun s b i j => (sqrt_le_sqrt (t s b i j)).trans ?_⟩
  rw [Real.sqrt_mul x.le]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply (Double.sqrt_sum (by positivity) (by positivity)).trans
  rw [Remote.root_exp,show 2*p=p*2 by omega,pow_mul,sqrt_sq (pow_nonneg i p)]

lemma zero (p : ℕ) : DecayAt p (fun _ _ => 0) :=
  (power p).dominate fun _ _ x _ => pow_nonneg x _

lemma at_one (p : ℕ) {c : ℝ} (h : 0 < c) :
    DecayAt p (fun s _ => exp (-c*(s:ℝ))) := by
  simpa using exponential p h 1 le_rfl

lemma scaled_exp (p : ℕ) {K c : ℝ} (k : 0 < K) (h : 0 < c) (m : ℕ) (a : 1 ≤ m) :
    DecayAt p (fun s _ => K*exp (-c*((m*s:ℕ):ℝ))) := (exponential p h m a).scale k

end Gibbs.DecayAt
