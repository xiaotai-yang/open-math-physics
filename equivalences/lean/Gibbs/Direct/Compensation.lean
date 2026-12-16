import Gibbs.Direct.Enlargement

/-! # Spending one exponential factor on the large coefficient -/
noncomputable section
open Real Finset Filter
namespace Gibbs
open Iteration
namespace Direct

variable {d n r s k m N M R : ℕ} {a b c e C D J ε δ : ℝ} {F : Family d}

lemma pay {E T H K V U B : ℝ} (p : 0 < C) (q : 0 < E) (t : 1 ≤ T) (e : E*T = 1)
    (_x : 0 ≤ H) (h : H ≤ C*E^3) (k : K ≤ E^3) (n : 0 ≤ V) (v : V ≤ U)
    (m : 0 ≤ B) (l : B ≤ T) (z : (3*C*U)*E ≤ 1/2) (y : (C+1)*E ≤ 1/2) (j : 0 ≤ K) :
    H*V*(1+B*2)+(H+B*K) ≤ E := by
  have r : 0 ≤ T := zero_le_one.trans t
  have a : 0 ≤ U := n.trans v
  calc
    _ ≤ C*E^3*U*(T+T*2)+(C*E^3+T*E^3) := by gcongr
    _ ≤ C*E^3*U*(T+T*2)+(C*E^3*T+T*E^3) := by
      exact add_le_add le_rfl (add_le_add (le_mul_of_one_le_right (by positivity) t) le_rfl)
    _ = ((3*C*U)*E+(C+1)*E)*E*(E*T) := by ring
    _ ≤ E := by
      rw [e,mul_one]
      exact mul_le_of_le_one_left q.le (by linarith)

lemma cube_decay (l : 3*a ≤ b) (d r : ℕ) :
    exp (-b*(r:ℝ)^power d) ≤ exp (-a*(r:ℝ)^power d)^3 := by
  rw [←exp_nat_mul,Nat.cast_ofNat,show (3:ℝ)*(-a*(r:ℝ)^power d) =
    -(3*a)*(r:ℝ)^power d by ring]
  exact less_decay d r l

end Direct
end Gibbs
