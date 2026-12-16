import Gibbs.Direct.Reserve

/-! # One quarter for the first ball and one quarter for the tail -/
noncomputable section
open Real Finset Filter
namespace Gibbs
open Iteration
namespace Direct

variable {d n r s k m N M R : ℕ} {a b c e C D J ε δ : ℝ} {F : Family d}

lemma negReciprocal_bound (h : 3 ≤ M) (N : ℕ) : negReciprocal (M+N) - negReciprocal M ≤ 1/4 := by
  have p : 1 / ((M:ℝ)+1) ≤ 1/4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [(show (3:ℝ) ≤ M by exact_mod_cast h)]
  unfold negReciprocal
  linarith [show (0:ℝ) ≤ 1/((M+N:ℕ)+1:ℝ) by positivity]

lemma allowed (d : ℕ) (q : 0 < a) :
    ∀ᶠ M : ℕ in atTop, ∀ b : ℝ, 0 ≤ b → b*vol d M ≤ 1/4 →
      Admissible d M b (envelope d a) := by
  obtain ⟨K,p⟩ := eventually_atTop.mp (shell_cost d q)
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 3] with M x y
  intro b u v
  refine ⟨u,fun r _ => ⟨(exp_pos _).le,envelope_decreasing d q (Nat.le_succ r)⟩,fun N => ?_⟩
  have t : ∑ r ∈ range N, 8*envelope d a (M+r)*vol d (M+r+1) ≤
      ∑ r ∈ range N, (negReciprocal (M+(r+1))-negReciprocal (M+r)) :=
    sum_le_sum fun r _ => p (M+r) (by omega)
  rw [sum_range_sub (fun r => negReciprocal (M+r)),Nat.add_zero] at t
  linarith [negReciprocal_bound y N]

end Direct
end Gibbs
