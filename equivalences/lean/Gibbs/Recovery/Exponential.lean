import Gibbs.Recovery.Canonical

/-!
# An exponential estimate with no size hypothesis on the ends

Use trace distance at most two if the short time test fails. This is
essential when the sum of cut strengths itself is large.
-/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Recovery

lemma window_trivial {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (ρ : State μ) (j : Op ι →⋆ₐ[ℂ] Op κ) (f : Op κ →⋆ₐ[ℂ] Op μ) :
    windowGap ρ j f ≤ 2 := by
  apply distance_tests
  intro V _ p
  exact (norm_sub_le _ _).trans
    ((add_le_add (State.mean_bound _ _) (State.mean_bound _ _)).trans (by linarith))

lemma pay_window {y a g k s : ℝ} (ha : 1 ≤ a) (hk : 0 ≤ k) (hs : 0 ≤ s)
    (hg : g ≤ k * exp (-(2*s))) (hy : y ≤ 2)
    (p : 1 ≤ s → 8*g*s ≤ 1 → y ≤ 16*g + 4*price a s) :
    y ≤ 32*(a+k)*exp (-(s/2)) := by
  have he := exp_pos (-(s/2))
  have hf : 0 ≤ a := by linarith
  have u : 1 ≤ a+k := by linarith
  by_cases h : 1 ≤ s
  · have m : (s+1)*exp (-s) ≤ 2*exp (-(s/2)) := by
      have q : s+1 ≤ 2 * exp (s/2) := by linarith [add_one_le_exp (s/2)]
      apply (mul_le_mul_of_nonneg_right q (exp_pos _).le).trans
      rw [mul_assoc,← exp_add,show s/2 + -s = -(s/2) by ring]
    have n := mul_le_mul_of_nonneg_left m hf
    have e : g ≤ k*exp (-(s/2)) :=
      hg.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hk)
    have e' : g*s ≤ k*exp (-(s/2)) := by
      apply (mul_le_mul hg (le_trans (by linarith : s ≤ s+1) (add_one_le_exp s))
        hs (by positivity)).trans
      rw [mul_assoc,← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hk
    by_cases b : 8*g*s ≤ 1
    · have z := p h b
      unfold price at z
      linarith [mul_nonneg hk he.le]
    · linarith [mul_nonneg hf he.le]
  · have m : 1/2 ≤ exp (-(s/2)) := by linarith [add_one_le_exp (-(s/2))]
    linarith [mul_le_mul_of_nonneg_right u he.le]

namespace Spin
variable {ι κ μ τ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype μ] [DecidableEq μ] [Nonempty μ]
  [Fintype τ] [DecidableEq τ]
  {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ} {n : Spin τ j f}
  {D : Energy μ} {w : τ → ℝ} {v s k : ℝ}

theorem Represents.exponential (r : n.Represents D.mat)
    (q : (n.net ι).SpeedAt w v) (hs : 0 ≤ s) (hk : 0 ≤ k)
    (cut : (n.net ι).endCost w ≤ k * exp (-((v+2)*s))) :
    windowGap D.gibbs j f ≤ 32*(2*(n.net ι).startCost+1+k)*exp (-(s/2)) := by
  have hn := ((n.data ι).cost (n.rules ι)).nonneg
  have a := mul_le_mul_of_nonneg_right cut (exp_pos (v*s)).le
  rw [mul_assoc k, ← exp_add, show -((v+2)*s)+v*s = -(2*s) by ring] at a
  apply pay_window (by linarith) hk hs a (window_trivial _ _ _)
  intro e h
  rw [← mul_assoc (8:ℝ)] at h
  rw [← mul_assoc (16:ℝ)]
  exact r.window_gap q e h

end Spin
end Gibbs.Recovery
